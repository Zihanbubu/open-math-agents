import OMAReductions.R_oeis_a282529_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a282529_R1_H1_R1
open Finset OMA.S_oeis_a282529
open scoped Classical
noncomputable section

/- A282529. Denominator clearing at factorial scales. The finite
obstruction is stated entirely over the integers. -/
open Filter Topology
private def F (j : ℕ) : ℝ := ((j+2).factorial : ℝ)
private def f (j : ℕ) : ℝ := 1 - 1 / F j
private def P (n : ℕ) : ℝ := ∏ j ∈ range n, f j
private def D (n : ℕ) : ℤ := ∏ j ∈ range n, ((j+2).factorial : ℤ)
private def A (n : ℕ) : ℤ :=
  ((n+1).factorial : ℤ) * ∏ j ∈ range n, (((j+2).factorial : ℤ)-1)

private theorem fp (n : ℕ) : 0 < F n := by
  unfold F
  exact_mod_cast Nat.factorial_pos _

private theorem bounded (n : ℕ) : 0 ≤ P n ∧ P n ≤ 1 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have ha : 1 ≤ F n := by unfold F; exact_mod_cast Nat.factorial_pos _
    have hb : 0 ≤ f n := sub_nonneg.mpr ((div_le_one (fp n)).mpr ha)
    have hc : f n ≤ 1 := sub_le_self _ (by exact div_nonneg (by norm_num) (fp n).le)
    rw [show P (n+1) = P n * f n by simp [P,prod_range_succ]]
    exact ⟨mul_nonneg ih.1 hb, mul_le_one₀ ih.2 hb hc⟩

private theorem step (n : ℕ) :
    P (n+1) ≤ P n ∧ P n - P (n+1) ≤ 2/F n - 2/F (n+1) := by
  have e : P n - P (n+1) = P n / F n := by
    unfold P
    rw [prod_range_succ]
    unfold f
    ring
  have h : 2 * F n ≤ F (n+1) := by
    unfold F
    rw [show n+1+2=n+2+1 by omega,Nat.factorial_succ (n+2)]
    push_cast
    nlinarith [show 0 < ((n+2).factorial : ℝ) by exact_mod_cast Nat.factorial_pos _]
  have h1 : 2/F (n+1) ≤ 1/F n := by
    rw [div_le_div_iff₀ (fp _) (fp _)]
    linarith
  have h2 := div_le_div_of_nonneg_right (bounded n).2 (fp n).le
  constructor
  · exact sub_nonneg.mp (e.symm ▸ div_nonneg (bounded n).1 (fp n).le : 0 ≤ P n - P (n+1))
  · rw [e]
    linarith [show 2/F n = 1/F n + 1/F n by ring]

private theorem approx (h : Multipliable f) (n : ℕ) :
    0 ≤ P n - value ∧ P n - value ≤ 2/F n := by
  have lim : Tendsto P atTop (𝓝 value) := h.hasProd.tendsto_prod_nat
  have t : ∀ m ≥ n, P m ≤ P n ∧ P n - P m ≤ 2/F n - 2/F m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k _ ih => exact ⟨(step k).1.trans ih.1, by linarith [(step k).2, ih.2]⟩
  constructor
  · apply sub_nonneg.mpr
    exact le_of_tendsto lim ((eventually_ge_atTop n).mono fun m hm => (t m hm).1)
  · apply le_of_tendsto (tendsto_const_nhds.sub lim)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (t m hm).2.trans (sub_le_self _ (div_nonneg (by norm_num) (fp m).le))

private theorem clearDen (n : ℕ) :
    (A n : ℝ) = ((n+1).factorial : ℝ) * P n * D n := by
  unfold A D P
  push_cast
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  change F j - 1 = f j * F j
  unfold f
  field_simp [(fp j).ne']

/-- Convergence of the unordered product, independent of any digit statistics. -/
def H1 : Prop := Multipliable f

/-- Unboundedly many middle-half residues of the scaled finite numerator. -/
def H2 : Prop := ∀ B : ℕ, ∃ n > B, ∀ k : ℤ, D n ≤ 4 * |A n - k * D n|

theorem main : H1 → H2 → OMA.R_oeis_a282529_R1.H1 := by
  intro h1 h2
  change Irrational value
  intro hr
  obtain ⟨q,hq⟩ := hr
  obtain ⟨n,hn,hs⟩ := h2 (q.den + 8)
  obtain ⟨m,hm⟩ := Nat.dvd_factorial q.den_pos (show q.den ≤ n+1 by omega)
  let k : ℤ := q.num * m
  let t : ℝ := ((n+1).factorial : ℝ)
  have ht : 0 < t := by unfold t; exact_mod_cast Nat.factorial_pos _
  have he : t * value = (k : ℝ) := by
    unfold t k
    rw [← hq, Rat.cast_def, hm]
    push_cast
    field_simp [show (q.den : ℝ) ≠ 0 by exact_mod_cast q.den_ne_zero]
  have hd : (0 : ℝ) < D n := by
    unfold D
    push_cast
    exact prod_pos fun i _ => fp i
  have hsep : (D n : ℝ) ≤ 4 * |(A n : ℝ) - (k : ℝ) * D n| := by exact_mod_cast hs k
  have ha := approx h1 n
  have hsm : 4 * (t * (P n - value)) < 1 := by
    have hb : 8*t < F n := by
      unfold F
      rw [Nat.factorial_succ]
      push_cast
      change 8*t < ((n : ℝ)+1+1)*t
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (show 8 < n+1+1 by omega)) ht
    calc
      _ ≤ 4 * (t * (2/F n)) := by gcongr; exact ha.2
      _ < 1 := by field_simp [(fp n).ne',fp n]; linarith
  rw [clearDen, ← he, ← sub_mul, ← mul_sub,
    abs_of_nonneg (mul_nonneg (mul_nonneg ht.le ha.1) hd.le)] at hsep
  linarith [mul_lt_mul_of_pos_right hsm hd]

end
end OMA.R_oeis_a282529_R1_H1_R1

