import OMAReductions.R_oeis_a379446_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a379446_R1_H1_R1
open Finset OMA.S_oeis_a379446
open scoped Classical
noncomputable section

open Filter

/- For each fixed shift, count hits of two symmetric pairs of thresholds.
   Only residues of the shifted power occur. The digit weight of the next
   shift enters the proof, but no hypothesis about its drift is needed. -/
def H1 : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let m := (5:ℕ)^(10^n+j)
    (1-ε) * ((Nat.digits 2 (5^(10^n))).length : ℝ) ≤
      ((∑ i ∈ range ((Nat.digits 2 m).length+3),
        ((if 1*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0) +
        (if 4*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0)) : ℕ) : ℝ)

def H2 : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let m := (5:ℕ)^(10^n+j)
    (1-ε) * ((Nat.digits 2 (5^(10^n))).length : ℝ) ≤
      ((∑ i ∈ range ((Nat.digits 2 m).length+3),
        ((if 2*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0) +
        (if 3*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0)) : ℕ) : ℝ)


lemma weight_sum (k m : ℕ) (h : m < 2^k) :
    (Nat.digits 2 m).count 1 + (∑ i ∈ range k, m / 2^(i+1)) = m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at h
    simp [show m = 0 by omega]
  | succ k ih =>
    by_cases hm : m = 0
    · simp [hm]
    rw [pow_succ] at h
    have sub := ih (m/2) (by omega)
    have tail : (∑ i ∈ range k, m / 2^(i+1+1)) =
        ∑ i ∈ range k, m / 2 / 2^(i+1) := by
      apply sum_congr rfl
      intro i _
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < m),
      List.count_cons, sum_range_succ', tail]
    simp only [zero_add, pow_one, beq_iff_eq]
    split <;> omega

lemma mass (m : ℕ) :
    let L := (Nat.digits 2 m).length
    (Nat.digits 2 (5*m)).count 1 +
      (∑ i ∈ range (L+3), 5 * (m % 2^(i+1)) / 2^(i+1)) =
      5 * (Nat.digits 2 m).count 1 := by
  intro L
  have bound : m < 2^L := Nat.lt_base_pow_length_digits' (b := 0)
  have h5 : 5*m < 2^(L+3) := by rw [pow_add]; omega
  have h := weight_sum (L+3) (5*m) h5
  have h' := weight_sum (L+3) m (by omega)
  have sum_eq : (∑ i ∈ range (L+3), 5*m / 2^(i+1)) =
      (∑ i ∈ range (L+3), 5 * (m % 2^(i+1)) / 2^(i+1)) +
        5 * ∑ i ∈ range (L+3), m / 2^(i+1) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    let d := 2^(i+1)
    have hd : 0 < d := by dsimp [d]; positivity
    have eq : 5*m = 5*(m%d) + d*(5*(m/d)) := by
      calc
        5*m = 5*(m%d + d*(m/d)) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    change 5*m / d = 5*(m%d) / d + 5*(m/d)
    rw [eq, Nat.add_mul_div_left _ _ hd]
  omega

lemma thresholds (m : ℕ) :
    (∑ i ∈ range ((Nat.digits 2 m).length+3),
      ((if 1*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0) +
      (if 4*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0)) : ℕ) +
    (∑ i ∈ range ((Nat.digits 2 m).length+3),
      ((if 2*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0) +
      (if 3*2^(i+1) ≤ 5*(m%2^(i+1)) then 1 else 0)) : ℕ) ≤
    ∑ i ∈ range ((Nat.digits 2 m).length+3), 5 * (m % 2^(i+1)) / 2^(i+1) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(i+1))).mpr
  split_ifs <;> norm_num <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a379446_R1.H1 := by
  intro outer inner ε hε
  let L := fun n : ℕ => ((Nat.digits 2 (5^(10^n))).length : ℝ)
  let S := fun (j n : ℕ) => ((Nat.digits 2 (5^(10^n+j))).count 1 : ℝ)
  have step (j : ℕ) : ∀ᶠ n : ℕ in atTop,
      (2-2*ε)*L n + S (j+1) n ≤ 5*S j n := by
    filter_upwards [outer j ε hε, inner j ε hε] with n ha hb
    let m : ℕ := 5^(10^n+j)
    have key := thresholds m
    have mid := mass m
    dsimp only at mid
    have hpay := Nat.add_le_add_left key ((Nat.digits 2 (5*m)).count 1)
    rw [mid] at hpay
    have le := (Nat.cast_le (α := ℝ)).mpr hpay
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at le
    have he : S (j+1) n = ((Nat.digits 2 (5*m)).count 1 : ℝ) := by
      simp only [S,m,← Nat.add_assoc,pow_succ']
    rw [he]
    dsimp only [S,L,m] at ha hb le ⊢
    linarith only [ha,hb,le]
  have bound (k j : ℕ) : ∀ᶠ n : ℕ in atTop,
      (1/2-ε/2-(1/2:ℝ)^k)*L n ≤ S j n := by
    induction k generalizing j with
    | zero =>
      filter_upwards with n
      have hl : 0 ≤ L n := by unfold L; positivity
      have hs : 0 ≤ S j n := by unfold S; positivity
      rw [pow_zero]
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hl).trans hs
    | succ k ih =>
      filter_upwards [ih (j+1),step j] with n h1 h2
      have h3 : 0 ≤ (1/2:ℝ)^k * L n := by unfold L; positivity
      rw [pow_succ]
      linarith only [h1,h2,h3]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  filter_upwards [bound k 0] with n hn
  change (1/2-ε)*L n ≤ S 0 n
  exact (mul_le_mul_of_nonneg_right (by linarith only [hk]) (by unfold L; positivity)).trans hn

end
end OMA.R_oeis_a379446_R1_H1_R1

