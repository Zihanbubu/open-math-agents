import OMAStatements.S_oeis_a249507
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a249507_R1
open Finset OMA.S_oeis_a249507
open scoped Classical
noncomputable section

open Filter Asymptotics

/-- Reversed initial blocks with a 2 at the right boundary. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n ≥ k, kol (n+1) = 2 ∧
    ∀ i, 0 < i → i ≤ k → kol (n+1-i) = kol i

/-- Balance of the two signs at each fixed positive magnitude. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j →
    (fun N : ℕ => ∑ n ∈ Icc 2 N,
      (if a n = (j:ℤ) then (1:ℝ) else if a n = -(j:ℤ) then -1 else 0))
        =o[atTop] (fun N : ℕ => (N:ℝ))

/-- Uniform integrability of the signed lengths in the long run. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 2 N, if K < (a n).natAbs then |(a n : ℝ)| else 0) ≤ ε * N

lemma finite_levels (balance : H2) (K : ℕ) :
    (fun N : ℕ => ∑ n ∈ Icc 2 N,
      if (a n).natAbs ≤ K then (a n : ℝ) else 0) =o[atTop] (fun N : ℕ => (N:ℝ)) := by
  induction K with
  | zero =>
    apply isLittleO_iff.mpr
    intro c hc
    filter_upwards with N
    have z (n : ℕ) : (if (a n).natAbs ≤ 0 then (a n:ℝ) else 0) = 0 := by
      split
      · have : a n = 0 := by omega
        simp [this]
      · rfl
    simp only [z,sum_const_zero,norm_zero]
    positivity
  | succ k ih =>
    have piece (n : ℕ) :
        (if (a n).natAbs ≤ k+1 then (a n:ℝ) else 0) =
          (if (a n).natAbs ≤ k then (a n:ℝ) else 0) +
          (↑(k+1:ℕ) : ℝ) * (if a n = ↑(k+1:ℕ) then (1:ℝ)
            else if a n = -↑(k+1:ℕ) then -1 else 0) := by
      split_ifs <;> first | omega | simp_all only [mul_one,mul_neg,mul_zero,
        add_zero,zero_add] <;> push_cast <;> ring
    simp_rw [piece,sum_add_distrib,← mul_sum]
    exact ih.add ((balance (k+1) (by omega)).const_mul_left _)

lemma single (occ : H1) (B : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ kol (n-1) = 2 ∧ kol n = 1 ∧ kol (n+1) = 2 ∧
      B < ld n + lr n - 1 := by
  obtain ⟨n,hn,right,block⟩ := occ (B+2) (by omega)
  have two := block 2 (by omega) (by omega)
  have one := block 1 (by omega) (by omega)
  rw [show n+1-2 = n-1 by omega,show kol 2 = 2 by decide] at two
  rw [show n+1-1 = n by omega,show kol 1 = 1 by decide] at one
  have le : B+2 ≤ lr n := by
    unfold lr
    exact le_csSup ⟨n,fun _ h => h.1⟩ ⟨hn,block⟩
  exact ⟨n,by omega,two,one,right,by omega⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a249507.main := by
  intro occ balance tail
  refine ⟨single occ,isLittleO_iff.mpr ?_⟩
  intro c hc
  have half : 0 < c/2 := by positivity
  obtain ⟨K,big⟩ := tail (c/2) half
  filter_upwards [big,(finite_levels balance K).bound half] with N hb hs
  simp only [Real.norm_eq_abs,Nat.abs_cast] at hs ⊢
  let f := fun n => if (a n).natAbs ≤ K then (a n:ℝ) else 0
  let g := fun n => if K < (a n).natAbs then (a n:ℝ) else 0
  have parts (n : ℕ) : (a n:ℝ) = f n + g n := by
    unfold f g
    split_ifs <;> first | omega | ring
  have bg : |∑ n ∈ Icc 2 N, g n| ≤ c/2 * N := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [g,apply_ite abs,abs_zero] using hb
  change |∑ n ∈ Icc 2 N, f n| ≤ _ at hs
  rw [sum_congr rfl (fun n _ => parts n),sum_add_distrib]
  exact (abs_add_le _ _).trans (by linarith)

end
end OMA.R_oeis_a249507_R1
