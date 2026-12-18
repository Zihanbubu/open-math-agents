import OMAReductions.R_oeis_a123233_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a123233_R1_H2_R1
open Finset OMA.S_oeis_a123233
open scoped Classical
noncomputable section

/-- A finite upper envelope uniform in all arguments to the left of x.
The last parenthesis is the exponential series remainder. -/
def H1 : Prop := ∀ (x y : ℝ) (m : ℕ), 1 ≤ y → y ≤ x →
    gramR y ≤ 1 + (∑ k ∈ range m, Real.log x ^ (k+1) /
        (((k+1 : ℕ) : ℝ) * ((k+1).factorial : ℝ) * (riemannZeta ((k+2 : ℕ) : ℂ)).re)) +
      (x - ∑ k ∈ range (m+1), Real.log x ^ k / (k.factorial : ℝ))

/-- Nonemptiness of the inverse cuts, sufficient even without strict monotonicity. -/
def H2 : Prop := ∀ N : ℕ, ∃ y : ℝ, 1 ≤ y ∧ (N : ℝ) ≤ gramR y

/-- A finite-sum deficit on arbitrarily late decimal samples. -/
def H3 : Prop := ∀ B : ℕ, ∃ n > B, ∃ m : ℕ,
    let x := (Nat.nth Nat.Prime (10^n-1) : ℝ) + 1
    1 + (∑ k ∈ range m, Real.log x ^ (k+1) /
        (((k+1 : ℕ) : ℝ) * ((k+1).factorial : ℝ) * (riemannZeta ((k+2 : ℕ) : ℂ)).re)) +
      (x - ∑ k ∈ range (m+1), Real.log x ^ k / (k.factorial : ℝ)) < ((10^n : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a123233_R1.H2 := by
  intro envelope reach deficit
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨n,late,m,small⟩ := deficit B
  let p := Nat.nth Nat.Prime (10^n-1)
  let x := (p : ℝ) + 1
  let N := (10:ℕ)^n
  have lower : x ≤ Rinv N := by
    apply le_csInf (show {y : ℝ | 1 ≤ y ∧ (N:ℝ) ≤ gramR y}.Nonempty from reach N)
    rintro y ⟨hy,gy⟩
    by_contra! bad
    exact (gy.trans (envelope x y m hy bad.le)).not_gt small
  have close := (le_abs_self _).trans (abs_sub_round (Rinv N))
  have strict : (p:ℝ) < (round (Rinv N) : ℝ) := by
    unfold x at lower
    linarith
  have neg : a n < 0 := by
    apply sub_neg.mpr
    exact_mod_cast (show (Nat.nth Nat.Prime (10^n-1) : ℝ) < (round (Rinv (10^n)) : ℝ) from strict)
  exact late.not_ge (cap (show n ∈ {k | a k < 0} from neg))

end
end OMA.R_oeis_a123233_R1_H2_R1
