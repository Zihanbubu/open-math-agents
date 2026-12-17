import OMAReductions.R_oeis_a372700_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a372700_R1_H2_R1
open Finset OMA.S_oeis_a372700
open scoped Classical
noncomputable section

/-- The polynomial obstruction on a tail where all terms are nonnegative. -/
private theorem constraint (s : Finset ℕ) (x w : ℕ → ℝ) (t : ℝ)
    (hx : ∀ n ∈ s, 0 ≤ x n) (hw : ∀ n ∈ s, 0 ≤ w n) :
    2*t * (∑ n ∈ s, x n ^ 2 / w n) ≤
    (∑ n ∈ s, x n ^ 3 / w n) + t^2 * (∑ n ∈ s, x n / w n) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (hw n hn)
  nlinarith [mul_nonneg (hx n hn) (sq_nonneg (x n - t))]

/-- One-sided cancellation of the first logarithmic moment. -/
def H1 : Prop := ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ N : ℕ, L < N →
  (∑ n ∈ Ioc B N, ((a n : ℝ) / n) / n) ≤ ε * Real.log N

/-- Nonvanishing second logarithmic moment along a subsequence. -/
def H2 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ B L : ℕ, ∃ N : ℕ, L < N ∧
  δ * Real.log N < ∑ n ∈ Ioc B N, ((a n : ℝ) / n)^2 / n

/-- An upper bound for the signed third moment suffices. -/
def H3 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∃ L : ℕ, ∀ N : ℕ, L < N →
  (∑ n ∈ Ioc B N, ((a n : ℝ) / n)^3 / n) ≤ C * Real.log N

theorem main : H1 → H2 → H3 → OMA.R_oeis_a372700_R1.H2 := by
  rintro first ⟨δ,hd,second⟩ ⟨C,hc,third⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,bound⟩
  let t := C/δ
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨L,hL⟩ := first B (δ/t) (by positivity)
  obtain ⟨K,hK⟩ := third B
  obtain ⟨N,hN,lo⟩ := second B (L+K)
  have pos (n : ℕ) (hn : n ∈ Ioc B N) : 0 ≤ (a n : ℝ) / n := by
    have an : 0 ≤ a n := by
      by_contra! bad
      exact (mem_Ioc.mp hn).1.not_ge (bound (show n ∈ {n : ℕ | a n < 0} from bad))
    exact div_nonneg (by exact_mod_cast an) (by positivity)
  have cmp := constraint (Ioc B N) (fun n => (a n : ℝ) / n) (fun n => n) t pos
    (fun n _ => by positivity)
  have low := mul_lt_mul_of_pos_left lo (by positivity : 0 < 2*t)
  have up := add_le_add (hK N (by omega))
    (mul_le_mul_of_nonneg_left (hL N (by omega)) (sq_nonneg t))
  have iden : 2*t*(δ*Real.log N) = C*Real.log N + t^2*(δ/t*Real.log N) := by
    unfold t
    field_simp
    <;> ring
  exact (low.trans_le (cmp.trans up)).ne iden

end
end OMA.R_oeis_a372700_R1_H2_R1

