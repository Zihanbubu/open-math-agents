import OMAReductions.R_oeis_a036462_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a036462_R1_H2_R1
open Finset OMA.S_oeis_a036462
open scoped Classical
noncomputable section

/-- A level visited at least once contributes at least twice as much at
one fifth as at one tenth. The inequality reverses for an empty level. -/
private theorem weight (m : ℕ) (hm : 0 < m) :
    2 * (1/10 : ℝ)^m ≤ (1/5 : ℝ)^m := by
  have h : (2:ℝ) ≤ 2^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  calc
    _ ≤ (2:ℝ)^m * (1/10 : ℝ)^m := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- A one-sided normality estimate, weaker than the predicted slope
log(2)/(3 log(3)). It allows a finite exponent cutoff. -/
def H1 : Prop := ∃ L : ℕ, ∀ n : ℕ, L ≤ n → n ≤ 5 * zeros n

/-- Lower bound along a subsequence on the first generating-function evaluation. -/
def H2 : Prop := ∀ B : ℕ, ∃ N : ℕ, B < N ∧
  13 * (N : ℝ) < 1000 * ∑ z ∈ Ico N (2*N),
    (1/10 : ℝ) ^ ((range (10*N+1)).filter fun n => zeros n = z).card

/-- Eventual upper bound on the second evaluation. Both statistics
allow contributions from all multiplicities, with no exclusion tests. -/
def H3 : Prop := ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
  1000 * (∑ z ∈ Ico N (2*N),
    (1/5 : ℝ) ^ ((range (10*N+1)).filter fun n => zeros n = z).card) ≤ 25 * (N : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a036462_R1.H2 := by
  rintro ⟨L,growth⟩ lower ⟨K,upper⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,hB⟩
  obtain ⟨N,nb,lo⟩ := lower (L+K+B)
  have hi := upper N (by omega)
  let m (z : ℕ) := ((range (10*N+1)).filter fun n => zeros n = z).card
  have pos (z : ℕ) (hz : z ∈ Ico N (2*N)) : 0 < m z := by
    rw [mem_Ico] at hz
    have hit : ∃ n : ℕ, zeros n = z := by
      by_contra! hh
      have : z ≤ B := hB (show z ∈ {z : ℕ | ∀ n : ℕ, zeros n ≠ z} from hh)
      omega
    obtain ⟨n,hn⟩ := hit
    have cut : n ≤ 10*N := by
      by_cases h : L ≤ n
      · have := growth n h; omega
      · omega
    exact card_pos.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩⟩
  have cmp : 2 * (∑ z ∈ Ico N (2*N), (1/10 : ℝ)^(m z)) ≤
      ∑ z ∈ Ico N (2*N), (1/5 : ℝ)^(m z) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun z hz => weight _ (pos z hz)
  unfold m at cmp
  linarith [Nat.cast_nonneg (α := ℝ) N]

end
end OMA.R_oeis_a036462_R1_H2_R1

