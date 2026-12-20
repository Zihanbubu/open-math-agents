import OMAReductions.R_oeis_a336404_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a336404_R1_H1_R1
open Finset OMA.S_oeis_a336404
open scoped Classical
noncomputable section

-- Inspired by the general remainder criterion discussed by @math3matica
-- (LTS board for A336404.R1.H1). Here only remainder one is used.
open Filter

/-- Unboundedly many indices with remainder one. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, Nat.nth Nat.Prime (n - 1) % Nat.primeCounting n = 1

/-- Along consecutive remainder-one hits, upward jumps of n / π(n)
are at most one. Downward jumps are unrestricted. -/
def H2 : Prop :=
  ∀ i j : ℕ, 3 ≤ i → i < j →
    Nat.nth Nat.Prime (i - 1) % Nat.primeCounting i = 1 →
    Nat.nth Nat.Prime (j - 1) % Nat.primeCounting j = 1 →
    (∀ k : ℕ, i < k → k < j → Nat.nth Nat.Prime (k - 1) % Nat.primeCounting k ≠ 1) →
    (j : ℚ) / Nat.primeCounting j ≤ (i : ℚ) / Nat.primeCounting i + 1

lemma at_hit {n : ℕ} (h : Nat.nth Nat.Prime (n - 1) % Nat.primeCounting n = 1) :
    a n = ⌊(n : ℚ) / Nat.primeCounting n⌋₊ := by
  unfold a fr
  rw [Int.fract_div_natCast_eq_div_natCast_mod, h, Nat.cast_one, ← mul_div_assoc, mul_one]

lemma ratio_high (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ ⌊(n : ℚ) / Nat.primeCounting n⌋₊ := by
  have bound := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have large := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop ((m : ℝ) * (Real.log 4 + 1)))
  filter_upwards [bound, large, eventually_ge_atTop 3] with n h l hn
  simp only [Nat.floor_natCast] at h
  change (m : ℝ) * (Real.log 4 + 1) ≤ Real.log n at l
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have pos : 0 < Nat.primeCounting n := by
    have : Nat.primeCounting 2 = 1 := by decide
    exact lt_of_lt_of_le (by omega : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting (by omega : 2 ≤ n))
  have mul : (m : ℝ) * Nat.primeCounting n ≤ n := by
    calc
      _ ≤ (m : ℝ) * ((Real.log 4 + 1) * n / Real.log n) := by gcongr
      _ ≤ (n : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hlog]
        nlinarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg n)]
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity : 0 < (Nat.primeCounting n : ℚ))]
  exact_mod_cast (show m * Nat.primeCounting n ≤ n by exact_mod_cast mul)

theorem main : H1 → H2 → OMA.R_oeis_a336404_R1.H1 := by
  intro hits jump m
  have h₃ : Nat.nth Nat.Prime (3 - 1) % Nat.primeCounting 3 = 1 := by
    change Nat.nth Nat.Prime 2 % Nat.primeCounting 3 = 1
    rw [Nat.nth_prime_two_eq_five]
    decide
  by_cases hz : m = 0
  · refine ⟨2, le_rfl, ?_⟩
    rw [hz]
    unfold a fr
    rw [Int.fract_div_natCast_eq_div_natCast_mod, show Nat.primeCounting 2 = 1 by decide, Nat.mod_one]
    norm_num
  by_cases ho : m = 1
  · refine ⟨3, by decide, ?_⟩
    rw [at_hit h₃, show Nat.primeCounting 3 = 2 by decide, ho]
    norm_num
  let good := fun n => 3 ≤ n ∧ Nat.nth Nat.Prime (n - 1) % Nat.primeCounting n = 1
  have ex : ∃ n, good n ∧ m ≤ a n := by
    obtain ⟨N, hn⟩ := eventually_atTop.1 (ratio_high m)
    obtain ⟨n, h, he⟩ := hits (N + 3)
    exact ⟨n, ⟨by omega, he⟩, by rw [at_hit he]; exact hn _ (by omega)⟩
  let j := Nat.find ex
  obtain ⟨⟨hj, he⟩, hu⟩ := Nat.find_spec ex
  change 3 ≤ j at hj
  change m ≤ a j at hu
  have hj3 : 3 < j := by
    by_contra! le
    rw [show j = 3 by omega, at_hit h₃, show Nat.primeCounting 3 = 2 by decide] at hu
    norm_num at hu
    omega
  let S := (range j).filter good
  have ne : S.Nonempty := ⟨3, mem_filter.mpr ⟨mem_range.mpr hj3, le_rfl, h₃⟩⟩
  let i := S.max' ne
  obtain ⟨hij, hi, ei⟩ := mem_filter.mp (S.max'_mem ne)
  have lt : i < j := mem_range.mp hij
  have hlo : a i < m := by
    by_contra! h
    exact lt.not_ge (Nat.find_min' ex (show good i ∧ m ≤ a i from ⟨⟨hi,ei⟩,h⟩))
  have hstep := jump i j hi lt ei he (by
    intro k hik hkj hk
    have : k ≤ i := S.le_max' k (mem_filter.mpr ⟨mem_range.mpr hkj, by omega, hk⟩)
    omega)
  refine ⟨j, by omega, le_antisymm ?_ hu⟩
  rw [at_hit ei, Nat.floor_lt (by positivity)] at hlo
  rw [at_hit he]
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (by positivity), Nat.cast_succ]
  linarith

end
end OMA.R_oeis_a336404_R1_H1_R1
