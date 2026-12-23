import OMAStatements.S_oeis_a095237
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a095237_R1
open Finset OMA.S_oeis_a095237
open scoped Classical
noncomputable section

open ArithmeticFunction

/-- Unbounded logarithmic divisor mass on the chosen progression. -/
def H1 : Prop :=
  ∀ C : ℝ, ∃ N : ℕ, C < ∑ k ∈ range N,
    -(∑ d ∈ (a (6*k+3)).divisors, (moebius d : ℝ) * Real.log d)

/-- A Diophantine condition with unrestricted bases and only odd exponents. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ x r : ℕ, 3 ≤ r → Odd r →
    x^r+1 ≠ (state (6*k+2)).2 * (6*k+3)

lemma sign (k : ℕ) : a (6*k+3) = (state (6*k+2)).2 * (6*k+3) - 1 := by
  have h : ¬ Even (6*k+3) := by rw [Nat.even_iff]; omega
  unfold a
  rw [show 6*k+3=6*k+1+2 by omega, state, if_neg h]

lemma square (x : ℕ) : ¬ 3 ∣ x^2+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
  have h : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases h with e|e|e <;> rw [e] <;> decide

lemma detect (k : ℕ) (mass : vonMangoldt (a (6*k+3)) ≠ 0)
    (avoid : ∀ x r : ℕ, 3 ≤ r → Odd r →
      x^r+1 ≠ (state (6*k+2)).2 * (6*k+3)) : Nat.Prime (a (6*k+3)) := by
  obtain ⟨p,r,hp,hr,eq⟩ :=
    (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp mass)
  have plus : p^r+1 = (state (6*k+2)).2 * (6*k+3) := by
    have pos : 0 < p^r := pow_pos hp.pos _
    rw [sign] at eq
    omega
  have odd : Odd r := by
    by_contra e
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp e
    have dv : 3 ∣ p^r+1 := plus.symm ▸ dvd_mul_of_dvd_right (by omega : 3 ∣ 6*k+3) _
    rw [hj,← two_mul,mul_comm 2,pow_mul] at dv
    exact square _ dv
  have one : r = 1 := by
    by_contra ne
    have ho := Nat.odd_iff.mp odd
    exact avoid p r (by omega) odd plus
  rw [← eq,one,pow_one]
  exact hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095237.main := by
  rintro h ⟨K,hK⟩ finite
  obtain ⟨M,hM⟩ := finite.bddAbove
  let f := fun k : ℕ => vonMangoldt (a (6*k+3))
  have zero : ∀ k ≥ M+K+1, f k = 0 := by
    intro k hk
    by_contra ne
    have big : 6*k+3 ≤ M := hM (show 6*k+3 ∈ {n | 1 ≤ n ∧ (a n).Prime} from
      ⟨by omega,detect k ne (hK k (by omega))⟩)
    omega
  obtain ⟨N,hN⟩ := h (∑ k ∈ range (M+K+1), f k)
  have e (k : ℕ) : -(∑ d ∈ (a (6*k+3)).divisors,
      (moebius d : ℝ) * Real.log d) = f k := by
    simpa only [ArithmeticFunction.log_apply, neg_neg, f] using
      congrArg Neg.neg (sum_moebius_mul_log_eq (n := a (6*k+3)))
  simp_rw [e] at hN
  apply (not_le.mpr hN)
  rcases le_total N (M+K+1) with hl|hr
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hl)
      (fun _ _ _ => vonMangoldt_nonneg)
  · apply le_of_eq
    symm
    refine sum_subset (range_mono hr) ?_
    intro k _ hk
    exact zero k (not_lt.mp (mt mem_range.mpr hk))

end
end OMA.R_oeis_a095237_R1
