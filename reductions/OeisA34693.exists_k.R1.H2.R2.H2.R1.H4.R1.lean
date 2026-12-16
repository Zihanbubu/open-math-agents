import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1
import Mathlib

/-! Character sums for the last band of @AaronChapman's reduction.
At the quadratic cutoff, separate the principal mass from the two
parities of nonprincipal characters. Only cancellation after summing
over a family is required. We use primes directly, not prime powers. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1
open Finset
open scoped Classical
noncomputable section

private abbrev Ch (q : ℕ) := DirichletCharacter ℂ q

private def primes (q : ℕ) := (range (q^2)).filter Nat.Prime

private def theta (q : ℕ) (χ : Ch q) : ℝ :=
  (∑ p ∈ primes q, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)).re

private def rest (q : ℕ) : Finset (Ch q) := univ.erase 1

private def plus (q : ℕ) : ℝ :=
  ∑ χ ∈ (rest q).filter (fun χ => χ (-1) = 1), theta q χ

private def minus (q : ℕ) : ℝ :=
  ∑ χ ∈ (rest q).filter (fun χ => ¬ χ (-1) = 1), theta q χ

private theorem total (q : ℕ) :
    (∑ χ : Ch q, theta q χ) = theta q 1 + (plus q + minus q) := by
  unfold plus minus
  rw [sum_filter_add_sum_filter_not]
  exact (add_sum_erase univ (theta q) (mem_univ 1)).symm

private theorem orthogonal (q : ℕ) (hq : 1 < q)
    (fail : ¬ ∃ k < q, (q*k+1).Prime) :
    (∑ χ : Ch q, theta q χ) = 0 := by
  haveI : NeZero q := ⟨by omega⟩
  unfold theta
  rw [← Complex.re_sum, sum_comm]
  suffices (∑ p ∈ primes q, ∑ χ : Ch q,
      χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)) = 0 by rw [this, Complex.zero_re]
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨lo,pr⟩ := mem_filter.mp hp
  have ne : (p : ZMod q) ≠ 1 := by
    intro e
    have t := (ZMod.natCast_eq_natCast_iff' p 1 q).mp (by simpa using e)
    rw [Nat.mod_eq_of_lt hq] at t
    have bound : p / q < q := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q), ← sq]
      exact mem_range.mp lo
    have eq : q * (p/q) + 1 = p := by
      have := Nat.mod_add_div p q
      omega
    exact fail ⟨p/q,bound,eq.symm ▸ pr⟩
  rw [← sum_mul, DirichletCharacter.sum_characters_eq_zero ℂ ne, zero_mul]

/-- Chebyshev lower bound after omitting primes dividing the modulus. -/
def H1 : Prop := ∀ m : ℕ, 3500 < m →
  ((4*m : ℕ) : ℝ)^2 / 2 < theta (4*m) 1

/-- Aggregate downward fluctuation for the even nonprincipal family. -/
def H2 : Prop := ∀ m : ℕ, 3500 < m →
  -(((4*m : ℕ) : ℝ)^2 / 4) ≤ plus (4*m)

/-- Signed imbalance between opposite residues via the odd family. -/
def H3 : Prop := ∀ m : ℕ, 3500 < m →
  -(((4*m : ℕ) : ℝ)^2 / 4) ≤ minus (4*m)

theorem main : H1 → H2 → H3 → OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1.H4 := by
  intro a b c m hm
  by_contra h
  have z := orthogonal (4*m) (by omega) h
  rw [total] at z
  linarith [a m hm, b m hm, c m hm]

end
end OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1

