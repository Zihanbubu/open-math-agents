import OMAReductions.R_oeis_a085331_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a085331_R1_H2_R1
open Finset OMA.S_oeis_a085331
open scoped Classical
noncomputable section

/-- Strict cube-root sieving leaves only primes and products of two
possibly equal primes, both above the cutoff. -/
private theorem classify {n : ℕ} (hn : 2 ≤ n) (big : n < n.minFac^3)
    (composite : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n < p^3 ∧ n = p*q := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have lt := (Nat.not_prime_iff_minFac_lt hn).mp composite
  obtain ⟨q,eq⟩ := Nat.minFac_dvd n
  have qo : q ≠ 1 := by intro e; rw [e,mul_one] at eq; omega
  have qp : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega,mul_zero] at eq
    omega
  have pm := Nat.minFac_prime qo
  have le := Nat.minFac_le_of_dvd pm.two_le ((Nat.minFac_dvd q).trans
    (show q ∣ n from ⟨n.minFac,eq.trans (mul_comm ..)⟩))
  refine ⟨n.minFac,q,hp,?_,le.trans (Nat.minFac_le qp),big,eq⟩
  by_contra bad
  apply big.not_ge
  calc
    n.minFac ^ 3 = n.minFac * n.minFac ^ 2 := by ring
    _ ≤ n.minFac * q := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left le 2).trans
      (Nat.minFac_sq_le_self qp bad))
    _ = n := eq.symm

/-- Unboundedly many survivors of the cube-root sieve. -/
def H1 : Prop := ∀ K : ℕ, ∃ N : ℕ, K < N ∧
  K < ((Icc 1 N).filter fun j => 10^j-3 < (10^j-3 : ℕ).minFac^3).card

/-- A uniform loss in the balanced semiprime contribution.
The margin of one tenth is only a sufficient quantitative target. -/
def H2 : Prop := ∃ L : ℕ, ∀ N : ℕ, L < N →
  10 * ((Icc 1 N).filter fun j => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
    10^j-3 < p^3 ∧ 10^j-3 = p*q).card ≤
  9 * ((Icc 1 N).filter fun j => 10^j-3 < (10^j-3 : ℕ).minFac^3).card

theorem main : H1 → H2 → OMA.R_oeis_a085331_R1.H2 := by
  rintro many ⟨L,loss⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,bound⟩
  obtain ⟨N,nl,large⟩ := many (L+10*(B+1))
  let s := (Icc 1 N).filter fun j => 10^j-3 < (10^j-3 : ℕ).minFac^3
  let t := (Icc 1 N).filter fun j => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
    10^j-3 < p^3 ∧ 10^j-3 = p*q
  have sub : s ⊆ range (B+1) ∪ t := by
    intro j hj
    obtain ⟨ij,big⟩ := mem_filter.mp hj
    by_cases pr : (10^j-3 : ℕ).Prime
    · have bj : j ≤ B := @bound j pr
      exact mem_union_left _ (mem_range.mpr (by omega))
    have pw : 10 ≤ (10:ℕ)^j := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (mem_Icc.mp ij).1
    exact mem_union_right _ (mem_filter.mpr ⟨ij,classify (by omega) big pr⟩)
  have cap := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at cap
  have sm : 10 * t.card ≤ 9 * s.card := loss N (by omega)
  change L+10*(B+1) < s.card at large
  omega

end
end OMA.R_oeis_a085331_R1_H2_R1

