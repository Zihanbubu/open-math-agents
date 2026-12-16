import OMAReductions.R_oeis_a023200_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a023200_R1_H1_R1
open Finset OMA.S_oeis_a023200
open scoped Classical
noncomputable section

/- Parity on the two cubic-rough translates. The statistics involve
only least factors and the Liouville function, not a primality test. -/

private def sign (n : ℕ) : ℤ := if n.primeFactorsList.length % 2 = 0 then 1 else -1

private def sift (x : ℕ) := (Icc x (2*x)).filter fun n =>
  n < n.minFac^3 ∧ n+4 < (n+4).minFac^3

private theorem weights (m : ℕ) (L : List ℕ) (h : ∀ p ∈ L, m ≤ p) :
    m ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

private theorem classify {n : ℕ} (hn : 2 ≤ n) (hr : n < n.minFac^3)
    (h : sign n ≠ 1) : n.Prime := by
  have hn0 : n ≠ 0 := by omega
  have hh : n.minFac ^ n.primeFactorsList.length ≤ n := by
    apply le_trans (weights _ _ ?_) (Nat.prod_primeFactorsList hn0).le
    intro p hp
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      ((Nat.mem_primeFactorsList hn0).mp hp).2
  have hl : n.primeFactorsList.length < 3 := by
    by_contra! he
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (Nat.minFac_pos n) he).trans hh)) hr
  have ho : n.primeFactorsList.length % 2 ≠ 0 := fun he => h (if_pos he)
  have hl1 : n.primeFactorsList.length = 1 := by omega
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hl1
  have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList (n:=n) (by simp [hp])
  have he := Nat.prod_primeFactorsList hn0
  rw [hp, List.prod_singleton] at he
  exact he ▸ hpr

/-- Mass at unbounded scales without any parity constraint. -/
def H1 : Prop := ∀ B : ℕ, ∃ x > B, 0 < (sift x).card

/-- An upper bound on the combined single-site parity bias. -/
def H2 : Prop := ∃ N : ℕ, ∀ x ≥ N,
  4 * (∑ n ∈ sift x, (sign n + sign (n+4))) ≤ ((sift x).card : ℤ)

/-- Exclude a large negative two-point correlation. -/
def H3 : Prop := ∃ N : ℕ, ∀ x ≥ N,
  -((sift x).card : ℤ) ≤ 2 * (∑ n ∈ sift x, sign n * sign (n+4))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a023200_R1.H1 := by
  rintro h1 ⟨M,h2⟩ ⟨N,h3⟩
  change S.Infinite
  intro hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨x,hx,hpos⟩ := h1 (M+N+B+2)
  have he : ∀ n ∈ sift x, sign n + sign (n+4) = 1 + sign n * sign (n+4) := by
    intro n hn
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp hn
    have hlo := (mem_Icc.mp hi).1
    by_cases hu : sign n = 1
    · rw [hu, one_mul]
    by_cases hv : sign (n+4) = 1
    · rw [hv, mul_one, add_comm]
    have hs : n ∈ S := ⟨classify (by omega) ha hu, classify (by omega) hb hv⟩
    have hbn : n ≤ B := hB hs
    omega
  have hu := h2 x (by omega)
  have hv := h3 x (by omega)
  rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hu
  omega

end
end OMA.R_oeis_a023200_R1_H1_R1

