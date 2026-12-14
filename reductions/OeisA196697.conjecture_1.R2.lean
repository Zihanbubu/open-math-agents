import FormalConjectures.OEIS.«196697»

-- Reduction OeisA196697.conjecture_1.R2 of Number of primes of the form $2^n \pm 2^k \pm 1$ with $0 \le k < n$ — conjecture 1
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A cube-root sieve and a reciprocal order obstruction.
A single base is insufficient even in this family: 2047 = 23 * 89.
The second task only concerns two comparable primes with simultaneous
congruences in both directions, not arbitrary products or prime powers.
-/
namespace OMA.R_OeisA196697_conjecture_1_R2
open Finset OeisA196697

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k < n, ∃ t ∈
    ({2^n + 2^k + 1, 2^n + 2^k - 1, 2^n - 2^k + 1, 2^n - 2^k - 1} : Finset ℕ),
    1 < t ∧ ¬ IsSquare t ∧
    (∀ d : ℕ, 1 < d → d^3 ≤ t → ¬ d ∣ t) ∧
    ∀ b ∈ ({2,3,5} : Finset ℕ), b^t ≡ b [MOD t]

def H2 : Prop :=
  ∀ n k : ℕ, k < n → ∀ p q : ℕ, p.Prime → q.Prime → p < q → q < p^2 →
    (∀ b ∈ ({2,3,5} : Finset ℕ), b^q ≡ b [MOD p] ∧ b^p ≡ b [MOD q]) →
    p*q ∉ ({2^n + 2^k + 1, 2^n + 2^k - 1, 2^n - 2^k + 1, 2^n - 2^k - 1} : Finset ℕ)

theorem crossMod {p q b : ℕ} (hp : p.Prime)
    (h : b^(p*q) ≡ b [MOD p*q]) : b^q ≡ b [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have e : b^p ≡ b [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]
  have hm := h.of_dvd (dvd_mul_right p q)
  rw [pow_mul] at hm
  exact (e.pow q).symm.trans hm

theorem main : H1 → H2 → type_of% @OeisA196697.conjecture_1 := by
  intro supply exclude n hn
  obtain ⟨k,hk,t,ht,lo,ns,rough,tests⟩ := supply n hn
  have pt : t.Prime := by
    by_contra bad
    let p := t.minFac
    have hp : p.Prime := Nat.minFac_prime lo.ne'
    obtain ⟨q,eq⟩ := Nat.minFac_dvd t
    have eq' : t = p * q := eq
    have sml : p ≤ q := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [← eq', ← sq]
      exact Nat.minFac_sq_le_self (by omega) bad
    have lt : p < q := lt_of_le_of_ne sml (fun e => ns ⟨p,by rw [eq',e]⟩)
    have uq : q < p^2 := by
      by_contra! hh
      exact rough p hp.one_lt (by rw [eq',pow_succ, mul_comm (p^2)]; exact Nat.mul_le_mul_left _ hh) (Nat.minFac_dvd t)
    have pq : q.Prime := by
      by_contra hq
      have dv : q.minFac ∣ t := dvd_trans (Nat.minFac_dvd q) (by rw [eq'];exact dvd_mul_left q p)
      have h2 := hp.two_le
      have le : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le dv
      exact (not_le.mpr uq) ((Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) hq))
    rw [eq'] at ht tests
    refine exclude n k hk p q hp pq lt uq ?_ ht
    intro b hb
    exact ⟨crossMod hp (tests b hb),crossMod pq (by rw [mul_comm q p];exact tests b hb)⟩
  exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,mem_range.mpr hk,ht⟩,pt⟩⟩

end OMA.R_OeisA196697_conjecture_1_R2
