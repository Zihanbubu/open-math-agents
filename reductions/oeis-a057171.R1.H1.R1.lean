import OMAReductions.R_oeis_a057171_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a057171_R1_H1_R1
open Finset OMA.S_oeis_a057171
open scoped Classical
noncomputable section

/-- Local order certificate valid for arbitrary integers N, B, a.
The tests are all at N, without knowing any factor of N. -/
def H1 : Prop := ∀ N B a : ℕ, 1 < N → 0 < B → 0 < a →
  N ∣ a^B-1 →
  (∀ q : ℕ, q.Prime → q ∣ B → Nat.Coprime (a^(B/q)-1) N) →
  ∀ r : ℕ, r.Prime → r ∣ N → B ∣ r-1

/-- A fixed-base Fermat screen, no search for primitive roots. -/
def H2 : Prop := ∀ K : ℕ, ∃ t > K,
  let N := (5*(5^t)^2+1)/6
  N ∣ 2^(N-1)-1

/-- Eventual lifting from the fixed-base screen to an order certificate.
Choose the factor left over after removing 6 from the other factor
of (5^t)^2 - 1. No primality test on N occurs here. -/
def H3 : Prop := ∃ C : ℕ, ∀ t > C,
  let u := 5^t
  let B := if u % 6 = 1 then u+1 else u-1
  let N := (5*u^2+1)/6
  N ∣ 2^(N-1)-1 → ∃ a : ℕ, 0 < a ∧ N ∣ a^B-1 ∧
    ∀ q : ℕ, q.Prime → q ∣ B → Nat.Coprime (a^(B/q)-1) N

theorem main : H1 → H2 → H3 → OMA.R_oeis_a057171_R1.H1 := by
  rintro cert hits ⟨C,lift⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨K,cap⟩
  obtain ⟨t,large,fermat⟩ := hits (max 2 (max K C))
  let u : ℕ := 5^t
  let B := if u % 6 = 1 then u+1 else u-1
  let N := (5*u^2+1)/6
  obtain ⟨a,apos,full,tests⟩ := lift t (by omega) fermat
  have mod6 : u^2 % 6 = 1 := by
    have h : (5:ℕ)^2 ≡ 1 [MOD 6] := by decide
    unfold u
    rw [←pow_mul,mul_comm,pow_mul]
    simpa [Nat.ModEq] using h.pow t
  have big : 25 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ t by omega)
  have lin : 6*N = 5*u^2+1 := by unfold N; omega
  have pos : 1 < N := by nlinarith
  have eq : 5^(2*t+1)+1 = 6*N := by
    rw [lin,pow_succ,mul_comm 2 t,pow_mul]
    unfold u
    ring
  have lower : u ≤ B+1 := by unfold B;split <;> omega
  have prime : N.Prime := by
    by_contra bad
    have pr := Nat.minFac_prime pos.ne'
    have d := cert N B a pos (by omega) apos full tests _ pr (Nat.minFac_dvd N)
    have ge := Nat.le_of_dvd (by have := pr.two_le; omega : 0 < N.minFac-1) d
    have le := Nat.minFac_sq_le_self (by omega : 0 < N) bad
    have l : u^2 ≤ N.minFac^2 := Nat.pow_le_pow_left (by omega) _
    nlinarith
  exact (show K < 2*t+1 by omega).not_ge (cap
    (show isExponent (2*t+1) from ⟨N,prime,eq⟩))

end
end OMA.R_oeis_a057171_R1_H1_R1
