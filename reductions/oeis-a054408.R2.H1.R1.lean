import OMAReductions.R_oeis_a054408_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a054408_R2_H1_R1
open Finset OMA.S_oeis_a054408
open scoped Classical
noncomputable section

/- A dyadic sieve comparison, with the same weight for primes dividing
   the shift in each estimate. Both analytic estimates remain open. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 0 < k → ¬ 3 ∣ k →
    ∀ N : ℕ, ∃ n ≥ N,
      (n * ∏ p ∈ k.primeFactors.erase 2, (p-1)) <
      (Nat.log 2 n * ∏ p ∈ k.primeFactors.erase 2, (p-2)) *
        ((Ico n (2*n)).filter fun i =>
          partialSum a i + k < (partialSum a i + k).minFac ^ 3).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 0 < k → ¬ 3 ∣ k →
    ∃ B : ℕ, ∀ n ≥ B,
      (Nat.log 2 n * ∏ p ∈ k.primeFactors.erase 2, (p-2)) *
        ((Ico n (2*n)).filter fun i =>
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧
            partialSum a i + k = p*q).card ≤ (n * ∏ p ∈ k.primeFactors.erase 2, (p-1))

lemma factor_pair {m : ℕ} (hm : 2 ≤ m) (rough : m < m.minFac ^ 3)
    (comp : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ m = p*q := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have q2 : 2 ≤ q := by
    by_contra! small
    interval_cases q
    · simp at hq
      omega
    · rw [Nat.mul_one] at hq
      apply comp
      rw [hq]
      exact hp
  have qd : q ∣ m := ⟨m.minFac, hq.trans (Nat.mul_comm _ _)⟩
  have lt : q < m.minFac^2 := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    rw [← hq, ← pow_succ']
    exact rough
  have prime : q.Prime := by
    by_contra h
    have small := Nat.minFac_sq_le_self (by omega : 0 < q) h
    have r := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd q) qd)
    exact (not_lt_of_ge ((Nat.pow_le_pow_left r 2).trans small)) lt
  exact ⟨m.minFac,q,hp,prime,Nat.minFac_le_of_dvd q2 qd,lt,hq⟩

theorem main : H1 → H2 → OMA.R_oeis_a054408_R2.H1 := by
  intro hr hs a ha k he hk h3 N
  obtain ⟨B,hB⟩ := hs a ha k he hk h3
  obtain ⟨n,hn,h⟩ := hr a ha k he hk h3 (max B N)
  have upper := hB n (le_trans (le_max_left _ _) hn)
  by_contra! none
  apply (not_lt_of_ge upper)
  refine lt_of_lt_of_le h (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨mem,rough⟩ := mem_filter.mp hi
  have hni := (mem_Ico.mp mem).1
  have h2 := Nat.even_iff.mp he
  exact mem_filter.mpr ⟨mem, factor_pair (by omega) rough (none i (by omega))⟩

end
end OMA.R_oeis_a054408_R2_H1_R1
