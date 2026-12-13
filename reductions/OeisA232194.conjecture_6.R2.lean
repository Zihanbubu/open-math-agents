import FormalConjectures.OEIS.«232194»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA232194_conjecture_6_R2

/- Sieve parity on a cubic range. Motivated by board #1001190.
No claim that a lower bound sieve alone controls the signed sum. -/
open Finset

def H1 : Prop := ∀ n : ℕ, 5 < n →
  n/(Nat.log 2 n+1)^4 <
    ((Ico 1 n).filter fun q => (n-q).Prime ∧ n < (n*q^2+1).minFac).card

def H2 : Prop := ∀ n : ℕ, 5 < n →
  let S := (Ico 1 n).filter fun q => (n-q).Prime ∧ n < (n*q^2+1).minFac
  8 * (∑ q ∈ S, (-1 : ℤ)^((n*q^2+1).primeFactorsList.length)) ≤ 7 * (S.card : ℤ)

lemma parity {v n : ℕ} (hv : 1 < v) (h : v < n^3) (hs : n < v.minFac) :
    (-1 : ℤ)^v.primeFactorsList.length = 1 - 2*(if v.Prime then 1 else 0) := by
  by_cases hc : v.Prime
  · simp [hc, Nat.primeFactorsList_prime hc]
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd v
  change v = p*q at hq
  change n < p at hs
  have qt : 2 ≤ q := by
    by_contra! bad
    interval_cases q
    · simp at hq; omega
    · simp at hq
      exact hc (by rw [hq]; exact hp)
  have prime : q.Prime := by
    by_contra bad
    have qd : q ∣ v := by rw [hq]; exact dvd_mul_left q p
    have lr : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
        ((Nat.minFac_dvd q).trans qd)
    have b : n^2 ≤ q := (Nat.pow_le_pow_left (le_trans hs.le lr) 2).trans
      (Nat.minFac_sq_le_self (by omega) bad)
    exact (not_le_of_gt h) (by rw [hq,show n^3=n*n^2 by ring]; exact Nat.mul_le_mul hs.le b)
  have len := (Nat.perm_primeFactorsList_mul hp.ne_zero prime.ne_zero).length_eq
  rw [← hq,Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime prime] at len
  simp [hc,len]

lemma mass (n : ℕ) (hn : 5 < n) (S : Finset ℕ)
    (good : ∀ q ∈ S, q ∈ Ico 1 n ∧ n < (n*q^2+1).minFac) :
    (∑ q ∈ S, (-1 : ℤ)^((n*q^2+1).primeFactorsList.length)) =
      (S.card : ℤ) - 2 * ∑ q ∈ S, (if (n*q^2+1).Prime then (1:ℤ) else 0) := by
  rw [Finset.mul_sum, ← show (∑ _q ∈ S, (1:ℤ)) = (S.card : ℤ) by simp, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hi,hs⟩ := good q hq
  obtain ⟨l,u⟩ := mem_Ico.mp hi
  have b := Nat.mul_le_mul_left n (show q^2+1 ≤ n^2 by nlinarith)
  have hp : 0 < n*q^2 := by positivity
  refine parity (n:=n) (by omega) ?_ hs
  nlinarith only [b,hn]

theorem main : H1 → H2 → type_of% @OeisA232194.conjecture_6 := by
  intro supply bias n hn
  let S := (Ico 1 n).filter fun q => (n-q).Prime ∧ n < (n*q^2+1).minFac
  have pos : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) (supply n hn)
  have bound : 8 * (∑ q ∈ S, (-1 : ℤ)^((n*q^2+1).primeFactorsList.length)) ≤
      7 * (S.card : ℤ) := bias n hn
  rw [mass n hn S (fun q h => ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)] at bound
  by_contra bad
  have vanish : (∑ q ∈ S, (if (n*q^2+1).Prime then (1:ℤ) else 0)) = 0 := by
    apply sum_eq_zero
    intro q hq
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hq
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    exact if_neg (fun h => bad ⟨n-q,q,l,Nat.sub_add_cancel u.le,hp,h⟩)
  omega

end OMA.R_OeisA232194_conjecture_6_R2
