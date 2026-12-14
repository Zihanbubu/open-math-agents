import FormalConjectures.OEIS.«242775»

-- Reduction OeisA242775.conjecture.R2 of Smallest $k \ge 1$ such that the concatenation of $k$ threes and $\text{prime}(n)$ is prime
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
For N formed by k threes and a prime suffix, sieve only up to
sqrt(N/k), not sqrt N. Above this cutoff, a composite has exactly two
prime factors, with ratio < k. Separate the supply of survivors from
the scarcity of such balanced products. This aims at a stronger
infinitude claim; neither estimate follows from a finite covering test.
-/
namespace OMA.R_OeisA242775_conjecture_R2
open OeisA242775

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ B : ℕ, ∃ k > B,
    ∀ d : ℕ, 1 < d → d ∣ concatThrees k (Nat.nth Nat.Prime (n-1)) →
      concatThrees k (Nat.nth Nat.Prime (n-1)) < k * d^2

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ B : ℕ, ∀ k > B, ∀ p q : ℕ,
    p.Prime → q.Prime → p ≤ q → q < k*p →
    10 ^ (k + max 1 (Nat.digits 10 (Nat.nth Nat.Prime (n-1))).length) +
      3 * Nat.nth Nat.Prime (n-1) ≠
      3 * p * q + 10 ^ max 1 (Nat.digits 10 (Nat.nth Nat.Prime (n-1))).length

theorem size_bound (k r : ℕ) (hk : 1 ≤ k) : k^3 ≤ concatThrees k r := by
  have h : 3*k^3+1 ≤ 10^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ 10 k]
      nlinarith [Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 3]
  unfold concatThrees
  exact le_trans (show k^3 ≤ (10^k-1)/3 by omega)
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right _ _))

theorem shifted (k r : ℕ) :
    10 ^ (k + max 1 (Nat.digits 10 r).length) + 3*r =
    3 * concatThrees k r + 10 ^ max 1 (Nat.digits 10 r).length := by
  have rem : 10^k % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h : 10^k = 3*((10^k-1)/3)+1 := by
    have eq : 10^k - 1 = 3*(10^k/3) := by have := Nat.mod_add_div (10^k) 3; omega
    rw [eq, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    omega
  unfold concatThrees
  rw [pow_add, h]
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  ring

theorem main : H1 → H2 → type_of% @OeisA242775.conjecture := by
  intro hs hb n hn
  let r := Nat.nth Nat.Prime (n-1)
  obtain ⟨B,hB⟩ := hb n hn
  obtain ⟨k,hk,rough⟩ := hs n hn (B+1)
  let t := concatThrees k r
  have size : k^3 ≤ t := size_bound k r (by omega)
  have big : 1 < t := lt_of_lt_of_le (by exact Nat.one_lt_pow (by decide) (by omega)) size
  have pt : t.Prime := by
    by_contra bad
    let p := t.minFac
    have hp : p.Prime := Nat.minFac_prime big.ne'
    have cut : t < k*p^2 := rough p hp.one_lt (Nat.minFac_dvd t)
    have kp : k < p := by
      by_contra! le
      have h := Nat.mul_le_mul_left k (Nat.pow_le_pow_left le 2)
      rw [show k*k^2 = k^3 by ring] at h
      omega
    obtain ⟨q,eq⟩ := Nat.minFac_dvd t
    have e : t = p*q := eq
    have lo : p ≤ q := Nat.le_of_mul_le_mul_left (by
      rw [← e, ← sq]; exact Nat.minFac_sq_le_self (by omega) bad) hp.pos
    have hi : q < k*p := by
      by_contra! hh
      have h := Nat.mul_le_mul_left p hh
      rw [← e, show p*(k*p) = k*p^2 by ring] at h
      omega
    have hq : q.Prime := by
      by_contra h
      have dv : q.minFac ∣ t := dvd_trans (Nat.minFac_dvd q) (by rw [e];exact dvd_mul_left q p)
      have h2 := hp.two_le
      have le : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le dv
      have ub := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) h)
      nlinarith
    apply hB k (by omega) p q hp hq lo hi
    have he := shifted k r
    change concatThrees k r = _ at e
    rw [e,← mul_assoc 3 p q] at he
    exact he
  unfold a
  rw [if_neg (show n ≠ 0 by omega)]
  exact (Nat.sInf_mem (show {j : ℕ | 0 < j ∧ (concatThrees j r).Prime}.Nonempty from
    ⟨k,by omega,pt⟩)).1


end OMA.R_OeisA242775_conjecture_R2
