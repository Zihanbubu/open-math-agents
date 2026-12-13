import FormalConjectures.OEIS.«103151»

-- Reduction OeisA103151.conjecture.R2 of Number of decompositions of $2n+1$ into $2p+q$, where $p$ and $q$ are both odd primes
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A cube-root sieve and a separate bilinear upper-bound problem.
Count rough residuals without imposing primality. Every composite
survivor injects into a pair of primes (a,b) with a <= b < a^2.
H3 can thus be attacked by fixing a and sieving two linear forms
in b. The budgets include a local density correction for 2n+1.
The factor argument is shared with our A069923 reduction. -/
namespace OMA.R_OeisA103151_conjecture_R2
private lemma twoFactors {m : ℕ} (h : 1 < m) (c : ¬ m.Prime)
    (r : m < m.minFac ^ 3) : (m / m.minFac).Prime := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have eq : q * p = m := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have le : p ≤ q := Nat.minFac_le_div (by omega) c
  change q.Prime
  by_contra bad
  have qp : 1 < q := hp.one_lt.trans_le le
  have d : q.minFac ∣ m := (Nat.minFac_dvd q).trans ⟨p,eq.symm⟩
  have lt : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le d
  have sq : p^2 ≤ q := (Nat.pow_le_pow_left lt 2).trans (Nat.minFac_sq_le_self (by omega) bad)
  exact (not_le_of_gt r) (calc p^3 = p^2 * p := by ring
                              _ ≤ q * p := Nat.mul_le_mul_right _ sq
                              _ = m := eq)
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 100000 → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n ∧
    (2*n+1-2*p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100000 < n →
    7*n*(2*n+1) / (2*(n.log2+1)^2*Nat.totient (2*n+1)) <
      ((range n).filter fun p => p.Prime ∧ p ≠ 2 ∧
        2*n+1-2*p < (2*n+1-2*p).minFac ^ 3).card

def H3 : Prop :=
  ∀ n : ℕ, 100000 < n →
    (((range (2*n+2)) ×ˢ (range (2*n+2))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1*z.2 < z.1^3 ∧
      z.1*z.2 ≤ 2*n+1 ∧ ((2*n+1-z.1*z.2)/2).Prime).card ≤
    7*n*(2*n+1) / (2*(n.log2+1)^2*Nat.totient (2*n+1))

theorem main : H1 → H2 → H3 → type_of% @OeisA103151.conjecture := by
  intro seed low high n hn
  unfold OeisA103151.a
  apply card_pos.mpr
  by_cases small : n ≤ 100000
  · obtain ⟨p, hp, ne, lt, hq⟩ := seed n hn small
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,ne,by omega,hq⟩⟩
  by_contra fail
  have big : 100000 < n := by omega
  apply (not_le_of_gt (low n big))
  refine le_trans ?_ (high n big)
  let f (p : ℕ) := ((2*n+1-2*p).minFac,(2*n+1-2*p)/(2*n+1-2*p).minFac)
  have prod (p : ℕ) : (f p).1 * (f p).2 = 2*n+1-2*p :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  apply card_le_card_of_injOn f
  · intro p h
    obtain ⟨lt,hp,ne,hrough⟩ := mem_filter.mp h
    have lt' := mem_range.mp lt
    have gt : 1 < 2*n+1-2*p := by omega
    have bad : ¬ (2*n+1-2*p).Prime := fun hq =>
      fail ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega),hp,ne,by omega,hq⟩⟩
    have a : (f p).1.Prime := Nat.minFac_prime (by omega)
    have b : (f p).2.Prime := twoFactors gt bad hrough
    have le : (f p).1 ≤ (f p).2 := Nat.minFac_le_div (by omega) bad
    have eq := prod p
    have bl : (f p).2 ≤ (f p).1*(f p).2 := Nat.le_mul_of_pos_left _ a.pos
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      a,b,le,?_,by omega,?_⟩
    · rw [eq]; exact hrough
    · rwa [eq, show (2*n+1-(2*n+1-2*p))/2 = p by omega]
  · intro p hp q hq he
    have lp := mem_range.mp (mem_filter.mp hp).1
    have lq := mem_range.mp (mem_filter.mp hq).1
    have ep := prod p
    rw [he, prod q] at ep
    omega


end OMA.R_OeisA103151_conjecture_R2
