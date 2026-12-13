import FormalConjectures.OEIS.«69923»

-- Reduction OeisA69923.conjecture.R2 of Number of primes $p$ such that $2^n \le p \le 2^n + \mathrm{prime}(n)$
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A Fermat-order sieve for the intervals starting at a power of two.

No factorisation of the candidate minus one is required by H1. A unit
order just above n^6 is small compared with the exponential interval
location. A composite survivor would force a pair of primes congruent
to one modulo the same large integer. H2 concerns only these pairs. -/
namespace OMA.R_OeisA69923_conjecture_R2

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

private lemma common {p q x : ℕ} (hp : 1 < p) (hq : 1 < q)
    (h1 : x ∣ p*q-1) (h2 : x ∣ p-1) : x ∣ q-1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [Nat.succ_sub_one] at h2 ⊢
  rw [show (a+1)*(b+1)-1 = a*(b+1)+b by rw [show (a+1)*(b+1) = a*(b+1)+b+1 by ring, Nat.add_sub_cancel]] at h1
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h2 (b+1))).mpr h1

private lemma orderBudget {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (a : (ZMod (p*q))ˣ) (h : orderOf a ∣ p*q-1) :
    orderOf a ≤ (Nat.gcd (p-1) (q-1))^2 := by
  haveI : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have ho : orderOf a ∣ Fintype.card (ZMod (p*q))ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne),
      Nat.totient_prime hp, Nat.totient_prime hq] at ho
  obtain ⟨s,t,hs,ht,st⟩ := exists_dvd_and_dvd_of_dvd_mul ho
  rw [st] at h ⊢
  have hs' : s ∣ q-1 := common hp.one_lt hq.one_lt ((dvd_mul_right s t).trans h) hs
  have ht' : t ∣ p-1 := common hq.one_lt hp.one_lt (by rw [mul_comm q p]; exact (dvd_mul_left t s).trans h) ht
  have hpos : 0 < Nat.gcd (p-1) (q-1) := Nat.gcd_pos_of_pos_left _ (by have := hp.one_lt; omega)
  rw [pow_two]
  exact Nat.mul_le_mul (Nat.le_of_dvd hpos (Nat.dvd_gcd hs hs')) (Nat.le_of_dvd hpos (Nat.dvd_gcd ht' ht))

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m ∈ Finset.Icc (2^n) (2^n + Nat.nth Nat.Prime (n-1)),
    m < m.minFac^3 ∧ ¬ IsSquare m ∧
    ∃ a : (ZMod m)ˣ, orderOf a ∣ m-1 ∧ min (m-2) (n^6) < orderOf a

def H2 : Prop :=
  ∀ n p q : ℕ, 0 < n → p.Prime → q.Prime → p < q →
    2^n ≤ p*q → p*q ≤ 2^n + Nat.nth Nat.Prime (n-1) →
    p*q < p^3 → Nat.gcd (p-1) (q-1) ≤ n^3

theorem main : H1 → H2 → type_of% @OeisA69923.conjecture := by
  intro h1 h2 n hn
  obtain ⟨m,hm,r,ns,a,ha,hb⟩ := h1 n hn
  rw [OeisA69923.a, if_neg (by omega : n ≠ 0)]
  apply Finset.card_pos.mpr
  refine ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩⟩
  have hm' := Finset.mem_Icc.mp hm
  have big : 1 < m := (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : n ≠ 0)).trans_le hm'.1
  by_contra bad
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hq := twoFactors big bad r
  have hle := Nat.minFac_le_div (by omega : 0 < m) bad
  have eq : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  generalize m.minFac = p at hp hq hle r eq
  generalize m / p = q at hq hle eq
  subst m
  have hne : p ≠ q := fun h => ns ⟨p, by rw [h]⟩
  have ub := orderBudget hp hq hne a ha
  have hgc := h2 n p q hn hp hq (lt_of_le_of_ne hle hne) hm'.1 hm'.2 r
  have hsmall : Nat.gcd (p-1) (q-1) ≤ p-1 :=
    Nat.le_of_dvd (by have := hp.one_lt; omega) (Nat.gcd_dvd_left _ _)
  apply (not_le_of_gt hb)
  refine ub.trans (le_min ?_ ?_)
  · refine (Nat.pow_le_pow_left hsmall 2).trans ?_
    have := hp.two_le
    have := Nat.mul_le_mul_left p hle
    have e : (p-1)^2 + 2 ≤ p*q := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  · exact (Nat.pow_le_pow_left hgc 2).trans (by rw [← pow_mul])


end OMA.R_OeisA69923_conjecture_R2
