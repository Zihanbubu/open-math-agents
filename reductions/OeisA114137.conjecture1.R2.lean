import FormalConjectures.OEIS.«114137»

-- Reduction OeisA114137.conjecture1.R2 of Difference between first odd semiprime $> 2^n$ and $2^n$ — conjecture1
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A cubic roughness test plus simultaneous Fermat tests, versus short
power returns at large prime divisors. The latter estimate asks for
no factorization of the complementary part of the Wagstaff quotient.
For the final interpretation use the FC API for the least odd semiprime. -/
namespace OMA.R_OeisA114137_conjecture1_R2

private lemma descend {s r q b : ℕ} (hs : s.Prime) (eq : q=s*r)
    (h : b^q ≡ b [MOD q]) : b^r ≡ b [MOD s] := by
  letI : Fact s.Prime := ⟨hs⟩
  have z := Nat.ModEq.of_dvd (show s ∣ q from ⟨r,eq⟩) h
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow] at z ⊢
  rw [eq,pow_mul,ZMod.pow_card] at z
  exact z

private lemma split {q : ℕ} (hq : 1<q) (rough : ∀ p : ℕ, p.Prime → p ∣ q → q<p^3)
    (bad : ¬ q.Prime) : ∃ s r : ℕ, s.Prime ∧ r.Prime ∧ q=s*r ∧ r^2 ≤ q ∧ q ≤ s^2 := by
  let r := q.minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ q := Nat.minFac_dvd q
  have le : r^2 ≤ q := Nat.minFac_sq_le_self (by omega) bad
  obtain ⟨s,he⟩ := hd
  have eq : q=s*r := he.trans (mul_comm _ _)
  have lr : r ≤ s := by
    apply le_of_mul_le_mul_left _ pr.pos
    rw [←he, ←sq]
    exact le
  have ps : s.Prime := by
    by_contra ns
    have h := pr.two_le
    have ds := Nat.minFac_dvd s
    have lo : r ≤ s.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : s ≠ 1)).two_le (ds.trans ⟨r,eq⟩)
    have a := (Nat.pow_le_pow_left lo 2).trans (Nat.minFac_sq_le_self (by omega) ns)
    have ru := rough r pr ⟨s,he⟩
    apply (not_le_of_gt ru)
    rw [pow_succ,eq]
    exact Nat.mul_le_mul_right _ a
  refine ⟨s,r,ps,pr,eq,le,?_⟩
  rw [eq,sq]
  exact Nat.mul_le_mul_left _ lr

def H1 : Prop := ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ 1 < q ∧ 3*q=2^p+1 ∧
    (∀ l : ℕ, l.Prime → l ∣ q → q<l^3) ∧ 3^q ≡ 3 [MOD q] ∧ 5^q ≡ 5 [MOD q]

def H2 : Prop := ∃ B : ℕ, ∀ p q s r : ℕ, B < p → p.Prime → 3*q=2^p+1 →
    s.Prime → s ∣ q → q ≤ s^2 → r.Prime → r^2 ≤ q →
    ¬ (3^r ≡ 3 [MOD s] ∧ 5^r ≡ 5 [MOD s])

theorem main : H1 → H2 → type_of% @OeisA114137.conjecture1 := by
  rintro supply ⟨B,sep⟩ fin
  obtain ⟨M,hM⟩ := Set.Finite.bddAbove fin
  obtain ⟨p,q,hi,hp,hq,e,rough,t,u⟩ := supply (max B M)
  have prime : q.Prime := by
    by_contra bad
    obtain ⟨s,r,ps,pr,eq,le,ge⟩ := split hq rough bad
    exact sep p q s r (by omega) hp e ps ⟨r,eq⟩ ge pr le
      ⟨descend ps eq t,descend ps eq u⟩
  have semi : (2^p+1).IsSemiprime := by
    rw [←e]
    exact Nat.prime_three.mul_isAlmostPrime_two prime
  have odd : Odd (2^p+1) :=
    ((even_two : Even (2 : ℕ)).pow_of_ne_zero hp.ne_zero).add_odd odd_one
  have one : OeisA114137.a p = 1 := by
    have h := OeisA114137.a_eq_of p (2^p+1) ⟨semi,odd⟩
      (Nat.lt_succ_self _) (by intros; omega)
    simpa using h
  exact (not_le_of_gt (show M<p by omega)) (hM one)

end OMA.R_OeisA114137_conjecture1_R2
