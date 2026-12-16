import OMAReductions.R_oeis_a296523_R1
import Mathlib

/-! On the ray y=2x, q=18x, the remaining question is about norms
of Gaussian integers. After a short trial division two distinct large
primes 3 mod 4 are the only possible obstruction. The finite-set argument
uses the coordinate bounds from the parent oeis-a296523.R1 (PR #202420);
the statement is by @JeremyDevs. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a296523_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a296523

private def allowed (n : ℕ) : Prop :=
  0 < n ∧ n%8 = 7 ∧
  n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) ∧
  (∀ s : ℕ, 2 ≤ s → s ≤ 40 → ¬s^2 ∣ n) ∧ n ≠ 383

private def shortList (n : ℕ) :=
  (Icc 1 n).filter fun x => Practical (18*x) ∧ ∃ s r : ℕ,
    n = 5*x^2 + 2*s^2*r ∧ r%4 = 1 ∧
    ∀ p ∈ r.primeFactors, p%4 = 3 → r < p^3

private def pairs (n : ℕ) :=
  (Icc 1 n).filter fun x => Practical (18*x) ∧ ∃ s p q t : ℕ,
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%4 = 3 ∧ q%4 = 3 ∧
    (∀ l ∈ t.primeFactors, l%4 ≠ 3) ∧ p*q*t < p^3 ∧ p*q*t < q^3 ∧
    n = 5*x^2 + 2*s^2*(p*q*t)

private def norm (r : ℕ) := ∃ a b : ℕ, r = a^2+b^2

private theorem ordinary {r : ℕ} (h : ∀ p ∈ r.primeFactors, p%4 ≠ 3) : norm r :=
  Nat.eq_sq_add_sq_iff.mpr fun p hp e => (h p hp e).elim

private theorem not_three {r : ℕ} (h : norm r) : r%4 ≠ 3 := by
  obtain ⟨a,b,rfl⟩ := h
  have f (z : ℕ) : z^2%4 = 0 ∨ z^2%4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt z (by decide : 0 < 4)
    interval_cases z%4 <;> decide
  rw [Nat.add_mod]
  have := f a
  have := f b
  omega

private theorem scale {r : ℕ} (h : norm r) (s : ℕ) : norm (s^2*r) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨s*a,s*b,by ring⟩

private theorem isolated {r : ℕ} (hr : r%4 = 1)
    (short : ∀ p ∈ r.primeFactors, p%4 = 3 → r < p^3) (bad : ¬norm r) :
    ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%4 = 3 ∧ q%4 = 3 ∧
      (∀ l ∈ t.primeFactors, l%4 ≠ 3) ∧ r < p^3 ∧ r < q^3 ∧ r = p*q*t := by
  have r0 : r ≠ 0 := by omega
  have sel : ¬∀ p ∈ r.primeFactors, p%4 ≠ 3 := fun h => bad (ordinary h)
  push Not at sel
  obtain ⟨p,hp,p3⟩ := sel
  obtain ⟨pp,⟨u,eu⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have u3 : u%4 = 3 := by
    rw [eu,Nat.mul_mod,p3] at hr
    omega
  have choose' : ¬∀ q ∈ u.primeFactors, q%4 ≠ 3 :=
    fun h => not_three (ordinary h) u3
  push Not at choose'
  obtain ⟨q,hq,q3⟩ := choose'
  obtain ⟨qp,⟨t,et⟩,_⟩ := Nat.mem_primeFactors.mp hq
  have eq : r = p*q*t := by rw [eu,et,mul_assoc]
  have lift (l : ℕ) (lp : l.Prime) (ld : l ∣ u) : l ∈ r.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨lp,ld.trans ⟨p,eu.trans (mul_comm _ _)⟩,r0⟩
  have pl := short p hp p3
  have ql := short q (lift q qp ⟨t,et⟩) q3
  have clean : ∀ l ∈ t.primeFactors, l%4 ≠ 3 := by
    intro l hl l3
    obtain ⟨lp,ld,tn⟩ := Nat.mem_primeFactors.mp hl
    have ll := short l (lift l lp (ld.trans ⟨q,et.trans (mul_comm _ _)⟩)) l3
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero tn) ld
    let d := min p (min q l)
    have dl : r < d^3 := by
      unfold d
      rcases le_total q l with e|e
      · rw [min_eq_left e]
        rcases le_total p q with f|f
        · rwa [min_eq_left f]
        · rwa [min_eq_right f]
      · rw [min_eq_right e]
        rcases le_total p l with f|f
        · rwa [min_eq_left f]
        · rwa [min_eq_right f]
    have upper : d^3 ≤ r := by
      rw [eq,pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (min_le_left _ _)
        ((min_le_right _ _).trans (min_le_left _ _)))
        (((min_le_right _ _).trans (min_le_right _ _)).trans le)
    exact (not_le.mpr dl) upper
  have neq : p ≠ q := by
    intro same
    apply bad
    rw [eq,same,← sq]
    exact scale (ordinary clean) q
  exact ⟨p,q,t,pp,qp,neq,p3,q3,clean,pl,ql,eq⟩

private theorem make {n x : ℕ} (hx : x ∈ shortList n) (hn : x ∉ pairs n) :
    ∃ z w, P n x (2*x) z w := by
  obtain ⟨rangeX,pr,s,r,eq,h,short⟩ := mem_filter.mp hx
  have good : norm r := by
    by_contra bad
    obtain ⟨p,q,t,pp,qp,ne,p3,q3,cl,pl,ql,er⟩ := isolated h short bad
    rw [er] at eq pl ql
    exact hn (mem_filter.mpr ⟨rangeX,pr,s,p,q,t,pp,qp,ne,p3,q3,cl,pl,ql,eq⟩)
  obtain ⟨a,b,he⟩ := scale good s
  obtain ⟨z,w,hw⟩ := Nat.sq_add_sq_mul (by decide : 2 = (1:ℕ)^2+1^2) he
  have hx1 := (mem_Icc.mp rangeX).1
  have sol : x^2 + (2*x)^2 + z^2 + w^2 = n := by nlinarith only [eq,hw]
  rcases le_total z w with le|le
  · exact ⟨z,w,sol,hx1,le,18*x,pr,by ring⟩
  · exact ⟨w,z,by omega,hx1,le,18*x,pr,by ring⟩

private theorem two {n x y z w i j k l : ℕ} (h : P n x y z w) (g : P n i j k l)
    (hne : (x,y,z,w) ≠ (i,j,k,l)) : 2 ≤ a n := by
  let S := {v : ℕ × ℕ × ℕ × ℕ | P n v.1 v.2.1 v.2.2.1 v.2.2.2}
  have fin : S.Finite := by
    have f := Set.finite_Iic n
    apply (f.prod (f.prod (f.prod f))).subset
    rintro ⟨a,b,c,d⟩ e
    have he : a^2+b^2+c^2+d^2=n := e.1
    have bound (v : ℕ) : v ≤ v^2 := by nlinarith
    have := bound a
    have := bound b
    have := bound c
    have := bound d
    change a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n
    omega
  rw [← Set.ncard_pair hne]
  apply Set.ncard_le_ncard _ fin
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl|e
  · exact h
  · rw [Set.mem_singleton_iff.mp e]
    exact g

private theorem boundary : 2 ≤ a 383 := by
  have pr : Practical 54 := by
    refine ⟨by decide,?_⟩
    have h : Icc 0 ((54:ℕ).divisors.sum id) ⊆
        (54:ℕ).divisors.powerset.image (fun S => S.sum id) := by decide +kernel
    intro k hk
    obtain ⟨s,hs,e⟩ := mem_image.mp (h (mem_Icc.mpr ⟨Nat.zero_le _,hk⟩))
    exact ⟨s,mem_powerset.mp hs,e⟩
  have h : P 383 3 6 7 17 := ⟨by decide,by decide,by decide,54,pr,by decide⟩
  have g : P 383 3 6 13 13 := ⟨by decide,by decide,by decide,54,pr,by decide⟩
  exact two h g (by decide)

/-- Supply on one fixed ray after the short trial divisions. -/
def H1 : Prop := ∀ n : ℕ, allowed n → 2 ≤ (shortList n).card

/-- Product losses cost at most two thirds, with strict half in small pools. -/
def H2 : Prop := ∀ n : ℕ, allowed n →
    3*(pairs n).card ≤ 2*(shortList n).card ∧
    ((shortList n).card ≤ 3 → 2*(pairs n).card < (shortList n).card)

theorem main : H1 → H2 → OMA.R_oeis_a296523_R1.H2 := by
  intro h1 h2 n hn _ mod8 ex s
  by_cases he : n = 383
  · exact he.symm ▸ boundary
  have hn' : allowed n := ⟨hn,mod8,ex,s,he⟩
  have supply := h1 n hn'
  obtain ⟨large,small⟩ := h2 n hn'
  have card : 1 < (shortList n \ pairs n).card := by
    have := le_card_sdiff (pairs n) (shortList n)
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp card
  obtain ⟨z,w,h⟩ := make (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  obtain ⟨a,b,g⟩ := make (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
  exact two h g (fun e => ne (congrArg Prod.fst e))

end
end OMA.R_oeis_a296523_R1_H2_R1

