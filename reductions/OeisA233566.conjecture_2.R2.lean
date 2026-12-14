import FormalConjectures.OEIS.«233566»

-- Reduction OeisA233566.conjecture_2.R2 of Number of primes $p < n$ such that $p \phi(n - p) - 1$ is also prime — conjecture 2
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Sieve p^2 phi(n-p)-1 by the residue of its least prime factor.
A composite survivor forces a square totient; the exceptional budget
uses no primality condition on the original polynomial. -/
namespace OMA.R_OeisA233566_conjecture_2_R2
open Finset
open scoped Classical

private lemma rigidity {p f q r a : ℕ} (hp : 5 ≤ p) (hf : f+3 ≤ p)
    (eq : q+1=p^2*f) (rd : r ∣ q) (sr : r^2 ≤ q) (ha : 0<a)
    (hr : r+1=a*p ∨ r=a*p+1) : f=a^2 := by
  have ap : a*p ≤ r+1 := by omega
  have fr : f < r := by have := Nat.le_mul_of_pos_left p ha; omega
  have hh : 4*f < p^2 := by nlinarith
  have pp : 0 < p^2 := by positivity
  have tw : 2*r < p^2 := by nlinarith [Nat.mul_lt_mul_of_pos_left hh pp]
  have af : a^2 ≤ f := by
    by_contra! ht
    have mul := Nat.mul_le_mul_left (p^2) (show f+1 ≤ a^2 by omega)
    nlinarith [Nat.pow_le_pow_left ap 2]
  let : NeZero r := ⟨by omega⟩
  have zero : (r : ZMod r) = 0 := ZMod.natCast_self _
  have hq : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rd
  have Q : (p:ZMod r)^2*f=1 := by
    have e : (q:ZMod r)+1=(p:ZMod r)^2*f := by simpa using congrArg (Nat.cast : ℕ → ZMod r) eq
    rw [hq, zero_add] at e
    exact e.symm
  have e : ((a:ZMod r)*p)^2=1 := by
    rcases hr with h|h
    · have z : (r:ZMod r)+1=(a:ZMod r)*p := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod r) h
      rw [←z,zero]; ring
    · have z : (r:ZMod r)=(a:ZMod r)*p+1 := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod r) h
      rw [zero] at z
      have v : (a:ZMod r)*p = -1 := eq_neg_of_add_eq_zero_left z.symm
      rw [v]; ring
  have z : (f:ZMod r)=(a:ZMod r)^2 := calc
    _ = ((a:ZMod r)*p)^2*f := by rw [e,one_mul]
    _ = (a:ZMod r)^2*((p:ZMod r)^2*f) := by ring
    _ = _ := by rw [Q,mul_one]
  have t := congrArg ZMod.val z
  rw [←Nat.cast_pow, ZMod.val_natCast,ZMod.val_natCast, Nat.mod_eq_of_lt fr,
    Nat.mod_eq_of_lt (af.trans_lt fr)] at t
  exact t

def H1 : Prop := ∀ n : ℕ, 2<n → n≤1000000 →
  ∃ p < n, p.Prime ∧ Nat.Prime (p ^ 2 * (n-p).totient - 1)
def H2 : Prop := ∀ n : ℕ, 1000000<n → n/(2*(n.log2+1)^2) <
  ((Ico 1 n).filter fun p => p.Prime ∧ n-p+3 ≤ p ∧
    ∃ a : ℕ, 0<a ∧ ((p^2*(n-p).totient-1).minFac+1 = a*p ∨
      (p^2*(n-p).totient-1).minFac = a*p+1)).card
def H3 : Prop := ∀ n : ℕ, 1000000<n →
  ((Ico 1 n).filter fun p => p.Prime ∧ n-p+3 ≤ p ∧
    ∃ a : ℕ, (n-p).totient=a^2).card ≤ n/(2*(n.log2+1)^2)

theorem main : H1 → H2 → H3 → type_of% @OeisA233566.conjecture_2 := by
  intro small supply sparse n hn
  by_cases b : n ≤ 1000000
  · exact small n hn b
  have big := lt_of_not_ge b
  by_contra fail
  apply (not_le_of_gt (supply n big))
  refine le_trans (card_le_card ?_) (sparse n big)
  intro p hp
  obtain ⟨hi,hp,h,a,ha,e⟩ := mem_filter.mp hp
  have lt := (mem_Ico.mp hi).2
  have f := Nat.totient_le (n-p)
  have fp := Nat.totient_pos.mpr (show 0<n-p by omega)
  have p5 : 5 ≤ p := by omega
  have q : 1 < p^2*(n-p).totient-1 := by
    have := Nat.le_mul_of_pos_right (p^2) fp
    have : 25 ≤ p^2 := by nlinarith
    omega
  have bad : ¬ (p^2*(n-p).totient-1).Prime := fun t => fail ⟨p,lt,hp,t⟩
  exact mem_filter.mpr ⟨hi,hp,h,a,rigidity p5 (by omega)
    (Nat.sub_add_cancel (by omega)) (Nat.minFac_dvd _)
    (Nat.minFac_sq_le_self (by omega) bad) ha e⟩


end OMA.R_OeisA233566_conjecture_2_R2
