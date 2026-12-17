import OMAReductions.R_oeis_a347603_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a347603_R1_H2_R1
open Finset OMA.S_oeis_a347603
open scoped Classical
noncomputable section

open ArithmeticFunction

/-- Cramer's rule with natural numerators, retaining a positive determinant.
When d ≠ 0 there is no search over the two final primes. -/
private theorem recover (a b u v d p q : ℕ)
    (hd : 0 < d) (ed : d + b*u = a*v)
    (ep : d*p + b*v = b*u + v) (eq : d*q + a*v = a*u + u) :
    a*p = b*q+1 ∧ u*(p+1) = v*(q+1) := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hd
    zify at ep eq ed ⊢
    linear_combination a * ep - b * eq - ed
  · apply Nat.eq_of_mul_eq_mul_left hd
    zify at ep eq ed ⊢
    linear_combination u * ep - v * eq + (u-v) * ed

/-- Effect of adjoining one simple prime on both divisor statistics. -/
def H1 : Prop := ∀ a p : ℕ, p.Prime → a.Coprime p →
  (a*p).divisors.card = a.divisors.card * 2 ∧
  sigma 1 (a*p) = sigma 1 a * (p+1)

/-- A sufficient two-cofactor sieve. For example (a,b)=(45,4) gives
d=3 and primes 97 and 1091, leading to 4365 (OEIS A347603). -/
def H2 : Prop := ∀ N : ℕ, ∃ a b : ℕ, N < a ∧
  a.divisors.card = 2*b.divisors.card ∧
  let u := sigma 1 a
  let v := sigma 1 b
  let d := a*v - b*u
  let x := b*u + v - b*v
  let y := a*u + u - a*v
  0 < d ∧ d ∣ x ∧ d ∣ y ∧ (x/d).Prime ∧ (y/d).Prime ∧
    a.Coprime (x/d) ∧ b.Coprime (y/d)

theorem main : H1 → H2 → OMA.R_oeis_a347603_R1.H2 := by
  intro transfer pairs
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N,upper⟩
  obtain ⟨a,b,large,tau,cond⟩ := pairs (N+1)
  let u := sigma 1 a
  let v := sigma 1 b
  let d := a*v - b*u
  let x := b*u + v - b*v
  let y := a*u + u - a*v
  let p := x/d
  let q := y/d
  change 0 < d ∧ d ∣ x ∧ d ∣ y ∧ p.Prime ∧ q.Prime ∧ a.Coprime p ∧ b.Coprime q at cond
  obtain ⟨hd,dx,dy,hp,hq,cp,cq⟩ := cond
  have ex : d*p = x := Nat.mul_div_cancel' dx
  have ey : d*q = y := Nat.mul_div_cancel' dy
  have px : 0 < x := by rw [← ex]; exact Nat.mul_pos hd hp.pos
  have py : 0 < y := by rw [← ey]; exact Nat.mul_pos hd hq.pos
  obtain ⟨step,sum⟩ := recover a b u v d p q hd
    (by unfold d at hd ⊢; omega)
    (by rw [ex]; unfold x at px ⊢; omega)
    (by rw [ey]; unfold y at py ⊢; omega)
  have bound := Nat.le_mul_of_pos_right a hp.pos
  have mem : a*p ∈ S := by
    have prev : a*p-1 = b*q := by omega
    obtain ⟨ta,sa⟩ := transfer a p hp cp
    obtain ⟨tb,sb⟩ := transfer b q hq cq
    refine ⟨by omega,?_,?_⟩
    · rw [prev,ta,tb,tau]; ring
    · rw [prev,sa,sb]; exact sum
  exact (show N < a*p by omega).not_ge (upper mem)

end
end OMA.R_oeis_a347603_R1_H2_R1

