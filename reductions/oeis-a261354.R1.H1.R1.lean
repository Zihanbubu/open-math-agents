import OMAReductions.R_oeis_a261354_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a261354_R1_H1_R1
open Finset OMA.S_oeis_a261354
open scoped Classical
noncomputable section

/-- A lower bound for a prime-power count with the two rank conditions.
No primality test on the resulting value m is required. -/
def H1 : Prop := ∀ B : ℕ, ∃ T : ℕ,
  (T^2+1) * (Nat.log 2 (T^6)+1) <
  ((range (T^6+1)).filter fun m =>
    (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ m = p^k) ∧
    (Nat.count Nat.Prime m + 1).Prime ∧
    ∃ x : ℕ, x.Prime ∧ B < Nat.count Nat.Prime x + 1 ∧
      (Nat.count Nat.Prime x + 1).Prime ∧ x^2 = m + 2).card

/-- An exceptional set estimate for arbitrary bases and all exponents ≥ 3. -/
def H2 : Prop := ∀ T : ℕ,
  ((range (T^6+1)).filter fun m => ∃ a k : ℕ, 2 ≤ a ∧ 3 ≤ k ∧ m = a^k).card ≤
  (T^2+1) * (Nat.log 2 (T^6)+1)

theorem main : H1 → H2 → OMA.R_oeis_a261354_R1.H1 := by
  intro mass sparse
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨T,large⟩ := mass B
  obtain ⟨m,inside,out⟩ := exists_mem_notMem_of_card_lt_card ((sparse T).trans_lt large)
  obtain ⟨hm,⟨p,k,hp,lo,eq⟩,rank,x,hx,big,px,sq⟩ := mem_filter.mp inside
  have one : k = 1 := by
    have small : k < 3 := by
      by_contra! h
      exact out (mem_filter.mpr ⟨hm,p,k,hp.two_le,h,eq⟩)
    by_contra bad
    rw [show k = 2 by omega] at eq
    have lt : p < x := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    have := Nat.pow_le_pow_left (show p+1 ≤ x by omega) 2
    nlinarith [hp.two_le]
  rw [one,pow_one] at eq
  have mp : m.Prime := eq.symm ▸ hp
  apply big.not_ge
  apply cap
  refine ⟨px,Nat.count Nat.Prime m + 1,rank,?_⟩
  unfold prime
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.nth_count hx,Nat.nth_count mp]
  omega

end
end OMA.R_oeis_a261354_R1_H1_R1
