import OMAReductions.R_oeis_a190273_R1
import Mathlib

/-! A cube-root sieve for the Rassias step of @gblacher2.
For fixed A = p-1 the input primes q range up to a free scale X.
Sieve Aq-1 through its cube root. Each composite left over injects
into pairs of primes a ≤ b < a² with (ab+1)/A prime. Both estimates
use the same reference scale X A / (φ(A) log X log(AX)). The factorization
lemma adapts my OeisA230507.conjecture_1.R1.H2.R1.H2.R1 argument. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a190273_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

private def survivors (A X : ℕ) :=
  (Icc 2 X).filter fun q => q.Prime ∧ A*q-1 < (A*q-1).minFac^3

private def pairs (A X : ℕ) :=
  ((Icc 2 (A*X)) ×ˢ (Icc 2 (A*X))).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.2 < t.1^2 ∧
    A ∣ t.1*t.2+1 ∧ ((t.1*t.2+1)/A).Prime ∧ (t.1*t.2+1)/A ≤ X

private def scale (A X : ℕ) : ℝ :=
  (X : ℝ) * A / ((A.totient : ℝ) * Real.log (X : ℝ) * Real.log ((A*X : ℕ) : ℝ))

private theorem splitFactors {m : ℕ} (hm : 2 ≤ m) (hc : m < m.minFac^3)
    (small : m.minFac < m) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ q < m.minFac^2 ∧ m.minFac*q = m := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q,e⟩ := Nat.minFac_dvd m
  have q2 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp at e <;> omega
  have lower : m.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd q).trans (show q ∣ m from ⟨m.minFac,e.trans (mul_comm _ _)⟩))
  have upper : q < m.minFac^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m.minFac)
    rw [← e,← pow_succ']
    exact hc
  refine ⟨q,?_,lower.trans (Nat.minFac_le (by omega)),upper,e.symm⟩
  by_contra np
  exact (not_le.mpr upper) ((Nat.pow_le_pow_left lower 2).trans
    (Nat.minFac_sq_le_self (by omega) np))

private theorem cover (A X : ℕ) (ha : 3 ≤ A)
    (bad : ∀ q ∈ survivors A X, ¬ (A*q-1).Prime) :
    (survivors A X).card ≤ (pairs A X).card := by
  let f := fun t : ℕ × ℕ => (t.1*t.2+1)/A
  suffices survivors A X ⊆ (pairs A X).image f from
    (card_le_card this).trans card_image_le
  intro q hq
  obtain ⟨b,prime,hc⟩ := mem_filter.mp hq
  obtain ⟨lo,hi⟩ := mem_Icc.mp b
  let m := A*q-1
  have aux := Nat.mul_le_mul ha lo
  have two : 2 ≤ m := by unfold m; omega
  have small : m.minFac < m := by
    have np : ¬ m.Prime := bad q hq
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    exact lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun e => np (e ▸ hp))
  obtain ⟨r,pr,lower,upper,e⟩ := splitFactors two hc small
  have pm := Nat.minFac_prime (show m ≠ 1 by omega)
  have top : m ≤ A*X := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hi)
  have rt : r ≤ m := Nat.le_of_dvd (by omega) ⟨m.minFac,e.symm.trans (mul_comm _ _)⟩
  have eq : m.minFac*r+1 = A*q := by rw [e]; unfold m; omega
  have back : (m.minFac*r+1)/A = q := by
    rw [eq,Nat.mul_div_cancel_left _ (by omega : 0 < A)]
  refine mem_image.mpr ⟨(m.minFac,r),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨pm.two_le,small.le.trans top⟩,
     mem_Icc.mpr ⟨pr.two_le,rt.trans top⟩⟩,pm,pr,lower,upper,
    ⟨q,eq⟩,?_,?_⟩,back⟩
  · exact back.symm ▸ prime
  · exact back.trans_le hi

/-- Lower sieve estimate along an unbounded sequence of cutoffs. -/
def H1 : Prop := ∀ p : ℕ, 300 < p → p.Prime → ∀ N : ℕ, ∃ X ≥ N,
  scale (p-1) X < ((survivors (p-1) X).card : ℝ)

/-- Eventual bilinear upper estimate with no least-factor test. -/
def H2 : Prop := ∀ p : ℕ, 300 < p → p.Prime → ∃ N : ℕ, ∀ X ≥ N,
  ((pairs (p-1) X).card : ℝ) ≤ scale (p-1) X

theorem main : H1 → H2 → OMA.R_oeis_a190273_R1.H2 := by
  intro low high p hp prime _
  obtain ⟨N,b⟩ := high p hp prime
  obtain ⟨X,hX,a⟩ := low p hp prime N
  by_contra no
  have h := cover (p-1) X (by omega) (by
    intro q hq pr
    have pq := (mem_filter.mp hq).2.1
    have d : p*q = (p-1)*q+q := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
      rw [add_mul,one_mul]
    have z := Nat.mul_le_mul_right q (show 3 ≤ p-1 by omega)
    exact no ⟨q,(p-1)*q-1,pq,pr,by have := pq.two_le; omega,by have := pq.two_le; omega⟩)
  exact (not_le_of_gt (a.trans_le (Nat.cast_le.mpr h))) (b X hX)

end
end OMA.R_oeis_a190273_R1_H2_R1

