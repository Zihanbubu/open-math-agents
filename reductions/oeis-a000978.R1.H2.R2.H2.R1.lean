import OMAReductions.R_oeis_a000978_R1_H2_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a000978_R1_H2_R2_H2_R1
open Finset OMA.S_oeis_a000978
open scoped Classical
noncomputable section

/-- Exclude nontrivial idempotents, allowing arbitrary prime powers. -/
def H1 : Prop := ∀ B : ℕ, ∃ p > B, p.Prime ∧ Odd p ∧
  ∀ z : ℕ, z^2 ≡ z [MOD W p] → z ≡ 0 [MOD W p] ∨ z ≡ 1 [MOD W p]

/-- Existence of a non-Wieferich divisor, allowing arbitrary cofactors. -/
def H2 : Prop := ∃ T : ℕ, ∀ p > T, p.Prime → Odd p →
  ∃ q > 3, q.Prime ∧ q ∣ W p ∧ ¬ q^2 ∣ 2^(q-1)-1

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R2.H2 := by
  rintro idem ⟨T,divs⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hp,pp,po,hi⟩ := idem (T+B+4)
  obtain ⟨q,hq,qp,hd,nw⟩ := divs p (by omega) pp po
  refine ⟨p,⟨po,?_⟩,by omega⟩
  have dw : W p ∣ 2^p+1 := by
    have h : 3 ∣ 2^p+1 := by simpa using po.nat_add_dvd_pow_add_pow 2 1
    exact ⟨3, (Nat.div_mul_cancel h).symm⟩
  have aux (r : ℕ) (hr : r ∣ W p) : (2:ZMod r)^(2*p)=1 := by
    have g := (ZMod.natCast_eq_zero_iff _ r).mpr (hr.trans dw)
    push_cast at g
    rw [mul_comm 2 p,pow_mul,eq_neg_of_add_eq_zero_left g]
    ring
  let : Fact q.Prime := ⟨qp⟩
  have pd : p ∣ q-1 := by
    have e : (4:ZMod q)^p = 1 := by
      rw [show (4:ZMod q) = 2^2 by ring,← pow_mul]
      exact aux q hd
    have nz : (4:ZMod q) ≠ 0 := by
      intro h
      rw [h,zero_pow pp.ne_zero] at e
      exact zero_ne_one e
    have o : orderOf (4:ZMod q) = p := by
      rcases (Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one e) with h|h
      · have g := pow_orderOf_eq_one (4:ZMod q)
        rw [h,pow_one] at g
        have z : ((3:ℕ):ZMod q) = 0 := by push_cast;linear_combination g
        have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp z)
        omega
      exact h
    rw [← o]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have even : 2 ∣ q-1 := by
    have := qp.eq_two_or_odd.resolve_left (by omega)
    omega
  have simple : ¬ q^2 ∣ W p := by
    intro sq
    obtain ⟨k,hk⟩ := po.coprime_two_left.mul_dvd_of_dvd_of_dvd even pd
    apply nw
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have ht : q-1 < 2^(q-1) := Nat.lt_two_pow_self
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hk,pow_mul,aux _ sq,one_pow,sub_self]
  obtain ⟨r,hr⟩ := hd
  have co : q.Coprime r := by
    apply qp.coprime_iff_not_dvd.mpr
    intro e
    apply simple
    rw [hr,sq]
    exact Nat.mul_dvd_mul_left _ e
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder co 0 1
  have he : z^2 ≡ z [MOD W p] := by
    rw [hr]
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    constructor
    · exact (show z^2 ≡ 0 [MOD q] by simpa using hz.pow 2).trans hz.symm
    · exact (show z^2 ≡ 1 [MOD r] by simpa using hz'.pow 2).trans hz'.symm
  rcases hi z he with g|g
  · have h : 1 ≡ 0 [MOD r] := hz'.symm.trans (g.of_dvd ⟨q,hr.trans (mul_comm _ _)⟩)
    have := Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp h)
    rw [hr,this,mul_one]
    exact qp
  · have h : 1 ≡ 0 [MOD q] := (g.of_dvd ⟨r,hr⟩).symm.trans hz
    have := Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp h)
    omega

end
end OMA.R_oeis_a000978_R1_H2_R2_H2_R1

