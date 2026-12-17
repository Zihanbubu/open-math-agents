import OMAReductions.R_oeis_a108144_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a108144_R1_H1_R1
open Finset OMA.S_oeis_a108144
open scoped Classical
noncomputable section

/-- Small-factor events, with no primality condition on the linear form. -/
def H1 : Prop := ∀ B : ℕ, ∃ k > B, k.Prime ∧ k % 12 = 11 ∧
  Nat.minFac (2^k-1) < 8*k+1

/-- Supplementary law at two, only the obstructed class needed here. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 3 → ¬ IsSquare (2 : ZMod p)

theorem main : H1 → H2 → OMA.R_oeis_a108144_R1.H1 := by
  intro small law
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k,hk,hp,hres,hs⟩ := small B
  let m := 2^k-1
  let p := m.minFac
  have mt : k < 2^k := Nat.lt_two_pow_self
  have pp : p.Prime := Nat.minFac_prime (by unfold m;omega)
  change p < 8*k+1 at hs
  have hd : p ∣ m := Nat.minFac_dvd _
  let : Fact p.Prime := ⟨pp⟩
  have e : (2:ZMod p)^k = 1 := by
    have h₀ := (ZMod.natCast_eq_zero_iff m p).mpr hd
    unfold m at h₀
    rw [Nat.cast_sub (by omega)] at h₀
    push_cast at h₀
    exact sub_eq_zero.mp h₀
  have h2 : (2:ZMod p) ≠ 0 := by
    intro z
    rw [z,zero_pow hp.ne_zero] at e
    exact zero_ne_one e
  have ho : orderOf (2:ZMod p) = k := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one e) with h|h
    · have ha := pow_orderOf_eq_one (2:ZMod p)
      rw [h,pow_one] at ha
      have hx : (1:ZMod p)=0 := by linear_combination ha
      exact absurd hx one_ne_zero
    exact h
  have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)
  rw [ho] at h
  have pl := pp.two_le
  obtain ⟨d,hx⟩ := h
  have lt : d < 8 := by
    by_contra! hh
    have := Nat.mul_le_mul_left k hh
    omega
  have odd : p%2 = 1 := pp.eq_two_or_odd.resolve_left (by
    intro h
    have : k ≤ p-1 := Nat.le_of_dvd (by omega) ⟨d,hx⟩
    omega)
  have n3 : ¬ 3 ∣ p := by
    intro hv
    have : k ≤ p-1 := Nat.le_of_dvd (by omega) ⟨d,hx⟩
    rcases pp.eq_one_or_self_of_dvd 3 hv with h|h <;> omega
  have good : p%8 ≠ 3 := by
    intro h
    apply law p pp h
    refine ⟨2^((k+1)/2),?_⟩
    rw [← pow_add, show (k+1)/2+(k+1)/2 = k+1 by omega, pow_succ, e, one_mul]
  have safe : p = 2*k+1 := by
    interval_cases d <;> omega
  exact ⟨k,⟨hp,safe ▸ pp⟩,hk⟩

end
end OMA.R_oeis_a108144_R1_H1_R1

