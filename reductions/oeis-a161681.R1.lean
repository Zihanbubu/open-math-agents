import OMAStatements.S_oeis_a161681
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a161681_R1
open Finset OMA.S_oeis_a161681
open scoped Classical
noncomputable section

def H1 : Prop := ∀ a b z : ℕ, (4*a+3)^3 ≠ (2*b)^2 + z^2

def H2 : Prop := ∀ K : ℕ, ∃ k > K, let X := 2^k
  X^2 * (16*X^2*(6*k+11)) <
    ∑ t ∈ range (X^2), ((range (X^3)).filter fun m =>
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ (4*(X^2+t)+3)^3 - (2*m)^2 = p^e).card

theorem localObstruction : H1 := by
  intro a b z eq
  have h := congrArg (· % 4) eq
  rw [Nat.pow_mod (4*a+3), Nat.add_mod (4*a), Nat.mul_mod 4,
    Nat.add_mod ((2*b)^2), Nat.pow_mod (2*b), Nat.pow_mod z] at h
  have e : (2*b)%4 = 0 ∨ (2*b)%4 = 2 := by omega
  have := Nat.mod_lt z (by decide : 0 < 4)
  rcases e with e|e <;> rw [e] at h <;> interval_cases z%4 <;> norm_num at h

theorem window {X t m : ℕ} (hx : 1 ≤ X) (ht : t < X^2) (hm : m < X^3) :
    (2*m)^2 + X < (4*(X^2+t)+3)^3 ∧ (4*(X^2+t)+3)^3 < 2048*X^6 := by
  have h6 := Nat.pow_le_pow_right hx (by decide : 1 ≤ 6)
  rw [pow_one] at h6
  have a := Nat.pow_le_pow_left hm.le 2
  have l := Nat.pow_le_pow_left (show 4*X^2 ≤ 4*(X^2+t)+3 by omega) 3
  have u := Nat.pow_le_pow_left (show 4*(X^2+t)+3 ≤ 8*X^2 by omega) 3
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161681.main := by
  intro nonsq many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let X := 2^k
  have hx : k < X := Nat.lt_two_pow_self
  let E := (range (16*X^2) ×ˢ range (6*k+11)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  apply count.not_ge
  have const : X^2 * (16*X^2*(6*k+11)) =
      ∑ _t ∈ range (X^2), 16*X^2*(6*k+11) := by simp
  change (∑ t ∈ range (X^2), ((range (X^3)).filter fun m =>
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ (4*(X^2+t)+3)^3 - (2*m)^2 = p^e).card) ≤ X^2 * (16*X^2*(6*k+11))
  rw [const]
  refine sum_le_sum ?_
  intro t ht
  have rt := mem_range.mp ht
  let I := (range (X^3)).filter fun m =>
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ (4*(X^2+t)+3)^3 - (2*m)^2 = p^e
  let f (m : ℕ) := (4*(X^2+t)+3)^3 - (2*m)^2
  have inj : Set.InjOn f I := by
    intro m hm n hn eq
    have am := (window (show 1 ≤ X by omega) rt (mem_range.mp (mem_filter.mp hm).1)).1
    have an := (window (show 1 ≤ X by omega) rt (mem_range.mp (mem_filter.mp hn).1)).1
    unfold f at eq
    rcases lt_trichotomy m n with h|h|h
    · have := Nat.pow_lt_pow_left (by omega : 2*m < 2*n) (by decide : 2 ≠ 0)
      omega
    · exact h
    · have := Nat.pow_lt_pow_left (by omega : 2*n < 2*m) (by decide : 2 ≠ 0)
      omega
  have sub : I.image f ⊆ E := by
    intro y hy
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    obtain ⟨hw,p,e,pr,pos,eq⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := window (show 1 ≤ X by omega) rt (mem_range.mp hw)
    have one : e ≠ 1 := by
      rintro rfl
      rw [pow_one] at eq
      have := none p ⟨pr,_,_,eq.symm⟩
      omega
    have two : e ≠ 2 := by
      rintro rfl
      exact nonsq (X^2+t) m p (by omega)
    have top : p^e < 2048*X^6 := by omega
    have bp : p < 16*X^2 := by
      by_contra! big
      have q := (Nat.pow_le_pow_left big 3).trans (Nat.pow_le_pow_right pr.pos (by omega : 3 ≤ e))
      linarith
    have be : e < 6*k+11 := by
      by_contra! big
      have q := (Nat.pow_le_pow_right (by decide : 0 < 2) big).trans (Nat.pow_le_pow_left pr.two_le _)
      rw [pow_add, mul_comm 6 k, pow_mul] at q
      change X^6*2^11 ≤ p^e at q
      linarith
    exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,eq.symm⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  apply le.trans
  unfold E
  apply le_trans card_image_le
  simp

end
end OMA.R_oeis_a161681_R1
