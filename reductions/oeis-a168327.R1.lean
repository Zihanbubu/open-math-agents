import OMAStatements.S_oeis_a168327
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a168327_R1
open Finset OMA.S_oeis_a168327
open scoped Classical
noncomputable section

def H1 : Prop := ∀ k n : ℕ, 3*10^k ≤ n → n < 4*10^k →
  prefixOne (n^3) = 100*(10^k)^3+n^3

def H2 : Prop := ∀ k n : ℕ, 0 < k → n%4 = 3 → n%3 = 1 → ∀ y e : ℕ,
  2 ≤ e → e < 5 → 100*(10^k)^3+n^3 ≠ y^e

def H3 : Prop := ∀ K : ℕ, ∃ j > K, let X := 10^(5*j)
  10^(3*j+1)*(60*j+12) < ((Ico (3*X) (4*X)).filter fun n =>
    n%4 = 3 ∧ n%3 = 1 ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ 100*X^3+n^3 = p^e).card

theorem digits : H1 := by
  intro k n hl hu
  have h : 0 < (10^k)^3 := by positivity
  have lo : 10^(3*k+1) ≤ n^3 := by
    rw [pow_succ,mul_comm 3 k,pow_mul]
    have t := Nat.pow_le_pow_left hl 3
    rw [mul_pow] at t
    linarith
  have hi : n^3 < 10^(3*k+2) := by
    rw [pow_add,mul_comm 3 k,pow_mul]
    have t := Nat.pow_le_pow_left hu.le 3
    rw [mul_pow] at t
    linarith
  have len : (Nat.digits 10 (n^3)).length = 3*k+2 := by
    have a := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hi
    have b : ¬ (Nat.digits 10 (n^3)).length ≤ 3*k+1 :=
      fun e => lo.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mp e)
    omega
  unfold prefixOne
  rw [len,pow_add,mul_comm 3 k,pow_mul]
  ring

theorem exceptions : H2 := by
  intro k n hk h4 h3 y e hl hu eq
  have sq : ∀ z : ℕ, 100*(10^k)^3+n^3 ≠ z^2 := by
    intro z hz
    have he := congrArg (· % 4) hz
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod n, Nat.pow_mod z, h4] at he
    have := Nat.mod_lt z (by decide : 0 < 4)
    interval_cases z % 4 <;> norm_num at he
  interval_cases e
  · exact sq y eq
  · have he := congrArg (· % 9) eq
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod (10^k), Nat.pow_mod 10,
        Nat.pow_mod n, Nat.pow_mod y] at he
    have ht : (10:ℕ) % 9 = 1 := rfl
    rw [ht,one_pow] at he
    have a : n%9 = 1 ∨ n%9 = 4 ∨ n%9 = 7 := by omega
    have := Nat.mod_lt y (by decide : 0 < 9)
    rcases a with h|h|h <;> rw [h] at he <;> interval_cases y % 9 <;> norm_num at he
  · exact sq (y^2) (by rw [← pow_mul y]; exact eq)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a168327.main := by
  intro dig nonsmall many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j,hj,count⟩ := many N
  let X : ℕ := 10^(5*j)
  let I := (Ico (3*X) (4*X)).filter fun n =>
    n%4 = 3 ∧ n%3 = 1 ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ 100*X^3+n^3 = p^e
  let f (n : ℕ) := 100*X^3+n^3
  let E := (range (10^(3*j+1)) ×ˢ range (60*j+12)).image fun z : ℕ × ℕ => z.1 ^ z.2
  have gx : 5*j < X := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  by_contra! none
  have sub : I.image f ⊆ E := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,h4,h3,p,e,pr,pos,eq⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have ge : 5 ≤ e := by
      have one : e ≠ 1 := by
        rintro rfl
        rw [pow_one] at eq
        have h := none p ⟨pr,n,by omega,eq.symm.trans (dig _ _ lo hi).symm⟩
        have h1 := Nat.pow_le_pow_right (show 1 ≤ n by omega) (by decide : 1 ≤ 3)
        rw [pow_one] at h1
        omega
      by_contra! bad
      exact nonsmall (5*j) n (by omega) h4 h3 p e (by omega) bad eq
    have top : p^e < 10^(15*j+3) := by
      rw [← eq,pow_add,show 15*j=5*j*3 by omega,pow_mul]
      have t := Nat.pow_le_pow_left hi.le 3
      rw [mul_pow] at t
      change 100*X^3+n^3 < X^3*10^3
      have hx : 0 < X := by omega
      linarith [show 0 < X^3 by positivity]
    have bp : p < 10^(3*j+1) := by
      by_contra! big
      have q := (Nat.pow_le_pow_left big 5).trans (Nat.pow_le_pow_right pr.pos ge)
      rw [← pow_mul] at q
      exact top.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 15*j+3 ≤ (3*j+1)*5)).trans q)
    have be : e < 60*j+12 := by
      by_contra! big
      have g := Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) (15*j+3)
      rw [← pow_mul] at g
      exact top.not_ge (g.trans ((Nat.pow_le_pow_right (by decide) (by omega : 4*(15*j+3) ≤ e)).trans (Nat.pow_le_pow_left pr.two_le _)))
    exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,eq.symm⟩
  have sm : StrictMono f := fun _ _ h => Nat.add_lt_add_left (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)) _
  have le := card_le_card sub
  rw [card_image_of_injective _ sm.injective] at le
  have size : E.card ≤ 10^(3*j+1)*(60*j+12) := by
    unfold E
    apply le_trans card_image_le
    simp
  exact count.not_ge (le.trans size)

end
end OMA.R_oeis_a168327_R1
