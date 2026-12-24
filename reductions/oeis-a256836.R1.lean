import OMAStatements.S_oeis_a256836
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a256836_R1
open Finset OMA.S_oeis_a256836
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n p Y : ℕ, 65 ≤ Y → p.Prime → 2*Y^2 ≤ p → p ≤ n →
    p ∣ n^2+4096 → p%4=1 ∧ p+Y ≤ n ∧ p ∣ (n-p)^2+4096

def H2 : Prop := ∀ K : ℕ, ∃ k > K, let Y := 2^k
  Y^3 < 3*k*((Ico (Y^3) (2*Y^3)).filter fun n => 2*Y^2 ≤ (n^2+4096).minFac).card

def H3 : Prop := ∃ K : ℕ, ∀ k > K, let Y := 2^k
  let R := (Ico (Y^3) (2*Y^3)).filter fun n => 2*Y^2 ≤ (n^2+4096).minFac
  let D := (Ico (2*Y^2) (2*Y^3)).filter fun p => p.Prime ∧ p%4=1
  3*k * (∑ p ∈ D, (R.filter fun n => p+Y ≤ n ∧ p ∣ (n-p)^2+4096).card) ≤ Y^3

theorem offset : H1 := by
  intro n p Y hY hp big le hd
  letI : Fact p.Prime := ⟨hp⟩
  have g : 64 < p := by nlinarith
  have eq := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at eq
  have nz : (64 : ZMod p) ≠ 0 := by
    simpa using ((ZMod.natCast_eq_zero_iff 64 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) g))
  have sq : IsSquare (-1 : ZMod p) := by
    refine ⟨(n : ZMod p)/64,?_⟩
    rw [← pow_two, div_pow,eq_div_iff (pow_ne_zero 2 nz)]
    linear_combination -eq
  have mod4 := ZMod.exists_sq_eq_neg_one_iff.mp sq
  have h : p%4=1 := by
    rcases hp.eq_two_or_odd with e|e <;> omega
  have d : p ∣ (n-p)^2+4096 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub le,ZMod.natCast_self,sub_zero]
    push_cast
    exact eq
  refine ⟨h,?_,d⟩
  by_contra! near
  have sm := Nat.pow_le_pow_left (by omega : n-p ≤ Y) 2
  have l := Nat.le_of_dvd (by positivity) d
  nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a256836.main := by
  intro shift many upper
  obtain ⟨K,hK⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many (N+K+2048)
  let Y := 2^k
  let R := (Ico (Y^3) (2*Y^3)).filter fun n => 2*Y^2 ≤ (n^2+4096).minFac
  let D := (Ico (2*Y^2) (2*Y^3)).filter fun p => p.Prime ∧ p%4=1
  let B (p : ℕ) := R.filter fun n => p+Y ≤ n ∧ p ∣ (n-p)^2+4096
  have hy : k < Y := Nat.lt_two_pow_self
  have ly := Nat.pow_le_pow_right (show 1 ≤ Y by omega) (by decide : 1 ≤ 3)
  rw [pow_one] at ly
  by_contra! none
  apply count.not_ge
  refine le_trans (Nat.mul_le_mul_left (3*k) (le_trans (card_le_card ?_) (card_biUnion_le (s:=D) (t:=B)))) (hK k (by omega))
  intro n hn
  obtain ⟨hw,rough⟩ := mem_filter.mp hn
  obtain ⟨lo,hi⟩ := mem_Ico.mp hw
  change Y^3 ≤ n at lo
  change n < 2*Y^3 at hi
  change 2*Y^2 ≤ (n^2+4096).minFac at rough
  have np : ¬ Nat.Prime (n^2+4096) := by
    intro pr
    have := none _ ⟨pr,n,rfl⟩
    nlinarith
  let p := (n^2+4096).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have top : p ≤ n := by
    by_contra! f
    have l := Nat.pow_le_pow_left (by omega : n+1 ≤ p) 2
    have s : p^2 ≤ n^2+4096 := Nat.minFac_sq_le_self (by positivity) np
    nlinarith
  obtain ⟨h,l,d⟩ := shift n p Y (by omega) hp rough top (Nat.minFac_dvd _)
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ico.mpr ⟨rough,by omega⟩,hp,h⟩,
    mem_filter.mpr ⟨hn,l,d⟩⟩

end
end OMA.R_oeis_a256836_R1
