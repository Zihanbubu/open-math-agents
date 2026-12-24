import OMAStatements.S_oeis_a135535
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a135535_R1
open Finset OMA.S_oeis_a135535
open scoped Classical
noncomputable section

def H1 : Prop := ∀ k p : ℕ, 0 < k → p.Prime → p ∣ 4^k-3 →
  p % 12 = 1 ∨ p % 12 = 11

def H2 : Prop := ∀ᶠ N : ℕ in Filter.atTop,
  let U := (Ico N (2^N)).filter fun k => 2^(k/2) ≤ (4^k-3 : ℕ).minFac
  2 * (U.filter fun k => ∃ p : ℕ, p.Prime ∧ p % 12 = 1 ∧ p ≤ 2^k ∧
    p ∣ 4^k-3).card < U.card

def H3 : Prop := ∀ᶠ N : ℕ in Filter.atTop,
  let U := (Ico N (2^N)).filter fun k => 2^(k/2) ≤ (4^k-3 : ℕ).minFac
  2 * (U.filter fun k => ∃ p : ℕ, p.Prime ∧ p % 12 = 11 ∧ p ≤ 2^k ∧
    p ∣ 4^k-3).card < U.card

theorem classes : H1 := by
  intro k p hk hp hd
  have h4 : 4 ≤ 4^k := Nat.le_self_pow (by omega) 4
  have h3 : 4^k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have he : 4^k % 2 = 0 := by rw [Nat.pow_mod]; norm_num [zero_pow hk.ne']
  have ne2 : p ≠ 2 := by intro h; subst p; omega
  have ne3 : p ≠ 3 := by intro h; subst p; omega
  have odd := (hp.odd_of_ne_two ne2)
  have pos := hp.two_le
  have three : ¬ 3 ∣ p := fun h => ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
  letI : Fact p.Prime := ⟨hp⟩
  have sq : IsSquare ((3:ℕ) : ZMod p) := by
    have e := (ZMod.natCast_eq_zero_iff (4^k-3) p).mpr hd
    rw [Nat.cast_sub (by omega : 3 ≤ 4^k),sub_eq_zero] at e
    refine ⟨(2:ZMod p)^k,?_⟩
    rw [← e,← mul_pow]
    push_cast
    norm_num
  have hp3 : (p : ZMod 3) = ((p%3 : ℕ) : ZMod 3) := by simp
  have cases : p%4 = 1 ∨ p%4 = 3 := by obtain ⟨a,ha⟩ := odd; omega
  rcases cases with h|h
  · have r := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h (by decide : 3 ≠ 2)).mp sq
    rw [hp3] at r
    have hn : p%3 ≠ 2 := by
      intro a
      rw [a] at r
      obtain ⟨z,hz⟩ := r
      fin_cases z <;> revert hz <;> decide
    omega
  · have r := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h (by decide : 3%4 = 3) ne3).mp sq
    rw [hp3] at r
    have hn : p%3 ≠ 1 := by
      intro a
      rw [a] at r
      exact r ⟨1,by simp⟩
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a135535.main := by
  intro classify one eleven
  unfold H2 at one
  unfold H3 at eleven
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨N,g,h₁,h₂⟩ := ((Filter.eventually_ge_atTop (M+5)).and (one.and eleven)).exists
  let U := (Ico N (2^N)).filter fun k => 2^(k/2) ≤ (4^k-3 : ℕ).minFac
  let A := fun r : ℕ => U.filter fun k => ∃ p : ℕ, p.Prime ∧ p%12=r ∧ p ≤ 2^k ∧ p ∣ 4^k-3
  change 2*(A 1).card < U.card at h₁
  change 2*(A 11).card < U.card at h₂
  by_contra! no
  have sub : U ⊆ A 1 ∪ A 11 := by
    intro k hk
    have t := (mem_Ico.mp (mem_filter.mp hk).1).1
    have growth : k < 4^k := (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_left (by decide) k)
    let x := 4^k-3
    have hi : M < x ∧ 1 < x := by unfold x; omega
    have hn : ¬ x.Prime := fun pr => hi.1.not_ge (no x ⟨pr,k,rfl⟩)
    have p := Nat.minFac_prime (show x ≠ 1 by omega)
    have d := Nat.minFac_dvd x
    have small : x.minFac ≤ 2^k := by
      by_contra! gt
      have f := Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)
      rw [← pow_mul,mul_comm k, pow_mul] at f
      have := Nat.minFac_sq_le_self (by omega : 0 < x) hn
      change 4^k < _ at f
      unfold x at *
      omega
    apply mem_union.mpr
    rcases classify k _ (by omega) p d with r|r
    · exact Or.inl (mem_filter.mpr ⟨hk,_,p,r,small,d⟩)
    · exact Or.inr (mem_filter.mpr ⟨hk,_,p,r,small,d⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  omega

end
end OMA.R_oeis_a135535_R1
