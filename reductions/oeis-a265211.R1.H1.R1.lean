import OMAReductions.R_oeis_a265211_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a265211_R1_H1_R1
open Finset OMA.S_oeis_a265211
open scoped Classical
noncomputable section

/-- Unbounded short-root count, without imposing any residue class. -/
def H1 : Prop :=
  let roots := fun N : ℕ => (range N).filter fun r =>
    4 ≤ r ∧ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ r^2-6 ∧ r^2 < 20*p
  ∀ K : ℕ, ∃ N : ℕ, K < (roots N).card

/-- Positive density for the two roots of 6 modulo 10 together. -/
def H2 : Prop :=
  let roots := fun N : ℕ => (range N).filter fun r =>
    4 ≤ r ∧ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ r^2-6 ∧ r^2 < 20*p
  let paired := fun N => (roots N).filter fun r => r%10 = 4 ∨ r%10 = 6
  ∃ C : ℕ, ∀ N : ℕ, (roots N).card ≤ 100 * (paired N).card + C

/-- One-sided reflection bias estimate within this local family. -/
def H3 : Prop :=
  let roots := fun N : ℕ => (range N).filter fun r =>
    4 ≤ r ∧ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ r^2-6 ∧ r^2 < 20*p
  let paired := fun N => (roots N).filter fun r => r%10 = 4 ∨ r%10 = 6
  ∃ D : ℕ, ∀ N : ℕ,
  ((paired N).filter (fun r => r%10 = 6)).card ≤
    3 * ((paired N).filter (fun r => r%10 = 4)).card + D

private theorem convert_root {N r : ℕ} (hr : r ∈ (((range N).filter fun r =>
      4 ≤ r ∧ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ r^2-6 ∧ r^2 < 20*p).filter
        fun r => r%10 = 4 ∨ r%10 = 6)) (end4 : r%10 = 4) :
    r^2 ∈ a265211Set ∧ ∃ x : ℕ, r^2 = (10*x+4)^2 := by
  obtain ⟨_,ge,p,hp,gt,dvd,lt⟩ := mem_filter.mp (mem_filter.mp hr).1
  have eq : r = 10*(r/10)+4 := by omega
  have big : 6 < r^2 := by nlinarith
  have ten : 10 ∣ r^2-6 := by
    refine ⟨10*(r/10)^2+8*(r/10)+1,?_⟩
    apply Nat.sub_eq_of_eq_add
    conv => lhs; rw [eq]
    ring
  have cop : p.Coprime 10 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have le := Nat.le_of_dvd (by decide : 0 < 10) h
    interval_cases p <;> norm_num at *)
  obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd dvd ten
  have lo : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  have hi : k < 2 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (p*10) h
    omega
  rw [show k = 1 by omega,mul_one] at hk
  have pr : (r^2/10).Prime := by rw [show r^2/10 = p by omega]; exact hp
  exact ⟨⟨⟨r,by ring⟩,pr⟩,
    r/10,congrArg (fun x : ℕ => x^2) eq⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a265211_R1.H1 := by
  let roots := fun N : ℕ => (range N).filter fun r =>
    4 ≤ r ∧ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ r^2-6 ∧ r^2 < 20*p
  let paired := fun N => (roots N).filter fun r => r%10 = 4 ∨ r%10 = 6
  rintro many ⟨C,density⟩ ⟨D,bias⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨N,large⟩ := many (100*(4*(B+1)+D)+C)
  have small : ((paired N).filter (fun r => r%10 = 4)).card ≤ B+1 := by
    rw [← card_range (B+1)]
    apply card_le_card
    intro r hr
    obtain ⟨h,h4⟩ := mem_filter.mp hr
    have bd : r^2 ≤ B := cap (convert_root h h4)
    exact mem_range.mpr (by nlinarith)
  have cover : paired N ⊆ ((paired N).filter (fun r => r%10 = 4)) ∪
      ((paired N).filter (fun r => r%10 = 6)) := by
    intro r hr
    rcases (mem_filter.mp hr).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  have h₁ : (roots N).card ≤ 100 * (paired N).card + C := density N
  have h₂ : ((paired N).filter (fun r => r%10 = 6)).card ≤
      3 * ((paired N).filter (fun r => r%10 = 4)).card + D := bias N
  change 100*(4*(B+1)+D)+C < (roots N).card at large
  omega

end
end OMA.R_oeis_a265211_R1_H1_R1
