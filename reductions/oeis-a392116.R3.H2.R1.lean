import OMAReductions.R_oeis_a392116_R3
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a392116_R3_H2_R1
open Finset
open scoped Classical
noncomputable section

/-- Sparse exceptional set, uniform in a single positive-slope progression. -/
def H1 : Prop := ∀ Q a X Y C : ℕ, 0 < Q → a+X*Q ≤ Y → Y < (C+1)^3 →
  ((Icc 1 X).filter fun t => IsPrimePow (a+t*Q) ∧ ¬ (a+t*Q).Prime).card ≤
    Nat.sqrt Y + C * Nat.log 2 Y

/-- A single finite interval on which the prime-power correlation
beats the square-root error. No primality test on the two values. -/
def H2 : Prop := ∀ Q a b : ℕ, 0 < Q → a < b →
  (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ a+t*Q ∧ ¬ l ∣ b+t*Q) →
  ∃ X C : ℕ, b+X*Q < (C+1)^3 ∧
    2 * (Nat.sqrt (b+X*Q) + C * Nat.log 2 (b+X*Q)) <
    ((Icc 1 X).filter fun t => IsPrimePow (a+t*Q) ∧ IsPrimePow (b+t*Q)).card

theorem main : H1 → H2 → OMA.R_oeis_a392116_R3.H2 := by
  intro sparse count Q a b pos ab local_ok
  obtain ⟨X,C,cube,large⟩ := count Q a b pos ab local_ok
  let bad := fun c : ℕ => (Icc 1 X).filter fun t =>
    IsPrimePow (c+t*Q) ∧ ¬ (c+t*Q).Prime
  have l : (bad a).card ≤ Nat.sqrt (b+X*Q) + C * Nat.log 2 (b+X*Q) :=
    sparse Q a X _ C pos (by omega) cube
  have r : (bad b).card ≤ Nat.sqrt (b+X*Q) + C * Nat.log 2 (b+X*Q) :=
    sparse Q b X _ C pos le_rfl cube
  by_contra no
  have sub : ((Icc 1 X).filter fun t => IsPrimePow (a+t*Q) ∧ IsPrimePow (b+t*Q)) ⊆
      bad a ∪ bad b := by
    intro t ht
    obtain ⟨mem,u,v⟩ := mem_filter.mp ht
    by_cases h : (a+t*Q).Prime
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,v,fun e =>
        no ⟨t,(mem_Icc.mp mem).1,h,e⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,u,h⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end
end OMA.R_oeis_a392116_R3_H2_R1
