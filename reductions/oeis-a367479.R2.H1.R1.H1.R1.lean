import OMAReductions.R_oeis_a367479_R2_H1_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a367479_R2_H1_R1_H1_R1
open Finset OMA.S_oeis_a367479
open scoped Classical
noncomputable section

open OMA.R_oeis_a367479_R2 OMA.R_oeis_a367479_R2_H1_R1 Function

-- Use the orbit estimates of @MBimrose and @sknowledge1.
-- C counts prime seeds surviving one block. D counts seeds surviving two
-- consecutive blocks, with no cutoff on the intermediate value.
/-- A one-block sieve bound at logarithmic time. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ y : ℕ, B ≤ y →
    let X := (y - 1)^2
    let L := Nat.log 2 y
    let C := ((range (X + 1)).filter fun x => x.Prime ∧
      ∀ j < L, (step^[j] x) % 6 = 5).card
    4 * C^2 ≤ X * Nat.sqrt y

/-- An upper correlation estimate with a square-root error in y. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ y : ℕ, B ≤ y →
    let X := (y - 1)^2
    let L := Nat.log 2 y
    let C := ((range (X + 1)).filter fun x => x.Prime ∧
      ∀ j < L, (step^[j] x) % 6 = 5).card
    let D := ((range (X + 1)).filter fun x => x.Prime ∧
      ∀ j < L + L, (step^[j] x) % 6 = 5).card
    2 * X * D ≤ 4 * C^2 + X * Nat.sqrt y

theorem main : H1 → H2 → OMA.R_oeis_a367479_R2_H1_R1.H1 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ p hp _ _
  by_contra! stay
  have inc (x : ℕ) (hx : x.Prime) (hz : x % 6 = 5) : x < step x := by
    rw [step, if_pos hz]
    exact lt_of_lt_of_le (by have := ceilSqrt_ge_two hx; omega) (nextPrime_spec _).2
  have rise : StrictMono (fun i : ℕ => step^[i] p) := by
    apply strictMono_nat_of_lt_succ
    intro i
    change step^[i] p < step^[i + 1] p
    rw [Function.iterate_succ_apply']
    exact inc _ (iterate_prime hp i) (stay i)
  let m := B₁ + B₂ + 1000
  let y := step^[m] p
  have my : B₁ + B₂ + 1000 ≤ y := rise.id_le m
  have py : y.Prime := iterate_prime hp m
  let X := (y - 1)^2
  let L := Nat.log 2 y
  let S := (range (X + 1)).filter fun x => x.Prime ∧
    ∀ j < L + L, (step^[j] x) % 6 = 5
  have incl : (range (y.sqrt + 1)).image (fun i => step^[i] y) ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), iterate_prime py i, ?_⟩
    · exact short_orbit_bound py (by omega) (Nat.le_of_lt_succ (mem_range.mp hi))
    · intro j _
      dsimp only [y]
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact stay _
  have inj : Function.Injective (fun i => step^[i] y) := by
    intro i j he
    dsimp only [y] at he
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at he
    exact Nat.add_right_cancel (rise.injective he)
  have card := card_le_card incl
  rw [card_image_of_injective _ inj, card_range] at card
  have hx : 0 < X := pow_pos (show 0 < y - 1 by omega) 2
  have a := h₁ y (by omega)
  have b := h₂ y (by omega)
  dsimp only at a b
  have too : X * y.sqrt < X * S.card := Nat.mul_lt_mul_of_pos_left card hx
  dsimp only [S, L, X] at too
  linarith only [too, a, b]

end
end OMA.R_oeis_a367479_R2_H1_R1_H1_R1
