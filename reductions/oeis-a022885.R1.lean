import OMAStatements.S_oeis_a022885
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a022885_R1
open Finset OMA.S_oeis_a022885
open scoped Classical
noncomputable section

open Filter

-- Two independent samples from the one-gap histogram.
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
  let g := fun i : ℕ => (↑(Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i) : ℚ)
  let c := fun q : ℚ => ((range N ×ˢ range N).filter fun ij => g ij.2 / g ij.1 = q).card
  ∀ U : Finset ℚ, 1 ∉ U → (∑ q ∈ U, (4*c q)^8) ≤ (3*c 1)^8

-- Squared discrepancy between lag two and independent sampling.
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
  let g := fun i : ℕ => (↑(Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i) : ℚ)
  let c := fun q : ℚ => ((range N ×ˢ range N).filter fun ij => g ij.2 / g ij.1 = q).card
  ∀ U : Finset ℚ, (∑ q ∈ U, (8*Nat.dist (N*countRatio N q) (c q))^2) < (c 1)^2

theorem stability (N : ℕ) (c a : ℚ → ℕ)
    (off : ∀ U : Finset ℚ, 1 ∉ U → (∑ q ∈ U, (4*c q)^8) ≤ (3*c 1)^8)
    (err : ∀ U : Finset ℚ, (∑ q ∈ U, (8*Nat.dist (N*a q) (c q))^2) < (c 1)^2)
    (q : ℚ) (hq : q ≠ 1) : a q < a 1 := by
  have go := off {q} (by simpa using Ne.symm hq)
  rw [sum_singleton] at go
  have gc : 4*c q ≤ 3*c 1 := by
    by_contra! h
    exact go.not_gt (Nat.pow_lt_pow_left h (by decide : 8 ≠ 0))
  have bound (r : ℚ) : 8*Nat.dist (N*a r) (c r) < c 1 := by
    have e := err {r}
    rw [sum_singleton] at e
    by_contra! he
    exact e.not_ge (Nat.pow_le_pow_left he 2)
  have x := bound q
  have y := bound 1
  unfold Nat.dist at x y
  by_contra! h
  have := Nat.mul_le_mul_left N h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a022885.main := by
  intro hist energy q hq
  unfold H1 at hist
  unfold H2 at energy
  filter_upwards [hist,energy] with N h e
  let g := fun i : ℕ => (↑(Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i) : ℚ)
  let c := fun q : ℚ => ((range N ×ˢ range N).filter fun ij => g ij.2 / g ij.1 = q).card
  exact stability N c (countRatio N) h e q hq

end
end OMA.R_oeis_a022885_R1
