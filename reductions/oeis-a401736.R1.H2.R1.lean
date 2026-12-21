import OMAReductions.R_oeis_a401736_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a401736_R1_H2_R1
open Finset OMA.S_oeis_a401736
open scoped Classical
noncomputable section

-- Building on the periodic-row idea in the team notes by
-- @SentienceLogic (#756586-7) and the cross-row obstruction by @billylubanski (#2409268).
-- We allow the witnessing row m to be anywhere, and w may occur only
-- once on this progression. No density, diagonal bound, or large
-- starting row is imposed in the return criterion.

/-- One-dimensional dynamics of each fixed row. -/
def H1 : Prop := ∀ m : ℕ, ∃ B p : ℕ, 0 < p ∧
  ∀ n ≥ B, color m (n+p) = color m n

/-- The palette of every progression meets the set of colours
repeated arbitrarily late on it by some fixed row of that colour. -/
def H2 : Prop := ∀ a t : ℕ, 0 < t →
  ∃ w m : ℕ, color m m = color (a+t*w) (a+t*w) ∧
    ∀ B : ℕ, ∃ j : ℕ, B ≤ a+t*j ∧ color m (a+t*j) = color m m

lemma forbid (m n : ℕ) (hm : m < n) (he : color m n = color m m) :
    color n n ≠ color m m := by
  intro h
  apply OMA.R_oeis_a401736_R1.color_spec n n (n-m) (by omega) (by omega) (by omega)
  rw [show n-(n-m) = m by omega, h, OMA.R_oeis_a401736_R1.color_symm n m, he]
  exact ⟨rfl,rfl,rfl⟩

lemma escape (hp : H1) (hr : H2) (S : Finset ℕ) :
    ∀ a t : ℕ, 0 < t → (∀ j, color (a+t*j) (a+t*j) ∈ S) → False := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a t ht hS
    obtain ⟨w,m,hw,hm⟩ := hr a t ht
    obtain ⟨B,p,hp0,he⟩ := hp m
    obtain ⟨j,hj,heq⟩ := hm (B+m+1)
    let x := a+t*j
    have hB : B ≤ x := by unfold x; omega
    have hmx : m < x := by unfold x; omega
    have hstep : ∀ k : ℕ, color m (x+p*k) = color m m := by
      intro k
      induction k with
      | zero => simpa [x] using heq
      | succ k ihk =>
        rw [Nat.mul_succ, ← add_assoc, he _ (by omega), ihk]
    have hc : color m m ∈ S := hw.symm ▸ hS w
    apply ih (S.erase (color m m)) (erase_ssubset hc) x (p*t) (Nat.mul_pos hp0 ht)
    intro k
    apply mem_erase.mpr
    constructor
    · apply forbid m _ (by omega)
      rw [mul_assoc]
      exact hstep (t*k)
    · rw [show x+p*t*k = a+t*(j+p*k) by unfold x; ring]
      exact hS _
theorem main : H1 → H2 → OMA.R_oeis_a401736_R1.H2 := by
  intro hp hr u v _ _
  by_contra! h
  exact escape hp hr (range (color u v)) 0 1 (by decide)
    (fun j => mem_range.mpr (h _))

end
end OMA.R_oeis_a401736_R1_H2_R1
