import OMAReductions.R_oeis_a356026_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a356026_R1_H4_R1
open OMA.S_oeis_a356026

/-- Transport from a seed in the boundary strip has a closed label,
uniformly for either choice of the low bit. -/
def H1 : Prop :=
  let flight := fun (s : Bool) (k n : ℕ) (f : ℕ → ℕ) =>
    ∀ j, k ≤ j → j < n → f j ≤ 2*j ∧ f j ≠ j ∧ f (j+1) =
      if f j < j then 2*(j-1-f j) + (if s then 0 else 1)
      else 2*(f j-j-1) + (if s then 1 else 0)
  ∀ (s : Bool) (k n : ℕ) (f : ℕ → ℕ),
  k ≤ n → 2*k ≤ f k+2 → flight s k n f → row s n (f n) = f k + k + 1

/-- Synchronous first hits for two integer maps. Only three possible
initial states at each starting time, no expulsion arrays involved. -/
def H2 : Prop :=
  let flight := fun (s : Bool) (k n : ℕ) (f : ℕ → ℕ) =>
    ∀ j, k ≤ j → j < n → f j ≤ 2*j ∧ f j ≠ j ∧ f (j+1) =
      if f j < j then 2*(j-1-f j) + (if s then 0 else 1)
      else 2*(f j-j-1) + (if s then 1 else 0)
  ∀ B : ℕ, ∃ (k n : ℕ) (f g : ℕ → ℕ),
  B < k ∧ k ≤ n ∧ 2*k ≤ f k+2 ∧ f k ≤ 2*k ∧ f k = g k ∧
  flight false k n f ∧ flight true k n g ∧ f n = n ∧ g n = n

theorem main : H1 → H2 → OMA.R_oeis_a356026_R1.H4 := by
  intro transport hits
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨k,n,f,g,lt,le,bd,_,start,u,v,hf,hg⟩ := hits B
  have l := transport false k n f le bd u
  have r := transport true k n g le (by omega) v
  rw [hf,start] at l
  rw [hg] at r
  exact (lt.trans_le le).not_ge (cap (show a n = b n from l.trans r.symm))

end OMA.R_oeis_a356026_R1_H4_R1
