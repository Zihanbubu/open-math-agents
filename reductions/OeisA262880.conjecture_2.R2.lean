import FormalConjectures.OEIS.«262880»

-- Reduction OeisA262880.conjecture_2.R2 of Sums of a triangular number and three weighted cubes — conjecture 2
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Use the exceptional set of the ternary subform, and estimate sixfold
incidences on a translated cubic sample. Repetitions in the sextuple
are allowed. This asks for quantitative nonconcentration, not just
one representation. The analogous fourth moment with constant four
fails at (3,6), n=1501. Both estimates below are open.
-/
namespace OMA.R_OeisA262880_conjecture_2_R2
open OeisA262880 Finset
open scoped Classical

def H1 : Prop :=
  ∀ p ∈ pairs2, ∀ n : ℕ,
    5 * ((range (n+1)).filter fun a => ¬ ∃ w x y : ℕ,
      a = Nat.triangular w + 2*x^3 + p.1*y^3).card < n+1

def H2 : Prop :=
  ∀ p ∈ pairs2, ∀ n : ℕ,
    let E := (range (n+1)).filter fun a => ¬ ∃ w x y : ℕ,
      a = Nat.triangular w + 2*x^3 + p.1*y^3
    let S := (range (n+1)).filter fun z => p.2*z^3 ≤ n
    (S.filter fun z => n - p.2*z^3 ∈ E).card^6 * (n+1) ≤ 4 * E.card * S.card^6

theorem main : H1 → H2 → type_of% @OeisA262880.conjecture_2 := by
  intro mass inc p hp n
  let E := (range (n+1)).filter fun a => ¬ ∃ w x y : ℕ,
    a = Nat.triangular w + 2*x^3 + p.1*y^3
  let S := (range (n+1)).filter fun z => p.2*z^3 ≤ n
  have empty : 5 * E.card < n+1 := mass p hp n
  have hi : (S.filter fun z => n - p.2*z^3 ∈ E).card^6 * (n+1) ≤
      4 * E.card * S.card^6 := inc p hp n
  have pos : 0 < S.card := card_pos.mpr ⟨0, by simp [S]⟩
  by_contra bad
  have allBad : (S.filter fun z => n - p.2*z^3 ∈ E) = S := by
    apply filter_true_of_mem
    intro z hz
    have le : p.2*z^3 ≤ n := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rintro ⟨w,x,y,h⟩
    exact bad ⟨w,x,y,z,by omega⟩
  rw [allBad,mul_comm (S.card^6)] at hi
  exact (not_lt.mpr hi) (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos pos 6))


end OMA.R_OeisA262880_conjecture_2_R2
