import OMAReductions.R_oeis_a274318_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a274318_R1_H1_R1
open Finset OMA.S_oeis_a274318
open scoped Classical
noncomputable section

/-- On arbitrarily long prefixes, at most seven tenths of diagonal
indices see v strictly earlier in their row or column. -/
def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, Odd v →
    ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
      10 * ((Icc 1 N).filter fun n =>
        ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (T n j = v ∨ T j n = v)).card ≤ 7 * N

/-- The projection onto half the coordinate sum, restricted to even
sums and the earlier half of each antidiagonal, eventually has density
at most one quarter in every prefix. -/
def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T → ∀ v : ℕ, Odd v →
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      4 * ((Icc 1 N).filter fun n =>
        ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v).card ≤ N

lemma blocked (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (v n : ℕ)
    (hv : 1 ≤ v) (hn : 1 ≤ n) (miss : ∀ i, 1 ≤ i → T i i ≠ v)
    (large : v ≤ T n n) :
    (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (T n j = v ∨ T j n = v)) ∨
    (∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v) := by
  by_contra bad
  have h : T n n ≤ v := by
    rw [hT n n hn hn]
    apply Nat.sInf_le
    refine ⟨hv, ?_⟩
    intro i j hi hj pre line eq
    apply bad
    unfold Precedes at pre
    rcases line with e | e | e | e
    · subst i; exact Or.inl ⟨j, hj, by omega, Or.inl eq⟩
    · subst j; exact Or.inl ⟨i, hi, by omega, Or.inr eq⟩
    · exact Or.inr ⟨i, j, by omega, hj, e, eq⟩
    · have hij : i = j := by omega
      subst j
      exact (miss i hi eq).elim
  exact miss n hn (le_antisymm h large)

theorem main : H1 → H2 → OMA.R_oeis_a274318_R1.H1 := by
  intro rows anti T hT v odd
  have hv : 1 ≤ v := by obtain ⟨k, e⟩ := odd; omega
  by_contra! miss
  obtain ⟨B, hB⟩ := anti T hT v odd
  obtain ⟨N, hn, hR⟩ := rows T hT v odd (max B (20 * v + 1))
  have hA := hB N (by omega)
  let R := (Icc 1 N).filter fun n =>
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (T n j = v ∨ T j n = v)
  let A := (Icc 1 N).filter fun n =>
    ∃ i j : ℕ, n < i ∧ 1 ≤ j ∧ i + j = n + n ∧ T i j = v
  let S := (Icc 1 N).filter fun n => T n n < v
  have small : S.card ≤ v := by
    have hi : Set.InjOn (fun n => T n n) (↑S : Set ℕ) := by
      intro i hi j hj eq
      have pi := (mem_Icc.mp (mem_filter.mp hi).1).1
      have pj := (mem_Icc.mp (mem_filter.mp hj).1).1
      rcases lt_trichotomy i j with lt|e|gt
      · exact (OMA.R_oeis_a274318_R1.diag_ne T hT i j pi lt eq).elim
      · exact e
      · exact (OMA.R_oeis_a274318_R1.diag_ne T hT j i pj gt eq.symm).elim
    have sub : S.image (fun n => T n n) ⊆ range v := by
      intro x hx
      obtain ⟨n, h, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp h).2
    simpa only [card_image_of_injOn hi, card_range] using card_le_card sub
  have cover : Icc 1 N ⊆ S ∪ (R ∪ A) := by
    intro n h
    rcases lt_or_ge (T n n) v with lo|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨h, lo⟩)
    apply mem_union_right
    rcases blocked T hT v n hv (mem_Icc.mp h).1 miss hi with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨h, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h, e⟩)
  have h := (card_le_card cover).trans (card_union_le S (R ∪ A))
  rw [Nat.card_Icc] at h
  have h' := card_union_le R A
  change 10 * R.card ≤ 7 * N at hR
  change 4 * A.card ≤ N at hA
  omega

end
end OMA.R_oeis_a274318_R1_H1_R1
