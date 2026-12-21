import OMAReductions.R_oeis_a357433_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a357433_R1_H2_R1
open Finset OMA.S_oeis_a357433
open scoped Classical
noncomputable section

-- Use the digit stream without any exclusion of already chosen values.
-- Opportunities still count after their offset has appeared.

/-- Unbounded cumulative count for the single offset 21. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B < ((range N).filter fun k =>
    (bin (21 + (terms k).sum)).IsInfix ((terms k).reverse.map bin).flatten).card

/-- Neighbor comparison of cumulative factor counts. The constant
may depend on the offset, but is uniform in the prefix length. -/
def H2 : Prop :=
  ∀ m : ℕ, 21 ≤ m → ∃ C : ℕ, ∀ N : ℕ,
    ((range N).filter fun k =>
      (bin (m + (terms k).sum)).IsInfix ((terms k).reverse.map bin).flatten).card ≤
    C * (((range N).filter fun k =>
      (bin (m + 1 + (terms k).sum)).IsInfix ((terms k).reverse.map bin).flatten).card + 1)

lemma many (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 21 ≤ m) :
    ∀ B : ℕ, ∃ N : ℕ, B < ((range N).filter fun k =>
      (bin (m + (terms k).sum)).IsInfix ((terms k).reverse.map bin).flatten).card := by
  induction m, hm using Nat.le_induction with
  | base => exact h₁
  | succ m hm ih =>
    intro B
    obtain ⟨C, hc⟩ := h₂ m hm
    obtain ⟨N, hn⟩ := ih (C * (B + 1))
    refine ⟨N, ?_⟩
    by_contra! le
    exact hn.not_ge ((hc N).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right le 1)))

-- The prefix and injectivity lemmas below are from the parent
-- reduction by @perturbedmuffin.
open OMA.R_oeis_a357433_R1

lemma at_step (k : ℕ) : a (k + 3) = OMA.S_oeis_a357433.next (terms k) := by
  change (terms ((k + 1) + 2)).reverse.getD (k + 2) 0 = _
  rw [prefix_getD (k+1) 2 (k+2) (by omega), terms, List.reverse_cons]
  rw [List.getD_eq_getElem _ _ (by simp [len])]
  rw [List.getElem_append_right (by simp [len])]
  simp [len]

lemma from_mem {k m : ℕ} (h : m ∈ terms k) : ∃ n, a n = m := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  have lt : i < k + 2 := by simpa [len] using hi
  refine ⟨i + 1, ?_⟩
  rw [a_eq (i + 1) (k + 2) (by omega) (by omega), Nat.add_sub_cancel,
    prefix_getD k 2 i lt, List.getD_eq_getElem _ _ hi]
  exact he

theorem main : H1 → H2 → OMA.R_oeis_a357433_R1.H2 := by
  intro h₁ h₂ m hm
  obtain ⟨N, hn⟩ := many h₁ h₂ m hm m
  let E := (range N).filter fun k =>
    (bin (m + (terms k).sum)).IsInfix ((terms k).reverse.map bin).flatten
  change m < E.card at hn
  by_contra miss
  have sub : E.image (fun k => a (k+3)) ⊆ Icc 1 m := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    refine mem_Icc.mpr ⟨a_pos (by omega), ?_⟩
    rw [at_step, OMA.S_oeis_a357433.next]
    exact Nat.sInf_le ⟨by omega, fun he => miss (from_mem he), (mem_filter.mp hk).2⟩
  have hi : Set.InjOn (fun k => a (k+3)) (↑E : Set ℕ) := by
    intro i _ j _ eq
    have := a_inj (n := i+3) (n' := j+3) (by omega) (by omega) eq
    omega
  have bound := card_le_card sub
  rw [card_image_of_injOn hi, Nat.card_Icc] at bound
  omega

end
end OMA.R_oeis_a357433_R1_H2_R1
