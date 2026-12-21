import OMAStatements.S_oeis_a083754
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a083754_R1
open Finset OMA.S_oeis_a083754
open scoped Classical
noncomputable section

def H1 : Prop :=
  ∀ m : ℕ, Odd m → m % 10 ≠ 5 → ∀ B : ℝ, ∃ N : ℕ,
    B < (∑ i ∈ range N,
      if (concatList (terms (i+1) ++ [m])).Coprime 231
      then (1 : ℝ) / ((Nat.digits 10 (concatList (terms (i+1) ++ [m]))).length + 1)
      else 0)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → m % 10 ≠ 5 → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (∑ i ∈ range N,
      if (concatList (terms (i+1) ++ [m])).Coprime 231
      then (1 : ℝ) / ((Nat.digits 10 (concatList (terms (i+1) ++ [m]))).length + 1)
      else 0) ≤
       C * (((range N).filter fun i => (concatList (terms (i+1) ++ [m])).Prime).card + (1 : ℝ))

lemma extend (i : ℕ) : terms (i+2) = terms (i+1) ++ [a (i+2)] := by
  simp only [a, terms, List.getLastD_concat]

lemma occurs (i m : ℕ) (h : m ∈ terms (i+1)) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  induction i with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    simp [terms] at h
    rw [h]
    rfl
  | succ i ih =>
    rw [extend] at h
    rcases List.mem_append.mp h with hl | hr
    · exact ih hl
    · exact ⟨i+2, by omega, (List.mem_singleton.mp hr).symm⟩

lemma before (i j : ℕ) (h : i < j) : a (i+2) ∈ terms (j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [extend]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj|rfl
    · exact List.mem_append_left _ (ih hj)
    · simp

lemma pigeon (S : Finset ℕ) (m : ℕ) (g : ℕ → ℕ) (U : ℕ → List ℕ)
    (prev : ∀ i j, i < j → g i ∈ U j)
    (h : ∀ i ∈ S, g i < m ∧ g i ∉ U i) : S.card ≤ m := by
  rw [← card_range m]
  refine card_le_card_of_injOn g (fun i hi => mem_range.mpr (h _ hi).1) ?_
  intro i hi j hj e
  rcases lt_trichotomy i j with hij|hij|hij
  · exact ((h _ hj).2 (e ▸ prev i j hij)).elim
  · exact hij
  · exact ((h _ hi).2 (e.symm ▸ prev j i hij)).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083754.main := by
  intro h₁ h₂ m hm he
  by_contra h
  obtain ⟨C,hC,hbound⟩ := h₂ m hm he
  obtain ⟨N,hN⟩ := h₁ m hm he (C * (m + 1 : ℝ))
  have hc : ((range N).filter fun i => (concatList (terms (i+1) ++ [m])).Prime).card ≤ m := by
    refine pigeon _ m (fun i => a (i+2)) (fun i => terms (i+1)) before ?_
    intro i hi
    let S := {x : ℕ | Odd x ∧ x ∉ terms (i+1) ∧ (concatList (terms (i+1) ++ [x])).Prime}
    have hx : m ∈ S := ⟨hm, fun hi' => h (occurs i m hi'), (mem_filter.mp hi).2⟩
    have ha : a (i+2) = sInf S := by simp only [a, terms, List.getLastD_concat]; rfl
    have ht : a (i+2) ∈ S := ha.symm ▸ Nat.sInf_mem ⟨m,hx⟩
    have hle : a (i+2) ≤ m := ha.le.trans (Nat.sInf_le hx)
    exact ⟨lt_of_le_of_ne hle (fun heq => h ⟨i+2,by omega,heq⟩), ht.2.1⟩
  exact (not_lt_of_ge ((hbound N).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr hc) _) hC))) hN

end
end OMA.R_oeis_a083754_R1
