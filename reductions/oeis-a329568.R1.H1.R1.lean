import OMAReductions.R_oeis_a329568_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a329568_R1_H1_R1
open Finset OMA.S_oeis_a329568
open scoped Classical
noncomputable section

/-- Finite prime-sum configurations under a single coordinatewise envelope.
Only the first N entries are constrained. Different lengths need not agree. -/
def H1 : Prop :=
  ∃ B : ℕ → ℕ, ∀ N : ℕ, ∃ f : ℕ → ℕ,
    (∀ i ≤ N, f i ≤ B i) ∧ (∀ i ∈ Set.Icc 1 N, 0 < f i) ∧
    Set.InjOn f (Set.Icc 1 N) ∧
    ∀ n : ℕ, 1 ≤ n → n + 5 ≤ N → primeSums f n = 9

/-- Diagonal compactness for a triangular array with finite columns.
This has no arithmetic or greedy-sequence content. -/
def H2 : Prop :=
  ∀ (B : ℕ → ℕ) (u : ℕ → ℕ → ℕ), (∀ N, ∀ i ≤ N, u N i ≤ B i) →
    ∃ f : ℕ → ℕ, ∀ k, ∃ N ≥ k, ∀ i ≤ k, u N i = f i

-- The envelope condition is necessary too: a single valid sequence bounds itself.
lemma finite_of_valid {f : ℕ → ℕ} (hf : Valid f) : H1 := by
  refine ⟨f, fun N => ⟨f, fun _ _ => le_rfl, fun i hi => hf.1 i hi.1, ?_,
    fun n hn _ => hf.2.2 n hn⟩⟩
  intro i hi j hj
  exact hf.2.1 hi.1 hj.1

private lemma realize (h : H1) (d : H2) : ∃ f, Valid f := by
  obtain ⟨B, hb⟩ := h
  choose u hu using hb
  obtain ⟨f, hf⟩ := d B u (fun n => (hu n).1)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨N, hN, e⟩ := hf i
    rw [← e i le_rfl]
    exact (hu N).2.1 i ⟨hi, hN⟩
  · intro i hi j hj eq
    obtain ⟨N, hN, e⟩ := hf (max i j)
    have h₁ := le_max_left i j
    have h₂ := le_max_right i j
    apply (hu N).2.2.1 (show i ∈ Set.Icc 1 N from ⟨hi, h₁.trans hN⟩)
      (show j ∈ Set.Icc 1 N from ⟨hj, h₂.trans hN⟩)
    rw [e i h₁, e j h₂, eq]
  · intro n hn
    obtain ⟨N, hN, e⟩ := hf (n + 5)
    refine Eq.trans ?_ ((hu N).2.2.2 n hn hN)
    unfold primeSums
    apply congrArg Finset.card
    apply Finset.filter_congr
    rintro ⟨i, j⟩ hij
    simp only [mem_product, mem_range] at hij
    change i < 6 ∧ j < 6 at hij
    simp only [e (n + i) (by omega), e (n + j) (by omega)]

-- A valid continuation supplies a candidate at exactly the old prefix length.
private lemma extend_one {L : List ℕ} (h : Extendable L) :
    Extendable (L ++ [sInf {m : ℕ | Extendable (L ++ [m])}]) := by
  obtain ⟨f, hf, he⟩ := h
  apply Nat.sInf_mem (s := {m : ℕ | Extendable (L ++ [m])})
  refine ⟨f (L.length + 1), f, hf, ?_⟩
  intro i hi
  by_cases hi' : i < L.length
  · rw [List.getD_append _ _ _ _ hi']
    exact he i hi'
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have : i = L.length := by omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl

theorem main : H1 → H2 → OMA.R_oeis_a329568_R1.H1 := by
  intro h d
  obtain ⟨f, hf⟩ := realize h d
  have pref (n : ℕ) : Extendable (terms n) ∧ (terms n).length = n := by
    induction n with
    | zero => exact ⟨⟨f, hf, by simp [terms]⟩, rfl⟩
    | succ n ih =>
      rw [terms]
      exact ⟨extend_one ih.1, by simp [ih.2]⟩
  intro n hn
  change 1 ≤ n at hn
  obtain ⟨⟨g, hg, he⟩, len⟩ := pref n
  change 1 ≤ (terms n).getD (n - 1) 0
  rw [← he (n - 1) (by omega)]
  exact hg.1 _ (by omega)

end
end OMA.R_oeis_a329568_R1_H1_R1
