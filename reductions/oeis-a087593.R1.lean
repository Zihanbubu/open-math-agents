import OMAStatements.S_oeis_a087593
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a087593_R1
open Finset OMA.S_oeis_a087593
open scoped Classical
noncomputable section

-- All lists below are in units-first order. A pair d,d admits a choice
-- of the intermediate digit 4+d or 4-d, returning to 4 in either case.
def H1 : Prop :=
  ∀ B : ℕ, ∃ w : List ℕ, B < w.length ∧ (∀ d ∈ w, d = 1 ∨ d = 2) ∧
    (Nat.ofDigits 10 (3 :: w.flatMap (fun d => [d,d]))).Prime

def H2 : Prop :=
  ∃ K : ℕ, ∀ w : List ℕ, K < w.length → (∀ d ∈ w, d = 1 ∨ d = 2) →
    ∃ l : List ℕ, (∀ u ∈ l, 0 < u ∧ u < 10) ∧
      l.map (fun u => max u 4 - min u 4) = w ∧
      (Nat.ofDigits 10 (1 :: 4 :: l.flatMap (fun u => [u,4]))).Prime

lemma pairs (l : List ℕ) :
    List.zipWith (fun a b : ℕ => max a b - min a b)
        (4 :: l.flatMap (fun u => [u,4])) (l.flatMap (fun u => [u,4])) =
      (l.map (fun u => max u 4 - min u 4)).flatMap (fun d => [d,d]) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
      List.zipWith_cons_cons, max_comm 4 u, min_comm 4 u, ih]

lemma readback (l : List ℕ) (h : ∀ u ∈ l, 0 < u ∧ u < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (1 :: 4 :: l.flatMap (fun u => [u,4]))) =
      1 :: 4 :: l.flatMap (fun u => [u,4]) := by
  have bound : ∀ x ∈ 1 :: 4 :: l.flatMap (fun u => [u,4]), 0 < x ∧ x < 10 := by
    intro x hx
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨u,hu,rfl | rfl⟩
    · decide
    · decide
    · exact h _ hu
    · decide
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx; exact (bound x hx).2
  · intro hn; exact (bound _ (List.getLast_mem hn)).1.ne'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087593.main := by
  intro h₁ h₂ hf
  obtain ⟨B,hB⟩ := (hf.image (fun p => (Nat.digits 10 p).length)).bddAbove
  obtain ⟨K,hK⟩ := h₂
  obtain ⟨w,hw,alphabet,prime⟩ := h₁ (B+K)
  obtain ⟨l,hl,dec,pp⟩ := hK w (by omega) alphabet
  let p := Nat.ofDigits 10 (1 :: 4 :: l.flatMap (fun u => [u,4]))
  have digits := readback l hl
  have hit : T p := by
    refine ⟨pp,?_⟩
    rw [dd,show Nat.digits 10 p = _ from digits]
    simp only [List.tail_cons, List.zipWith_cons_cons, pairs, dec]
    exact prime
  have size : (Nat.digits 10 p).length ≤ B := hB ⟨p,hit,rfl⟩
  have len : ∀ z : List ℕ, (z.flatMap (fun u => [u,4])).length = 2*z.length := by
    intro z
    induction z with
    | nil => rfl
    | cons u z ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp; omega
  rw [show Nat.digits 10 p = _ from digits, List.length_cons, List.length_cons, len] at size
  rw [← dec,List.length_map] at hw
  omega

end
end OMA.R_oeis_a087593_R1
