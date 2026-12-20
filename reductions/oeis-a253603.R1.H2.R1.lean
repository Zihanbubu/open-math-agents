import OMAReductions.R_oeis_a253603_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a253603_R1_H2_R1
open OMA.S_oeis_a253603

-- Based on the upward transition observation of @mariebks (note #2649972).
-- This need not be the first hit of a given mask.
def H1 : Prop := ∀ n : ℕ, 100 < n → ∃ m k : ℕ,
    n < 2^k ∧ E (m+1) < 2^k ∧ E (m+3) = 2^k + n

-- A two-term covering property at layer crossings. Ignore small layers.
def H2 : Prop := ∀ m k : ℕ, 100 < 2^k → E (m+1) < 2^k →
    2^k ≤ E (m+3) → E (m+3) < 2^(k+1) →
    ∀ j : ℕ, j < k → (E (m+1) ||| E (m+2)).testBit j = true

lemma len (m : ℕ) : (tab m).length = m+3 := by
  induction m with
  | zero => rfl
  | succ n ih => simp [tab, ih, Nat.add_assoc]

lemma extend (j : ℕ) : tab (j+1) = tab j ++ [OMA.S_oeis_a253603.next (tab j)] := by rw [tab]

lemma at_end (m : ℕ) : E (m+3) = OMA.S_oeis_a253603.next (tab m) := by
  unfold E
  rw [extend (m+2), List.getD_append _ _ _ _ (by rw [len]; omega),
      extend (m+1), List.getD_append _ _ _ _ (by rw [len]; omega),
      extend m, List.getD_append_right _ _ _ _ (by rw [len]), len, Nat.sub_self]
  rfl

lemma disjoint (m : ℕ) : E (m+3) &&& E (m+2) = 0 := by
  have last : E (m+2) = (tab m).getLastD 0 := by
    cases m with
    | zero => rfl
    | succ n =>
      change E (n+3) = _
      rw [at_end, extend n]
      rw [List.getLastD_eq_getLast?]; simp
  rw [at_end, last]
  let S := {z : ℕ | z ∉ tab m ∧ z &&& (tab m).dropLast.getLastD 0 ≠ 0 ∧
      z &&& (tab m).getLastD 0 = 0}
  change sInf S &&& (tab m).getLastD 0 = 0
  by_cases h : S.Nonempty
  · exact (Nat.sInf_mem h).2.2
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

theorem main : H1 → H2 → OMA.R_oeis_a253603_R1.H2 := by
  intro hit cover n hn
  obtain ⟨m,k,hnk,hp,hz⟩ := hit n hn
  have low := cover m k (by omega) hp (by omega) (by rw [pow_succ]; omega)
  refine ⟨m+1, Nat.eq_of_testBit_eq fun j => ?_⟩
  change (E (m+1) &&& E (m+3)).testBit j = _
  rw [Nat.testBit_and, hz]
  by_cases lt : j < k
  · have c := low j lt
    have d := congrArg (fun x : ℕ => x.testBit j) (disjoint m)
    simp only [Nat.testBit_or] at c
    simp only [Nat.testBit_and, hz, Nat.testBit_two_pow_add_gt lt, Nat.zero_testBit] at d
    rw [Nat.testBit_two_pow_add_gt lt]
    cases a : (E (m+1)).testBit j <;> cases b : (E (m+2)).testBit j <;>
      cases e : n.testBit j <;> simp_all
  · have h : 2^k ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hp.trans_le h), Nat.testBit_lt_two_pow (hnk.trans_le h)]
    rfl

end OMA.R_oeis_a253603_R1_H2_R1

