import OMAReductions.R_oeis_a332803_R1

-- Credit: @Zihanbubu
-- A332803 (Angelini and Falcoz). Compare the distinct seed for H1 by @huurou
-- in PR #326554. No result from H1 is assumed here.
open OMA.S_oeis_a332803

-- Extend the first four terms of the table, without insisting on minimality.
private def witness : ℕ → ℕ
  | 0 => 10
  | 1 => 1
  | 2 => 12
  | 3 => 3
  | k + 4 => 26 * 2 ^ k

private lemma tail_sum (k : ℕ) :
    ∑ j ∈ Finset.range (k+4), witness j = witness (k+4) := by
  induction k with
  | zero => decide
  | succ k h =>
    rw [show k.succ + 4 = (k+4)+1 by omega, Finset.sum_range_succ, h]
    change 26 * 2 ^ k + 26 * 2 ^ k = 26 * 2 ^ (k + 1)
    rw [pow_succ]
    ring

private lemma digit_lag (k : ℕ) :
    sumDigits witness (k+4) = termDigits witness (k+4) ++ dstr (witness (k+4)) := by
  induction k with
  | zero => decide
  | succ k h =>
    have t (n : ℕ) : termDigits witness (n+1) =
        termDigits witness n ++ dstr (witness n) := by
      simp [termDigits, List.range_succ]
    have s (n : ℕ) : sumDigits witness (n+1) =
        sumDigits witness n ++ dstr (∑ j ∈ Finset.range (n+1), witness j) := by
      simp [sumDigits, List.range_succ]
    rw [show k.succ + 4 = (k+4)+1 by omega, s, h, t (k+4), tail_sum (k+1)]

private lemma admissible : Good witness := by
  have hb (k : ℕ) : 26 ≤ witness (k+4) := by
    have ht : 0 < (2 : ℕ) ^ k := by positivity
    rw [witness]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rcases n with _|_|_|_|k
    all_goals first | decide | exact lt_of_lt_of_le (by decide : 0 < 26) (hb _)
  · have sep (i j : ℕ) (h : i < j) : witness i ≠ witness j := by
      by_cases hi : i < 4
      · by_cases hj : j < 4
        · interval_cases i <;> interval_cases j <;> first | omega | decide
        · have small : witness i < 26 := by interval_cases i <;> decide
          obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ j by omega)
          exact ne_of_lt (small.trans_le (hb k))
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
        obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ j by omega)
        exact ne_of_lt (Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (show k < l by omega)) (by decide : 0 < 26))
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j h he).elim
    · exact h
    · exact (sep j i h he.symm).elim
  · intro n
    left
    rcases n with _|_|_|_|k
    · exact ⟨[], by decide⟩
    · exact ⟨[], by decide⟩
    · exact ⟨[1], by decide⟩
    · exact ⟨[3], by decide⟩
    · exact ⟨_, (digit_lag k).symm⟩

private lemma length_terms (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n h => simp [terms,h]

-- The same continuation witnesses both the current list and all earlier choices.
private lemma common (n : ℕ) : ∃ f, Good f ∧
    ∀ i < n, f i = (terms n).getD i 0 ∧ f i = a (i+1) := by
  induction n with
  | zero => exact ⟨witness,admissible,by simp⟩
  | succ n h =>
    obtain ⟨f,hf,h⟩ := h
    let S := {v | ∃ g, Good g ∧ (∀ i < n, g i = (terms n).getD i 0) ∧ g n = v}
    have hs : S.Nonempty := ⟨f n, f, hf, fun i hi => (h i hi).1, rfl⟩
    obtain ⟨g,hg,old,last⟩ := Nat.sInf_mem hs
    refine ⟨g,hg,?_⟩
    intro i hi
    change g i = (terms n ++ [sInf S]).getD i 0 ∧ g i = a (i+1)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|eq
    · rw [List.getD_append _ _ _ _ (by rw [length_terms]; exact l)]
      exact ⟨old i l, (old i l).trans ((h i l).1.symm.trans (h i l).2)⟩
    · subst i
      have e : g n = (terms n ++ [sInf S]).getD n 0 := by
        rw [List.getD_append_right _ _ _ _ (le_of_eq (length_terms n)), length_terms, Nat.sub_self]
        exact last
      exact ⟨e, e⟩

theorem OMA.solution : OMA.R_oeis_a332803_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  obtain ⟨f,hf,h⟩ := common (i+j)
  have eq : f (i-1) = f (j-1) := by
    rw [(h (i-1) (by omega)).2, (h (j-1) (by omega)).2,
      Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
    exact he
  have := hf.2.1 eq
  omega
