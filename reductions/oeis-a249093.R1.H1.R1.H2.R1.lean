import OMAReductions.R_oeis_a249093_R1_H1_R1

-- Reduction oeis-a249093.R1.H1.R1.H2.R1 of step oeis-a249093.R1.H1.R1.H2
-- Credit: @Zihanbubu
-- Source: A. Della Corte, Kolakoski sequence: links between recurrence,
-- symmetry and limit density (2021), Lemma 12, sufficient direction.
-- See also https://oeis.org/A249093 and the run comparison in R1.

namespace OMA.R_oeis_a249093_R1_H1_R1_H2_R1

open OMA.S_oeis_a249093

/-- An even cut with l matching letters transports to the end of its
decoded prefix and gains at least one letter. -/
def H1 : Prop := ∀ m l : ℕ, 2 ≤ m → m % 2 = 0 →
    (∀ i < l, kol (m+i+1) = kol (i+1)) →
    2 ≤ kSum m ∧ ∀ i < l+1, kol (kSum m+i+1) = kol (i+1)

/-- Open parity problem for the prefix sums. No comparison of blocks. -/
def H2 : Prop := ∀ r : ℕ, 300 < r → ∃ m : ℕ, 2 ≤ m ∧
    ∀ j < r, (kSum^[j] m) % 2 = 0

theorem sums (m : ℕ) : kSum (m+1) = kSum m + kol (m+1) := by
  simp only [kSum, Finset.sum_range_succ]

/-- Relate the actual finite-list generator to the abstract run boundaries. -/
theorem read_runs :
    (∀ n, 0 < kol (n+1)) ∧
    ∀ n i : ℕ, i < kol (n+1) →
      kol (kSum n+i+1) = (if n % 2 = 0 then 1 else 2) := by
  let s := fun j : ℕ => kStep^[j] ([1,2,2], 2)
  have step (j : ℕ) : s (j+1) = kStep (s j) :=
    Function.iterate_succ_apply' kStep j _
  have index (j : ℕ) : (s j).2 = j+2 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [step]; simp [kStep, ih]
  have append (j : ℕ) : (s (j+1)).1 =
      (s j).1 ++ List.replicate ((s j).1.getD (j+2) 0)
        (if (j+2)%2 = 0 then 1 else 2) := by
    rw [step]; simp only [kStep, index]
  have inv (j : ℕ) : j+2 < (s j).1.length ∧ ∀ x ∈ (s j).1, 0 < x := by
    induction j with
    | zero =>
      change 2 < [1,2,2].length ∧ ∀ x ∈ [1,2,2], 0 < x
      simp
    | succ j ih =>
      have positive : 0 < (s j).1.getD (j+2) 0 := by
        rw [List.getD_eq_getElem _ _ ih.1]
        exact ih.2 _ (List.getElem_mem ih.1)
      rw [append]
      constructor
      · rw [List.length_append, List.length_replicate]
        omega
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact ih.2 x h
        · have e := (List.mem_replicate.mp h).2
          rw [e]; split <;> decide
  have fixed (i j t : ℕ) (h : i < (s j).1.length) (le : j ≤ t) :
      i < (s t).1.length ∧ (s t).1.getD i 0 = (s j).1.getD i 0 := by
    induction t, le using Nat.le_induction with
    | base => exact ⟨h,rfl⟩
    | succ t _ ih =>
      rw [append, List.length_append, List.getD_append _ _ _ _ ih.1]
      exact ⟨by omega,ih.2⟩
  have read (i j : ℕ) (h : i < (s j).1.length) (le : j ≤ i+1) :
      kol (i+1) = (s j).1.getD i 0 := by
    change (s (i+1)).1.getD (i+1-1) 0 = _
    rw [Nat.add_sub_cancel]
    exact (fixed i j (i+1) h le).2
  have positive (n : ℕ) : 0 < kol (n+1) := by
    have hn : n < (s n).1.length := by have := (inv n).1; omega
    rw [read n n hn (by omega), List.getD_eq_getElem _ _ hn]
    exact (inv n).2 _ (List.getElem_mem hn)
  have len (j : ℕ) : (s j).1.length = kSum (j+2) := by
    induction j with
    | zero =>
      change 3 = kSum 2
      rw [sums 1, sums 0]
      simp only [show kSum 0 = 0 by simp [kSum]]
      decide +kernel
    | succ j ih =>
      rw [append, List.length_append, List.length_replicate, ih,
        show j+1+2 = (j+2)+1 by omega, sums (j+2), read (j+2) j (inv j).1 (by omega)]
  refine ⟨positive, ?_⟩
  intro n i hi
  match n with
  | 0 =>
    rw [show kol (0+1) = 1 by decide +kernel] at hi
    rw [show kSum 0 = 0 by simp [kSum]]
    interval_cases i; decide +kernel
  | 1 =>
    rw [show kol (1+1) = 2 by decide +kernel] at hi
    rw [show kSum 1 = 1 by rw [sums 0]; simp [kSum, show kol 1 = 1 by decide +kernel]]
    interval_cases i <;> decide +kernel
  | j+2 =>
    have lo := (inv j).1
    rw [len] at lo
    have h : kSum (j+2)+i < (s (j+1)).1.length := by
      rw [append, List.length_append, List.length_replicate, len,
        ← read (j+2) j (inv j).1 (by omega)]
      omega
    rw [read _ (j+1) h (by omega), append,
      List.getD_append_right _ _ _ _ (by rw [len]; omega), len, Nat.add_sub_cancel_left]
    exact List.getD_replicate _ (by rwa [← read (j+2) j (inv j).1 (by omega)])

theorem transports (m l : ℕ) (hm : m%2 = 0)
    (p : ∀ i < l, kol (m+i+1) = kol (i+1)) :
    kSum (m+l) = kSum m + kSum l ∧
    ∀ i ≤ kSum l, kol (kSum m+i+1) = kol (i+1) := by
  obtain ⟨pos,run⟩ := read_runs
  have phase (j : ℕ) : (m+j)%2 = j%2 := by omega
  induction l with
  | zero =>
    rw [show kSum 0 = 0 by simp [kSum]]
    refine ⟨by simp, ?_⟩
    intro i hi
    have := run m 0 (pos m)
    rw [hm] at this
    rw [show i = 0 by omega, this]
    decide +kernel
  | succ l ih =>
    obtain ⟨ends,old⟩ := ih (fun i hi => p i (by omega))
    have h := p l (by omega)
    rw [← Nat.add_assoc m l 1, sums (m+l), ends, h, sums l]
    refine ⟨by omega, ?_⟩
    intro i hi
    by_cases lt : i < kSum l + kol (l+1)
    · by_cases before : i < kSum l
      · exact old i before.le
      have e : i - kSum l < kol (l+1) := by omega
      have a := run (m+l) (i-kSum l) (by rw [h]; exact e)
      have b := run l (i-kSum l) e
      rw [ends, phase, show kSum m + kSum l + (i-kSum l) = kSum m + i by omega] at a
      rw [show kSum l + (i-kSum l) = i by omega] at b
      exact a.trans b.symm
    · have a := run (m+(l+1)) 0 (pos _)
      have b := run (l+1) 0 (pos _)
      rw [phase, ← Nat.add_assoc m l 1, sums (m+l), ends, h, Nat.add_zero,
        show kSum m + kSum l + kol (l+1) = kSum m + i by omega] at a
      rw [Nat.add_zero, sums l, show kSum l + kol (l+1) = i by omega] at b
      exact a.trans b.symm

theorem growth : H1 := by
  have le (n : ℕ) : n ≤ kSum n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [sums]
      have := read_runs.1 n
      omega
  intro m l hm he p
  exact ⟨hm.trans (le m),fun i hi => (transports m l he p).2 i
    ((Nat.le_of_lt_succ hi).trans (le l))⟩

/-- Quantitative form. Only j+1 even cuts suffice for b j letters. -/
theorem finite_chain (m j : ℕ) (par : ∀ t ≤ j, (kSum^[t] m)%2 = 0) :
    ∀ i < b j, kol (kSum^[j+1] m+i+1) = kol (i+1) := by
  induction j with
  | zero =>
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply, b]
    intro i hi
    have t := read_runs.2 m 0 (read_runs.1 _)
    have em : m%2 = 0 := par 0 le_rfl
    rw [em] at t
    rw [show i = 0 by omega, t]
    decide +kernel
  | succ j ih =>
    have h := ih (fun t ht => par t (by omega))
    have t := (transports _ _ (par (j+1) le_rfl) h).2
    rw [Function.iterate_succ_apply' kSum (j+1), b]
    exact fun i hi => t i (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a249093_R1_H1_R1.H2 := by
  intro grow chain r hr
  obtain ⟨m,hm,par⟩ := chain r hr
  have walk (j : ℕ) (hj : j ≤ r) :
      2 ≤ kSum^[j] m ∧ ∀ i < j, kol (kSum^[j] m+i+1) = kol (i+1) := by
    induction j with
    | zero => exact ⟨hm,fun i hi => by omega⟩
    | succ j ih =>
      obtain ⟨lower,p⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      exact grow _ _ lower (par j hj) p
  obtain ⟨lower,p⟩ := walk r le_rfl
  refine ⟨kSum^[r] m+1, by omega, ?_⟩
  intro i hi hir
  have e := p (i-1) (by omega)
  rwa [show kSum^[r] m + (i-1) + 1 = kSum^[r] m + 1 + i - 1 by omega,
    show i-1+1 = i by omega] at e

end OMA.R_oeis_a249093_R1_H1_R1_H2_R1
