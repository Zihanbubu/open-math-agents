import OMAReductions.R_oeis_a158787_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a158787_R1_H3_R1
open Finset OMA.S_oeis_a158787
open scoped Classical
noncomputable section

-- C(N,w) counts visits to the last w positions strictly below a square,
-- measured by the distance to the *next* square, even if the sum is square.
/-- A subsequential lower bound at each positive width. -/
def H1 : Prop :=
  let S := fun n : ℕ => (terms n).getD 1 0 + (terms n).getD 0 0
  let d := fun n => (Nat.sqrt (S n) + 1)^2 - S n
  ∀ w : ℕ, 0 < w → ∀ B : ℕ, ∃ N ≥ B,
    (2*w-1)^2 * N < 8 * ((range N).filter fun n => d n ≤ w).card^2

/-- An eventual upper bound, at each fixed width. -/
def H2 : Prop :=
  let S := fun n : ℕ => (terms n).getD 1 0 + (terms n).getD 0 0
  let d := fun n => (Nat.sqrt (S n) + 1)^2 - S n
  ∀ w : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    8 * ((range N).filter fun n => d n ≤ w).card^2 ≤ (2*w+1)^2 * N

lemma at_edge (lo : H1) (hi : H2) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, let s := (terms n).getD 1 0 + (terms n).getD 0 0; (Nat.sqrt s + 1)^2 - s = m := by
  let S := fun n : ℕ => (terms n).getD 1 0 + (terms n).getD 0 0
  let d := fun n => (Nat.sqrt (S n) + 1)^2 - S n
  obtain ⟨B,hB⟩ := hi (m-1)
  obtain ⟨N,hN,hlo⟩ := lo m hm B
  have hhi := hB N hN
  change 8 * ((range N).filter fun n => d n ≤ m-1).card^2 ≤ (2*(m-1)+1)^2 * N at hhi
  rw [show 2*(m-1)+1 = 2*m-1 by omega] at hhi
  change ∃ n, d n = m
  by_contra! h
  have eq : ((range N).filter fun n => d n ≤ m-1) =
      ((range N).filter fun n => d n ≤ m) := by
    ext n
    simp only [mem_filter]
    have hn : d n ≠ m := h n
    rw [show d n ≤ m - 1 ↔ d n ≤ m by omega]
  rw [eq] at hhi
  exact hlo.not_ge hhi
private lemma size_terms (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terms, List.length_cons, ih]

private lemma stable (r s t : ℕ) (hst : s ≤ t) (hr : r < s + 2) :
    (terms t).reverse.getD r 0 = (terms s).reverse.getD r 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, size_terms]
      omega)]
    exact ih

private lemma observed {m n : ℕ} (h : m ∈ terms n) :
    ∃ i ∈ {s : ℕ | 1 ≤ s}, c i = m := by
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem (List.mem_reverse.mpr h)
  refine ⟨r + 1, Nat.succ_pos r, ?_⟩
  rw [c, if_neg (by omega), Nat.add_sub_cancel]
  have h0 : r < n + 2 := by simpa [size_terms] using hr
  have e : (terms (r + 1)).reverse.getD r 0 = (terms n).reverse.getD r 0 := by
    rcases le_total n (r + 1) with ht | ht
    · exact stable r n (r + 1) ht h0
    · exact (stable r (r + 1) n ht (by omega)).symm
  rw [e, List.getD_eq_getElem _ _ hr, he]


lemma first_square (s m : ℕ) (h : (Nat.sqrt s + 1)^2 - s = m) :
    IsSquare (s + m) ∧ ∀ x : ℕ, 0 < x → IsSquare (s+x) → m ≤ x := by
  have ht : s < (Nat.sqrt s + 1)^2 := Nat.lt_succ_sqrt' s
  constructor
  · refine ⟨Nat.sqrt s + 1, ?_⟩
    rw [← pow_two]
    omega
  · rintro x hx ⟨t,ht'⟩
    have hlt : s < t^2 := by rw [pow_two, ← ht']; omega
    have he : (Nat.sqrt s + 1)^2 ≤ t^2 := Nat.pow_le_pow_left (Nat.sqrt_lt'.mpr hlt) 2
    rw [pow_two t, ← ht'] at he
    omega

theorem main : H1 → H2 → OMA.R_oeis_a158787_R1.H3 := by
  intro lo hi m hm
  change 0 < m at hm
  obtain ⟨n, hn⟩ := at_edge lo hi m hm
  by_cases used : m ∈ terms n
  · exact observed used
  let s := (terms n).getD 1 0 + (terms n).getD 0 0
  obtain ⟨ok, lower⟩ := first_square s m hn
  let T := {x : ℕ | 0 < x ∧ x ∉ terms n ∧ IsSquare (s + x)}
  have feasible : m ∈ T := ⟨hm,used,ok⟩
  have spec := Nat.sInf_mem (show T.Nonempty from ⟨m,feasible⟩)
  have chosen : OMA.S_oeis_a158787.next (terms n) = m :=
    le_antisymm (Nat.sInf_le feasible) (lower _ spec.1 spec.2.2)
  apply observed (n := n+1)
  rw [terms, chosen]
  exact List.mem_cons_self

end
end OMA.R_oeis_a158787_R1_H3_R1
