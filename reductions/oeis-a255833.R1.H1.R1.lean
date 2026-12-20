import OMAReductions.R_oeis_a255833_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a255833_R1_H1_R1
open Finset OMA.S_oeis_a255833
open scoped Classical
noncomputable section

/- A full jump u -> u²-1 can be huge, but already accounts for u.
   Only exceptional square landings by other jumps need upper bounds.
   The lower envelope in H1 explicitly allows zero. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < (terms n).headD 0 →
    (n+3)^3 ≤ ((terms n).headD 0)^4

def H2 : Prop :=
  ∀ n r : ℕ, next (terms n) + 1 = r^2 →
    next (terms n) ≠ ((terms n).headD 0)^2 - 1 →
    r^4 ≤ (n+4)^3

lemma head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by
  cases n <;> simp [terms]

lemma one_mem (n : ℕ) : 1 ∈ terms n := by
  induction n with
  | zero => simp [terms]
  | succ n ih => exact List.mem_cons_of_mem _ ih

-- Compare an occurrence of r²-1 with the first occurrence of r.
lemma roots_in_prefix (h2 : H2) (n r : ℕ) (hr : 2 ≤ r)
    (h : r^2-1 ∈ terms n) : r ∈ terms n ∨ r^4 ≤ (n+3)^3 := by
  induction n with
  | zero =>
    simp [terms] at h
    by_cases e : r = 2
    · subst r; norm_num at h
    · have : 3^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) _
      omega
  | succ n ih =>
    rcases List.mem_cons.mp h with he | old
    · by_cases full : next (terms n) = ((terms n).headD 0)^2 - 1
      · have hsq : r^2 = ((terms n).headD 0)^2 := by
          have : 4 ≤ r^2 := by nlinarith
          omega
        have eq : r = (terms n).headD 0 := by nlinarith
        left
        rw [eq]
        exact List.mem_cons_of_mem _ (head_mem n)
      · right
        have : 4 ≤ r^2 := by nlinarith
        exact h2 n r (by omega) full
    · rcases ih old with hmem | bound
      · exact Or.inl (List.mem_cons_of_mem _ hmem)
      · exact Or.inr (bound.trans (Nat.pow_le_pow_left (by omega) _))

lemma continuation (h1 : H1) (h2 : H2) (n : ℕ) :
    2 ≤ (terms n).headD 0 ∧ ((terms n).headD 0)^2-1 ∉ terms n := by
  induction n with
  | zero => norm_num [terms]
  | succ n ih =>
    let x := (terms n).headD 0
    let S := {k : ℕ | 0 < k ∧ k ∉ terms n ∧ k ∣ x^2-1}
    have hx : 2 ≤ x := ih.1
    have h4 : 2^2 ≤ x^2 := Nat.pow_le_pow_left hx 2
    have witness : x^2-1 ∈ S := ⟨by omega,ih.2,dvd_refl _⟩
    let y := next (terms n)
    have choice : y ∈ S := Nat.sInf_mem ⟨_,witness⟩
    have hy : 2 ≤ y := by
      have hn : y ≠ 1 := fun e => choice.2.1 (e.symm ▸ one_mem n)
      have := choice.1
      omega
    refine ⟨hy,?_⟩
    intro bad
    change y^2-1 ∈ y :: terms n at bad
    rcases List.mem_cons.mp bad with h | old
    · have : y+1 < y^2 := by nlinarith
      omega
    · rcases roots_in_prefix h2 n y hy old with hmem | bound
      · exact choice.2.1 hmem
      have lo : (n+1+3)^3 ≤ y^4 := h1 (n+1) choice.1
      exact (not_lt_of_ge (lo.trans bound)) (Nat.pow_lt_pow_left (by omega) (by decide))

theorem main : H1 → H2 → OMA.R_oeis_a255833_R1.H1 := by
  intro h1 h2
  have allpos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
    induction k with
    | zero => simp [terms]
    | succ k ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact lt_of_lt_of_le (by decide : 0 < 2) (continuation h1 h2 (k+1)).1
      · exact ih _ hm
  have len (k : ℕ) : (terms k).length = k + 3 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [terms,ih,Nat.add_assoc]
  intro n hn
  change 1 ≤ A166133 n
  have hi : n-1 < (terms (n-1)).reverse.length := by rw [List.length_reverse,len]; omega
  rw [A166133,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact allpos _ _ (List.mem_reverse.mp (List.getElem_mem hi))

end
end OMA.R_oeis_a255833_R1_H1_R1
