import OMAReductions.R_oeis_a234569_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a234569_R1_H2_R1
open Finset OMA.S_oeis_a234569
open scoped Classical
noncomputable section

-- Seed values from https://oeis.org/A234569/b234569.txt (some omitted).
-- The primality of their partition counts is NOT used without hypothesis.
/-- A finite set of partition-number tests. -/
def H1 : Prop :=
  ∀ p ∈ ({367,499,659,1087,1579,2503,3343,5003,7459,9293,16249,23203} : Finset ℕ),
    (P (p-1)).Prime

/-- Each individual band has a witness. No constraints between witnesses. -/
def H2 : Prop :=
  let b := Nat.rec (motive := fun _ => ℕ) 29800 (fun _ x => 33*x/25)
  ∀ i : ℕ, ∃ p ∈ S, b i ≤ p ∧ p < b (i+1)

theorem main : H1 → H2 → OMA.R_oeis_a234569_R1.H2 := by
  intro seed hits
  let b := Nat.rec (motive := fun _ => ℕ) 29800 (fun _ x => 33*x/25)
  have step (i : ℕ) : b (i+1) = 33*b i/25 := rfl
  have base (i : ℕ) : 29800 ≤ b i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [step]; omega
  change ∀ i : ℕ, ∃ p ∈ S, b i ≤ p ∧ p < b (i+1) at hits
  choose t mem ht using hits
  have rise (i : ℕ) : t i < t (i+1) := (ht i).2.trans_le (ht (i+1)).1
  have gap (i : ℕ) : t (i+2) < t (i+1) + t i := by
    have x := (ht i).1
    have y := (ht (i+1)).1
    have z := (ht (i+2)).2
    rw [step (i+2),step (i+1),step i] at z
    rw [step i] at y
    have := base i
    omega
  let a₀ := fun i : ℕ =>
    [367,499,659,1087,1579,2503,3343,5003,7459,9293,16249,23203].getD i (0 : ℕ)
  let w := fun j : ℕ => if j < 12 then a₀ j else t (j-12)
  have pre (i : ℕ) (h : i < 12) : w i = a₀ i := if_pos h
  have post (i : ℕ) : w (12+i) = t i := by simp [w]
  have t0 : 29800 ≤ t 0 ∧ t 0 < 39336 := ht 0
  have t1 : t 1 < 51923 := (ht 1).2
  refine ⟨w, strictMono_nat_of_lt_succ ?_,?_,rfl,rfl,?_⟩
  · intro i
    by_cases h : i < 11
    · rw [pre _ (by omega), pre _ (by omega)]
      have aux : ∀ j : Fin 11, a₀ j.val < a₀ (j.val+1) := by unfold a₀; decide
      exact aux ⟨i,h⟩
    by_cases he : i = 11
    · subst i
      change 23203 < t 0
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [post, Nat.add_assoc,post]
    exact rise k
  · intro i
    by_cases h : i < 12
    · rw [pre _ h]
      have cert : ∀ j : Fin 12, (a₀ j.val).Prime ∧
          a₀ j.val ∈ ({367,499,659,1087,1579,2503,3343,5003,7459,9293,16249,23203} : Finset ℕ) := by
        intro j
        fin_cases j <;> norm_num [a₀, List.getD]
      have e := cert ⟨i,h⟩
      exact ⟨e.1,seed _ e.2⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [post]
    exact mem _
  · intro i
    by_cases h : i < 10
    · rw [pre _ (by omega),pre _ (by omega),pre _ (by omega)]
      have aux : ∀ j : Fin 10, a₀ (j.val+2) < a₀ (j.val+1) + a₀ j.val := by
        unfold a₀
        decide
      exact aux ⟨i,h⟩
    by_cases h' : i < 12
    · interval_cases i
      · change t 0 < 23203 + 16249
        omega
      · change t 1 < t 0 + 23203
        omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [Nat.add_assoc, Nat.add_assoc,post,post,post]
    exact gap k

end
end OMA.R_oeis_a234569_R1_H2_R1
