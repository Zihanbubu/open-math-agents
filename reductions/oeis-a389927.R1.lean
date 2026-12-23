import OMAStatements.S_oeis_a389927
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a389927_R1
open Finset OMA.S_oeis_a389927
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n m : ℕ, OneDigitEdit n m →
  (Nat.digits 10 m).length ≤ (Nat.digits 10 n).length + 1

theorem edit_length : H1 := by
  rintro n m ⟨u,v,d,hd,h⟩
  have b (x : ℕ) (hx : x ∈ Nat.digits 10 n) : x < 10 :=
    Nat.digits_lt_base (by decide) hx
  rw [Nat.digits_length_le_iff (by decide)]
  rcases h with ⟨e,rfl⟩|⟨e,rfl⟩
  · have digit : ∀ x ∈ u ++ (d :: v), x < 10 := by
      intro x hx
      simp only [List.mem_append,List.mem_cons] at hx
      rcases hx with h|rfl|h
      · exact b _ (by rw [e];simp [h])
      · exact hd
      · exact b _ (by rw [e];simp [h])
    apply (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) digit).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [e,List.length_append,List.length_cons]
    omega
  · have digit : ∀ x ∈ u ++ v, x < 10 := by
      intro x hx
      apply b
      rw [e]
      rcases List.mem_append.mp hx with h|h <;> simp [h]
    apply (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) digit).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [e,List.length_append,List.length_cons]
    omega

def H2 : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℕ, ∀ (a : ℕ → ℕ) (N : ℕ), a 0=n →
  (∀ i : ℕ, i < N → IsLeast {p : ℕ | p.Prime ∧ OneDigitEdit (a i) p ∧
      ∀ j ≤ i, a j ≠ p} (a (i+1))) →
  let P := fun u p : ℕ => p.Prime ∧ OneDigitEdit u p ∧
      (Nat.digits 10 p).length < (Nat.digits 10 u).length
  6*((range N).filter fun i => ¬∃ p, P (a i) p).card ≤ N+C

def H3 : Prop := ∀ n : ℕ, 0 < n → ∃ D : ℕ, ∀ (a : ℕ → ℕ) (N : ℕ), a 0=n →
  (∀ i : ℕ, i < N → IsLeast {p : ℕ | p.Prime ∧ OneDigitEdit (a i) p ∧
      ∀ j ≤ i, a j ≠ p} (a (i+1))) →
  let P := fun u p : ℕ => p.Prime ∧ OneDigitEdit u p ∧
      (Nat.digits 10 p).length < (Nat.digits 10 u).length
  3*((range N).filter fun i => (∃ p, P (a i) p) ∧
    ∀ p, P (a i) p → ∃ j ≤ i, a j=p).card ≤ N+D

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a389927.main := by
  rintro length sparse stale n hn ⟨a,ha,step⟩
  obtain ⟨C,c⟩ := sparse n hn
  obtain ⟨D,d⟩ := stale n hn
  let P := fun u p : ℕ => p.Prime ∧ OneDigitEdit u p ∧
      (Nat.digits 10 p).length < (Nat.digits 10 u).length
  let A := fun i => ¬∃ p, P (a i) p
  let B := fun i => (∃ p, P (a i) p) ∧ ∀ p, P (a i) p → ∃ j ≤ i, a j=p
  let L := fun i => (Nat.digits 10 (a i)).length
  have one (i : ℕ) : L (i+1) + 1 ≤ L i + (if A i then 2 else 0) +
      (if B i then 2 else 0) := by
    have h : L (i+1) ≤ L i+1 := length _ _ (step i).1.2.1
    by_cases x : A i
    · rw [if_pos x];omega
    by_cases y : B i
    · rw [if_pos y];omega
    have av : ∃ p, P (a i) p ∧ ∀ j ≤ i, a j ≠ p := by
      by_contra! bad
      exact y ⟨not_not.mp x,bad⟩
    obtain ⟨p,⟨pr,e,lt⟩,fresh⟩ := av
    have le : a (i+1) ≤ p := (step i).2 ⟨pr,e,fresh⟩
    have l : L (i+1) ≤ (Nat.digits 10 p).length :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
        (le.trans_lt (Nat.lt_base_pow_length_digits (by decide)))
    change (Nat.digits 10 p).length < L i at lt
    omega
  have bound (N : ℕ) : L N ≤ L 0+C+D := by
    have tel (k : ℕ) : L k + k ≤ L 0 + (∑ i ∈ range k, if A i then 2 else 0) +
        (∑ i ∈ range k, if B i then 2 else 0) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := one k
        rw [sum_range_succ,sum_range_succ]
        omega
    have u : 6*((range N).filter A).card ≤ N+C := c a N ha (fun i _ => step i)
    have v : 3*((range N).filter B).card ≤ N+D := d a N ha (fun i _ => step i)
    have t := tel N
    rw [← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at t
    change L N+N ≤ L 0 + ((range N).filter A).card*2 + ((range N).filter B).card*2 at t
    omega
  have inj : Function.Injective a := by
    have ne (i j : ℕ) (lt : i < j) : a i ≠ a j := by
      cases j with
      | zero => omega
      | succ j => exact (step j).1.2.2 i (by omega)
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => ne j i h e.symm)
      (le_of_not_gt fun h => ne i j h e)
  apply Set.infinite_range_of_injective inj
  apply (Set.finite_Iio (10^(L 0+C+D))).subset
  rintro _ ⟨i,rfl⟩
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp (bound i)

end
end OMA.R_oeis_a389927_R1
