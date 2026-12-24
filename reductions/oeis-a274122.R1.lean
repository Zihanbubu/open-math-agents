import OMAStatements.S_oeis_a274122
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a274122_R1
open Finset OMA.S_oeis_a274122
open scoped Classical
noncomputable section

def H1 : Prop := ∀ B : ℤ, ∃ N : ℕ,
  B < ∑ n ∈ range N, ((gapCount 2 n : ℤ) - gapCount 4 n)

def H2 : Prop := ∀ B : ℤ, ∃ N : ℕ,
  B < ∑ n ∈ range N, ((gapCount 4 n : ℤ) - gapCount 2 n)

theorem peak (f g : ℕ → ℕ)
    (h : ∀ B : ℤ, ∃ N : ℕ, B < ∑ n ∈ range N, ((f n : ℤ) - g n))
    (K : ℕ) : ∃ n ≥ K, g n < f n := by
  let s (n : ℕ) := (f n : ℤ) - g n
  let A (r : ℕ) := ∑ n ∈ range r, s n
  by_contra! none
  obtain ⟨N,hN⟩ := h (∑ i ∈ range (K+1), |A i|)
  have pre (r : ℕ) (hr : r ≤ K) : A r ≤ ∑ i ∈ range (K+1), |A i| :=
    (le_abs_self _).trans (single_le_sum (f:=fun i => |A i|) (fun i _ => abs_nonneg _)
      (mem_range.mpr (by omega : r < K+1)))
  apply hN.not_ge
  by_cases u : N ≤ K
  · exact pre N u
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : K ≤ N)
  change A (K+m) ≤ _
  apply le_trans _ (pre K le_rfl)
  unfold A
  rw [sum_range_add]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro i _
  unfold s
  have := none (K+i) (by omega)
  omega

theorem step (g n : ℕ) (hn : 3 ≤ n+1) :
    gapCount g (n+1) = gapCount g n +
      (if (n+1).Prime ∧ nextPrimeGap (n+1)=g then 1 else 0) := by
  have h : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
    ext t
    simp only [mem_Icc,mem_insert]
    omega
  unfold gapCount
  rw [h,filter_insert]
  split <;> simp_all

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274122.main := by
  intro up down
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨m,hm,pos⟩ := peak _ _ up (K+3)
  obtain ⟨n,hn,neg⟩ := peak _ _ down m
  by_contra! none
  have persist (j : ℕ) (hj : m ≤ j) : gapCount 4 j < gapCount 2 j := by
    induction j, hj using Nat.le_induction with
    | base => exact pos
    | succ j h ih =>
      have a := step 2 j (by omega)
      have b := step 4 j (by omega)
      by_cases p : (j+1).Prime ∧ nextPrimeGap (j+1) = 4
      · rw [if_pos p] at b
        have q : gapCount 2 (j+1) ≠ gapCount 4 (j+1) := fun e =>
          (by omega : K < j+1).not_ge (none _ ⟨by omega,p.1,Or.inr p.2,e⟩)
        omega
      · rw [if_neg p] at b
        omega
  exact neg.not_ge (persist n hn).le

end
end OMA.R_oeis_a274122_R1
