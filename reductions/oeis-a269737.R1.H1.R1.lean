import OMAReductions.R_oeis_a269737_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a269737_R1_H1_R1
open Finset OMA.S_oeis_a269737
open scoped Classical
noncomputable section

private theorem triangular (N : ℕ) :
    (∑ i ∈ range N, ((N:ℤ)-i) * gapStep i) =
      ∑ n ∈ range N, a092243 (n+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ,← ih]
    push_cast
    have term (i : ℕ) : ((N:ℤ)+1-i)*gapStep i =
        ((N:ℤ)-i)*gapStep i + gapStep i := by ring
    simp only [term,sum_add_distrib,a092243,sum_range_succ]
    ring

/-- Weighted excess of descents over ascents in consecutive prime
gaps has a bounded average along a subsequence. -/
def H1 : Prop := ∃ C : ℤ, ∀ B : ℕ, ∃ N : ℕ, B < N ∧
    -(C*N) ≤ ∑ i ∈ range N, ((N:ℤ)-i) * gapStep i

/-- Escape in Cesàro mean, insensitive to reversing every sign. -/
def H2 : Prop := ∀ K : ℤ, ∃ B : ℕ, ∀ N : ℕ, B < N →
    K*N < ∑ n ∈ range N, |a092243 (n+1)|

theorem main : H1 → H2 → OMA.R_oeis_a269737_R1.H1 := by
  rintro ⟨C,drift⟩ escape
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  let f := fun n : ℕ => |a092243 (n+1)| + a092243 (n+1)
  let D := ∑ n ∈ range B, f n
  obtain ⟨L,large⟩ := escape (C+1)
  obtain ⟨N,gt,one⟩ := drift (max B (max L D.toNat))
  rw [triangular] at one
  specialize large N (by omega)
  have eq : D = ∑ n ∈ range N, f n := by
    apply sum_subset (range_mono (by omega : B ≤ N))
    intro n _ hn
    have h : a092243 (n+1) ≤ 0 := by
      by_contra! pos
      have b : n+1 ≤ B := cap (show 1 ≤ n+1 ∧ 0 < a092243 (n+1) from ⟨by omega,pos⟩)
      exact hn (mem_range.mpr (by omega))
    simp [f,abs_of_nonpos h]
  change D = ∑ n ∈ range N, (|a092243 (n+1)| + a092243 (n+1)) at eq
  rw [sum_add_distrib] at eq
  have : D < (N:ℤ) := by omega
  linarith

end
end OMA.R_oeis_a269737_R1_H1_R1
