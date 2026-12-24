import OMAReductions.R_oeis_a119498_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a119498_R1_H2_R1
open Finset OMA.S_oeis_a119498
open scoped Classical
noncomputable section

def H1 : Prop :=
  let s := fun i : ℕ => (2 : ℤ) * (a (i+1) : ℤ) - 1
  ∀ K : ℤ, ∃ T : ℕ, ∀ N ≥ T, K*N <
    ∑ n ∈ range N, ∑ i ∈ range n, ∑ j ∈ range n, s i * s j

def H2 : Prop :=
  let s := fun i : ℕ => (2 : ℤ) * (a (i+1) : ℤ) - 1
  ∃ C : ℤ, ∀ T : ℕ, ∃ N ≥ T,
    (∑ n ∈ range N, ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, s i * s j * s k) ≤ C*N

theorem oneSided (B x : ℤ) (hx : B ≤ x) :
    x^2 ≤ x^3 + (|B|^2 + |B|^3) := by
  by_cases h : x < 0
  · have low : -x ≤ |B| := by have := neg_le_abs B; omega
    have a := pow_le_pow_left₀ (by omega : 0 ≤ -x) low 2
    have b := pow_le_pow_left₀ (by omega : 0 ≤ -x) low 3
    linarith
  · have c : 0 ≤ |B|^2 + |B|^3 := by positivity
    by_cases hz : x = 0
    · simpa [hz] using c
    · nlinarith [mul_nonneg (sq_nonneg x) (by omega : 0 ≤ x-1)]

theorem compare (B : ℤ) (s : ℕ → ℤ) (hb : ∀ n, B ≤ ∑ i ∈ range n, s i) (N : ℕ) :
    (∑ n ∈ range N, ∑ i ∈ range n, ∑ j ∈ range n, s i * s j) ≤
    (∑ n ∈ range N, ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, s i * s j * s k) +
      (|B|^2 + |B|^3)*N := by
  have eq : (|B|^2 + |B|^3)*N = ∑ _i ∈ range N, (|B|^2 + |B|^3) := by
    simp [mul_comm]
  rw [eq,← sum_add_distrib]
  refine sum_le_sum ?_
  intro n _
  have h := oneSided B _ (hb n)
  simpa only [pow_succ,pow_zero,one_mul,← sum_mul, ← mul_sum] using h

theorem main : H1 → H2 → OMA.R_oeis_a119498_R1.H2 := by
  intro h1 h2 B
  let s := fun i : ℕ => (2 : ℤ) * (a (i+1) : ℤ) - 1
  obtain ⟨C,hC⟩ := h2
  obtain ⟨T,hT⟩ := h1 (C + (|B|^2 + |B|^3))
  obtain ⟨N,hN,hu⟩ := hC T
  have lo := hT N hN
  rw [add_mul] at lo
  by_contra! h
  exact lo.not_ge ((compare B s h N).trans (add_le_add_left hu _))

end
end OMA.R_oeis_a119498_R1_H2_R1
