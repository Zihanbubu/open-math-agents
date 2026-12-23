import OMAReductions.R_oeis_a238277_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a238277_R1_H2_R1
open Finset OMA.S_oeis_a238277
open scoped Classical
noncomputable section

open Complex

def H1 : Prop := ∀ n : ℕ, 500 < n →
  let w := Complex.exp (2 * Real.pi * Complex.I / ((n+1 : ℕ) : ℂ))
  let F := fun t : ℕ => ∑ k ∈ range n, ∑ j ∈ range (Nat.sqrt n + 1),
    (w ^ (n + 1 + primesIn n k - j^2)) ^ t
  5 * (n : ℝ) * ((Nat.sqrt n : ℝ)+1) ≤
    4 * (∑ t ∈ (range (n+1)).filter (fun r => r ≤ 1 ∨ r = n), F t).re

def H2 : Prop := ∀ n : ℕ, 500 < n →
  let w := Complex.exp (2 * Real.pi * Complex.I / ((n+1 : ℕ) : ℂ))
  let F := fun t : ℕ => ∑ k ∈ range n, ∑ j ∈ range (Nat.sqrt n + 1),
    (w ^ (n + 1 + primesIn n k - j^2)) ^ t;
  -(5 * (n : ℝ) * ((Nat.sqrt n : ℝ)+1)) <
    4 * (∑ t ∈ (range (n+1)).filter (fun r => ¬ (r ≤ 1 ∨ r = n)), F t).re

private theorem orth {n c j : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w (n+1))
    (hc : c ≤ n) (hj : j^2 ≤ n) (hne : c ≠ j^2) :
    ∑ t ∈ range (n+1), (w ^ (n+1+c-j^2)) ^ t = 0 := by
  have hn : w ^ (n+1+c-j^2) ≠ 1 := by
    intro e
    obtain ⟨r,hr⟩ := (hw.pow_eq_one_iff_dvd _).mp e
    have : r < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left (n+1) h
      omega
    interval_cases r <;> simp at hr <;> omega
  apply (mul_eq_zero.mp (show (∑ t ∈ range (n+1), (w ^ (n+1+c-j^2)) ^ t) *
      (w ^ (n+1+c-j^2) - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hn)
  rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow, sub_self]

theorem main : H1 → H2 → OMA.R_oeis_a238277_R1.H2 := by
  intro h₁ h₂ n hn
  let w := Complex.exp (2 * Real.pi * Complex.I / ((n+1 : ℕ) : ℂ))
  let F := fun t : ℕ => ∑ k ∈ range n, ∑ j ∈ range (Nat.sqrt n + 1),
    (w ^ (n + 1 + primesIn n k - j^2)) ^ t
  have hw : IsPrimitiveRoot w (n+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  by_contra bad
  have z : ∑ t ∈ range (n+1), F t = 0 := by
    unfold F
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    apply orth hw
    · unfold primesIn
      refine le_trans (card_filter_le _ _) ?_
      rw [Nat.card_Ioc, add_mul, one_mul]
      omega
    · have hjs : j ≤ Nat.sqrt n := Nat.le_of_lt_succ (mem_range.mp hj)
      exact (Nat.pow_le_pow_left hjs 2).trans (Nat.sqrt_le' n)
    · intro eq
      apply bad
      unfold a
      exact card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,⟨j,by simpa [pow_two] using eq⟩⟩⟩
  have l := h₁ n hn
  have r := h₂ n hn
  let p := fun t : ℕ => t ≤ 1 ∨ t = n
  have parts := sum_filter_add_sum_filter_not (range (n+1)) p F
  rw [z] at parts
  have e := congrArg Complex.re parts
  rw [Complex.add_re,Complex.zero_re] at e
  change 5 * (n : ℝ) * ((Nat.sqrt n : ℝ)+1) ≤ 4 * (∑ t ∈ (range (n+1)).filter p, F t).re at l
  change -(5 * (n : ℝ) * ((Nat.sqrt n : ℝ)+1)) <
    4 * (∑ t ∈ (range (n+1)).filter (fun t => ¬p t), F t).re at r
  linarith only [e,l,r]

end
end OMA.R_oeis_a238277_R1_H2_R1
