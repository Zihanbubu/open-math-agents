import OMAReductions.R_oeis_a240823_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a240823_R1_H2_R1
open Finset OMA.S_oeis_a240823
open scoped Classical
noncomputable section

open MetaFibonacciLift

private theorem seeds (f : ℕ → ℕ)
    (ini : ∀ j : ℕ, j ≤ 4 → f j = if j=0 then 2 else j)
    (recF : ∀ j : ℕ, 4 < j → f j = f (j-f (j-2)) + f (j-f (j-4)))
    (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 11) : f (2*m-1) ≤ 2*m := by
  have z0 : f 0 = 2 := by simpa using ini 0 (by decide)
  have z1 : f 1 = 1 := by simpa using ini 1 (by decide)
  have z2 : f 2 = 2 := by simpa using ini 2 (by decide)
  have z3 : f 3 = 3 := by simpa using ini 3 (by decide)
  have z4 : f 4 = 4 := by simpa using ini 4 (by decide)
  have z5 : f 5 = 6 := by rw [recF 5 (by decide)]; norm_num [z0, z1, z2, z3, z4]
  have z6 : f 6 = 6 := by rw [recF 6 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5]
  have z7 : f 7 = 5 := by rw [recF 7 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6]
  have z8 : f 8 = 6 := by rw [recF 8 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7]
  have z9 : f 9 = 7 := by rw [recF 9 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8]
  have z10 : f 10 = 8 := by rw [recF 10 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9]
  have z11 : f 11 = 10 := by rw [recF 11 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10]
  have z12 : f 12 = 10 := by rw [recF 12 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11]
  have z13 : f 13 = 9 := by rw [recF 13 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12]
  have z14 : f 14 = 10 := by rw [recF 14 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13]
  have z15 : f 15 = 12 := by rw [recF 15 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14]
  have z16 : f 16 = 12 := by rw [recF 16 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]
  have z17 : f 17 = 12 := by rw [recF 17 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]
  have z18 : f 18 = 12 := by rw [recF 18 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]
  have z19 : f 19 = 10 := by rw [recF 19 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]
  have z20 : f 20 = 12 := by rw [recF 20 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]
  have z21 : f 21 = 17 := by rw [recF 21 (by decide)]; norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]
  interval_cases m <;> norm_num [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21]

/-- Envelope for the half-scale Q sequence with sentinel one. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 0 = 1 → q 1 = 1 → q 2 = 2 →
    (∀ m, 2 < m → q m = q (m-q (m-1)) + q (m-q (m-2))) →
    ∀ m, 3 * q m ≤ 2*m+3

/-- Control each parent contribution separately across an even-odd pair. -/
def H2 : Prop := ∀ f : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 4 → f j = if j=0 then 2 else j) → (∀ j : ℕ, 0 < f j) →
    (∀ j : ℕ, 4 < j → f j = f (j-f (j-2)) + f (j-f (j-4))) →
    ∀ n ≥ 23, Odd n → ∀ d : ℕ, d = 2 ∨ d = 4 →
      6 * f (n - f (n-d)) ≤ 6 * f (n-1 - f (n-1-d)) + (n-1)

theorem main : H1 → H2 → OMA.R_oeis_a240823_R1.H2 := by
  intro env osc f ini pos recF m hm
  by_cases h : m ≤ 11
  · exact seeds f ini recF m hm h
  let q := fun j => f (2*j) / 2
  have Q := env q (by norm_num [q,ini 0 (by decide)])
    (by norm_num [q,ini 2 (by decide)]) (by norm_num [q,ini 4 (by decide)])
    (halfQ_rec f ini pos recF) (m-1)
  obtain ⟨v,hv⟩ := four_even f ini pos recF (m-1)
  let n := 2*m-1
  have he : 2*(m-1) = n-1 := by unfold n; omega
  unfold q at Q
  rw [he] at hv Q
  have ho : Odd n := ⟨m-1, by unfold n; omega⟩
  have hn : 23 ≤ n := by unfold n; omega
  have lo := osc f ini pos recF n hn ho 2 (.inl rfl)
  have hi := osc f ini pos recF n hn ho 4 (.inr rfl)
  have a := recF n (by omega)
  have b := recF (n-1) (by omega)
  change f n ≤ 2*m
  have : n+1 = 2*m := by unfold n; omega
  omega

end
end OMA.R_oeis_a240823_R1_H2_R1
