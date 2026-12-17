import OMAReductions.R_oeis_a352542_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a352542_R1_H1_R1
open Finset OMA.S_oeis_a352542
open scoped Classical
noncomputable section

/-- A uniform endpoint test, independent of the decimal orbit. -/
private theorem cap :
  let M := fun s : List ℕ =>
    (s.map fun x : ℕ => (x:ℚ)^21).sum / (1 + (s.map fun x : ℕ => (x:ℚ)^20).sum)
  ∀ s : List ℕ, (∀ x ∈ s, x ≤ 8) → M s ≤ 8 := by
  intro M s h
  unfold M
  have core : (s.map fun x : ℕ => (x:ℚ)^21).sum ≤ 8 * (s.map fun x : ℕ => (x:ℚ)^20).sum ∧
      0 ≤ (s.map fun x : ℕ => (x:ℚ)^20).sum := by
    induction s with
    | nil => simp
    | cons x s ih =>
      obtain ⟨u,v⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have bx : (x:ℚ) ≤ 8 := by exact_mod_cast h x (by simp)
      have pos : 0 ≤ (x:ℚ)^20 := by positivity
      simp only [List.map_cons,List.sum_cons]
      refine ⟨?_,add_nonneg pos v⟩
      rw [pow_succ,mul_add]
      exact add_le_add (by rw [mul_comm];exact mul_le_mul_of_nonneg_right bx pos) u
  apply (div_le_iff₀ (show 0 < 1 + (s.map fun x : ℕ => (x:ℚ)^20).sum by linarith [core.2])).mpr
  linarith [core.1]

/-- A lower bound on the reflection-symmetric statistic. -/
def H1 : Prop :=
  let M := fun s : List ℕ =>
    (s.map fun x : ℕ => (x:ℚ)^21).sum / (1 + (s.map fun x : ℕ => (x:ℚ)^20).sum)
  ∀ n : ℕ, 52 ≤ n →
    let s := Nat.digits 10 (a n)
    let r := s.map fun x => 9-x
    33/2 < M s + M r

/-- A bound on the antisymmetric statistic. -/
def H2 : Prop :=
  let M := fun s : List ℕ =>
    (s.map fun x : ℕ => (x:ℚ)^21).sum / (1 + (s.map fun x : ℕ => (x:ℚ)^20).sum)
  ∀ n : ℕ, 52 ≤ n →
    let s := Nat.digits 10 (a n)
    let r := s.map fun x => 9-x
    |M s - M r| ≤ 1/2

theorem main : H1 → H2 → OMA.R_oeis_a352542_R1.H1 := by
  intro total bias n hn
  let M := fun s : List ℕ =>
    (s.map fun x : ℕ => (x:ℚ)^21).sum / (1 + (s.map fun x : ℕ => (x:ℚ)^20).sum)
  let s := Nat.digits 10 (a n)
  let r := s.map fun x => 9-x
  have big : 33/2 < M s + M r := total n hn
  have small : |M s - M r| ≤ 1/2 := bias n hn
  obtain ⟨lo,hi⟩ := abs_le.mp small
  constructor
  · by_contra missing
    have bd : M r ≤ 8 := by
      apply cap
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hy0 : y ≠ 0 := fun eq => missing (eq ▸ hy)
      omega
    linarith
  · by_contra missing
    have bd : M s ≤ 8 := by
      apply cap
      intro x hx
      have hx9 : x ≠ 9 := fun eq => missing (eq ▸ hx)
      have := Nat.digits_lt_base (by decide : 1 < 10) hx
      omega
    linarith

end
end OMA.R_oeis_a352542_R1_H1_R1
