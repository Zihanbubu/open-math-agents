import OMAReductions.R_OeisA238568_conjecture_1_R2
import Mathlib

/-! Transfer a lower bound on the full integer interval [n,n²)
to the multiples of n. The entire sampling discrepancy is a signed
sum over prime locations with a sawtooth weight. The sieve condition
is the one from @perturbedmuffin's parent reduction. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA238568_conjecture_1_R2_H2_R1
open Finset
open scoped Classical
noncomputable section

private def mark (n r : ℕ) : ℤ :=
  let x := n^2-r
  if 1 < x ∧ x < x.minFac^3 then 1 else 0

private def full (n : ℕ) : ℤ :=
  ∑ k ∈ Ico 1 n, ∑ j ∈ range n, mark n (Nat.primeCounting (k*n+j))

private def jump (n k j : ℕ) : ℤ :=
  let t := k*n+j
  if (t+1).Prime then
    ((n : ℤ)-j-1) * (mark n (Nat.primeCounting t+1) - mark n (Nat.primeCounting t))
  else 0

private def errorSum (n : ℕ) : ℤ :=
  ∑ k ∈ Ico 1 n, ∑ j ∈ range n, jump n k j

private def scale (n : ℕ) : ℤ := (Nat.log 2 n : ℤ)+1

private theorem count_step (t : ℕ) :
    Nat.primeCounting (t+1) = Nat.primeCounting t + if (t+1).Prime then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  exact Nat.count_succ Nat.Prime (t+1)

private theorem block (n k : ℕ) :
    (∑ j ∈ range n, mark n (Nat.primeCounting (k*n+j))) -
    (∑ j ∈ range n, jump n k j) =
      (n : ℤ) * mark n (Nat.primeCounting (k*n)) := by
  let f := fun j : ℕ => mark n (Nat.primeCounting (k*n+j))
  let g := fun j : ℕ => ((n : ℤ)-j) * f j
  have step (j : ℕ) : jump n k j = ((n : ℤ)-j-1) * (f (j+1) - f j) := by
    dsimp only [f,jump]
    rw [← Nat.add_assoc,count_step (k*n+j)]
    split <;> simp
  have tel : (∑ j ∈ range n, (jump n k j - f j)) = g n - g 0 := by
    rw [← sum_range_sub g]
    apply sum_congr rfl
    intro j _
    rw [step]
    dsimp only [g]
    push_cast
    ring
  rw [sum_sub_distrib] at tel
  have gn : g n = 0 := by simp [g]
  have g0 : g 0 = (n : ℤ) * mark n (Nat.primeCounting (k*n)) := by simp [g,f]
  rw [gn,g0] at tel
  dsimp only [f] at tel
  omega

private theorem transfer (n : ℕ) :
    full n - errorSum n =
      (n : ℤ) * ∑ k ∈ Ico 1 n, mark n (Nat.primeCounting (k*n)) := by
  unfold full errorSum
  rw [← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun k _ => block n k

/-- A density bound with no restriction to a grid. -/
def H1 : Prop := ∀ n : ℕ, 60 < n →
  4 * (n : ℤ)^2 ≤ 5 * scale n * full n

/-- Cancellation of the signed jumps at primes in the blocks.
Only the upper tail matters. -/
def H2 : Prop := ∀ n : ℕ, 60 < n →
  4 * scale n * errorSum n ≤ 3 * (n : ℤ)^2

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R2.H2 := by
  intro density bound n hn
  by_contra none
  have zero : ∑ k ∈ Ico 1 n, mark n (Nat.primeCounting (k*n)) = 0 := by
    apply sum_eq_zero
    intro k hk
    dsimp only [mark]
    split
    · next h => exact False.elim (none ⟨k,mem_filter.mpr ⟨hk,h⟩⟩)
    · rfl
  have e := transfer n
  rw [zero,mul_zero] at e
  have a := density n hn
  have b := bound n hn
  rw [sub_eq_zero.mp e] at a
  have p : 0 < (n : ℤ)^2 := by
    have : 0 < n := by omega
    positivity
  linarith

end
end OMA.R_OeisA238568_conjecture_1_R2_H2_R1

