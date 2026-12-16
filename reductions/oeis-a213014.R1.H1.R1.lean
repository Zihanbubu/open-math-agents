import OMAReductions.R_oeis_a213014_R1
import Mathlib

/-! Two independent tests for the leading entry of the Gilbreath triangle.
Only rows 2^k-1 are tested for amplitude. The other test uses only
prime gaps modulo four, evolving by addition, without absolute values
after initialization. Compare the deterministic obstruction perspective
of Chase, Hunter and Tao (arXiv:2607.08712). We use the evenness lemma
from @scootermi's parent reduction. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a213014_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a213014
open OMA.R_oeis_a213014_R1 (d_even d_succ)

private def mask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, i => Nat.dist (Nat.nth Nat.Prime (i+1)) (Nat.nth Nat.Prime i) % 4
  | k+2, i => (mask (k+1) (i+1) + mask (k+1) i) % 4

private def depth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i =>
    if mask k i = 0 ∧ mask k (i+1) = 0 then
      max (depth k i) (depth k (i+1)) + 1
    else 0

private theorem residue (n i : ℕ) (hn : 1 ≤ n) (hi : 1 ≤ i) :
    mask n i = d n i % 4 := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [mask,d_succ]; rfl
    | succ j =>
      rw [mask,ih (i+1) (by omega) (by omega),ih i (by omega) hi,d_succ (j+1) i]
      have a := d_even (j+1) (by omega) i hi
      have b := d_even (j+1) (by omega) (i+1) (by omega)
      unfold Nat.dist
      omega

private theorem propagate {h : ℕ} (_hh : 1 ≤ h)
    (cap : ∀ i : ℕ, 1 ≤ i → i ≤ 3*h+1 → d h i ≤ 4)
    (r i : ℕ) (hi : 1 ≤ i) (room : i+r ≤ 3*h+1) :
    d (h+r) i ≤ 4 ∧ (d (h+r) i = 4 → r ≤ depth (h+r) i) := by
  induction r generalizing i with
  | zero => exact ⟨cap i hi room,fun _ => Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := ih i hi (by omega)
    obtain ⟨b,hb⟩ := ih (i+1) (by omega) (by omega)
    rw [← Nat.add_assoc,d_succ]
    unfold Nat.dist
    refine ⟨by omega,fun e => ?_⟩
    have z : mask (h+r) i = 0 ∧ mask (h+r) (i+1) = 0 := by
      rw [residue _ _ (by omega) hi,residue _ _ (by omega) (by omega)]
      omega
    rw [depth,if_pos z]
    rcases (show d (h+r) i = 4 ∨ d (h+r) (i+1) = 4 by omega) with l|u
    · exact Nat.succ_le_succ ((ha l).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((hb u).trans (le_max_right _ _))

private theorem checkpoint {n : ℕ} (hn : 2 ≤ n) :
    ∃ k h : ℕ, 1 ≤ h ∧ h+1=2^k ∧ 2*h ≤ n+1 ∧ n ≤ 4*h := by
  let a := (n+3)/2
  let k := Nat.log 2 a
  have l : 2^k ≤ a := Nat.pow_log_le_self _ (by unfold a; omega)
  have u : a < 2^k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) a
  unfold a at l u
  exact ⟨k,2^k-1,by omega,by omega,by omega,by omega⟩

/-- A sparse amplitude test on expanding initial segments away from column zero. -/
def H1 : Prop := ∀ k h : ℕ, 1 ≤ h → h+1 = 2^k →
  ∀ i : ℕ, 1 ≤ i → i ≤ 3*h+1 → d h i ≤ 4

/-- No backward path of paired zero residues reaches halfway back. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → depth n 1 < n/2

theorem main : H1 → H2 → OMA.R_oeis_a213014_R1.H1 := by
  intro sparse paths
  have edge (n : ℕ) (hn : 1 ≤ n) : d n 1 ≤ 2 := by
    by_cases one : n = 1
    · subst n
      change Nat.dist (Nat.nth Nat.Prime 2) (Nat.nth Nat.Prime 1) ≤ 2
      rw [Nat.nth_prime_two_eq_five,Nat.nth_prime_one_eq_three]
      decide
    obtain ⟨k,h,hh,eq,lo,hi⟩ := checkpoint (show 2 ≤ n by omega)
    have a := propagate hh (sparse k h hh eq) (n-h) 1 (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : h ≤ n)] at a
    have b := paths n (by omega)
    have c := d_even n hn 1 (by omega)
    omega
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      change Nat.dist (Nat.nth Nat.Prime 1) (Nat.nth Nat.Prime 0) = 1
      rw [Nat.nth_prime_one_eq_three,Nat.nth_prime_zero_eq_two]
      decide
    have h := edge n (by omega)
    have e := d_even n (by omega) 1 (by omega)
    rw [d_succ n 0,ih (by omega)]
    change Nat.dist (d n 1) 1 = 1
    rcases (show d n 1 = 0 ∨ d n 1 = 2 by omega) with z|z <;> rw [z] <;> decide

end
end OMA.R_oeis_a213014_R1_H1_R1

