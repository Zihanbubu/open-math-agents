import OMAReductions.R_oeis_a073117_R3
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a073117_R3_H1_R1
open OMA.S_oeis_a073117

open OMA.R_oeis_a073117_R3

-- Only inspect the trajectory at powers of two.
def H1 : Prop := ∀ a u : ℤ, 0 ≤ a → ∃ B : ℕ, ∀ k : ℕ, B ≤ 2^k →
    10 * b a u (2^k) ≤ ((2:ℤ)^k + a)^2

-- One-sided local curvature bound, with no assumption on the height.
def H2 : Prop := ∀ a u : ℤ, 0 ≤ a → ∃ N : ℕ, ∀ n ≥ N,
    5 * (b a u (n+2) - 2*b a u (n+1) + b a u n) ≤ 3*((n:ℤ)+a)

theorem main : H1 → H2 → OMA.R_oeis_a073117_R3.H1 := by
  intro h g a u ha
  obtain ⟨B,hB⟩ := h a u ha
  obtain ⟨N,hN⟩ := g a u ha
  refine ⟨B+N+1, ?_⟩
  intro n hn
  have pos : 0 < n := by omega
  let k := Nat.log 2 n
  have lo : 2^k ≤ n := Nat.pow_log_le_self 2 pos.ne'
  have hi : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
  have mono : b a u n ≤ b a u (2^(k+1)) := by
    have step : ∀ i ≥ n, b a u i ≤ b a u (i+1) := by
      intro i hi
      rw [next_b a u (by omega : 0 < i)]
      exact le_add_of_nonneg_right (Int.emod_nonneg _ (by omega))
    have aux : ∀ j : ℕ, n ≤ j → b a u n ≤ b a u j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j h ij => exact ij.trans (step j h)
    exact aux _ hi.le
  have top := hB (k+1) (by omega)
  have bd : (2:ℤ)^(k+1)+a ≤ 2*((n:ℤ)+a) := by
    have l : (2:ℤ)^k ≤ n := by exact_mod_cast lo
    rw [pow_succ]; omega
  have sq := pow_le_pow_left₀ (by positivity) bd 2
  let m := (n:ℤ)+a
  have mp : 0 < m := by unfold m; omega
  have small : 5*b a u n ≤ 2*m^2 := by unfold m; nlinarith
  let q := b a u n / m
  have qbd : 5*q ≤ 2*m := by
    apply le_of_mul_le_mul_right _ mp
    have hq : q*m ≤ b a u n := Int.ediv_mul_le _ mp.ne'
    nlinarith
  let r := b a u n % m
  have rp : 0 ≤ r := Int.emod_nonneg _ mp.ne'
  have eq : r + q*m = b a u n := Int.emod_add_ediv_mul _ _
  have e : b a u (n+1) = b a u n + r := next_b a u pos
  have e' : b a u (n+2) = b a u (n+1) + b a u (n+1) % (m+1) := by
    rw [next_b a u (show 0 < n+1 by omega), show (↑(n+1:ℕ):ℤ)+a = m+1 by unfold m; push_cast; ring]
  change q ≤ b a u (n+1) / ((↑(n+1:ℕ):ℤ)+a)
  rw [show (↑(n+1:ℕ):ℤ)+a = m+1 by unfold m; push_cast; ring]
  by_contra! drop
  have d := Int.emod_add_ediv_mul (b a u (n+1)) (m+1)
  have s := mul_le_mul_of_nonneg_right (show b a u (n+1) / (m+1) ≤ q-1 by omega) (by omega : 0 ≤ m+1)
  have curv := hN n (by omega)
  change 5 * _ ≤ 3*m at curv
  nlinarith

end OMA.R_oeis_a073117_R3_H1_R1

