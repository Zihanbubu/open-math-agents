import OMAReductions.R_oeis_a271623_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a271623_R1_H1_R1
open Finset OMA.S_oeis_a271623
open scoped Classical
noncomputable section

/- A truncated valuation charges at most two shallow divisions to each
odd input. The remaining cost is exactly occupancy of the zero class mod 8.
Compare the sliding-window approach in PR #268269. -/
private def pot (x : ℕ) := if x % 2 = 1 then 0 else if x % 4 = 0 then 2 else 1
private def hits (m r n : ℕ) := ∑ j ∈ range n, if term j % m = r then 1 else 0

private theorem budget (n : ℕ) :
    n + pot (term n) ≤ 2 * hits 2 1 n + hits 4 1 n + hits 8 0 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold hits at *
    rw [sum_range_succ, sum_range_succ, sum_range_succ, term]
    unfold pot at *
    split_ifs at * <;> omega

private theorem scale (n : ℕ) : 14 ^ hits 2 1 n ≤ 2 ^ n * term n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold hits at *
    rw [sum_range_succ, term]
    split_ifs with h
    · rw [pow_succ, pow_succ]
      refine le_trans (Nat.mul_le_mul_right 14 ih) ?_
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [add_zero, pow_succ]
      have he : 2 * (term n / 2) = term n := by omega
      rw [mul_assoc, he]
      exact ih

private theorem growth (n : ℕ) (h : 2 * n ≤ 7 * hits 2 1 n) :
    n + 2 ≤ 2 * term n ^ 7 := by
  have hl : 128 ^ n * (n + 2) ≤ 2 * 196 ^ n := by
    clear h
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        _ = 128^n * (128 * (n + 1 + 2)) := by ring
        _ ≤ 128^n * ((n + 2) * 196) := Nat.mul_le_mul_left _ (by omega)
        _ = 128^n * (n + 2) * 196 := by ring
        _ ≤ 2 * 196^n * 196 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  have hu : 196 ^ n ≤ 128 ^ n * term n ^ 7 := by
    calc
      _ = 14 ^ (2 * n) := by rw [pow_mul]; norm_num
      _ ≤ 14 ^ (7 * hits 2 1 n) := Nat.pow_le_pow_right (by decide) h
      _ = (14 ^ hits 2 1 n) ^ 7 := by rw [mul_comm 7, pow_mul]
      _ ≤ (2 ^ n * term n) ^ 7 := Nat.pow_le_pow_left (scale n) _
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]; norm_num
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 128 ^ n by positivity)
  nlinarith

private theorem repeatAt {j k : ℕ} (h : term k = term j) (r : ℕ) :
    term (k+r) = term (j+r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, term, term, ih]

/-- Among odd inputs, control the proportion starting at least two divisions. -/
def H1 : Prop := ∃ N : ℕ, ∀ n ≥ N, 5 * hits 4 1 n ≤ 3 * hits 2 1 n

/-- Only deep even visits, with no restriction on individual run lengths. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N, 4 * hits 8 0 n ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a271623_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ j k hj hk he
  have ret (m : ℕ) : ∃ n ≥ m, term n = term j := by
    induction m with
    | zero => exact ⟨j, by omega, rfl⟩
    | succ m ih =>
      obtain ⟨n,hn,ht⟩ := ih
      refine ⟨k + (n-j), by omega, ?_⟩
      rw [repeatAt he, show j + (n-j) = max j n by omega]
      rcases le_total j n with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]
  obtain ⟨n,hn,ht⟩ := ret (A+B+2*term j ^ 7)
  have ha := hA n (by omega)
  have hb := hB n (by omega)
  have hc := budget n
  have hd := growth n (by omega)
  rw [ht] at hd
  omega

end
end OMA.R_oeis_a271623_R1_H1_R1

