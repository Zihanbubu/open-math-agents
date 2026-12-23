import OMAReductions.R_oeis_a345755_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a345755_R1_H2_R1
open Finset OMA.S_oeis_a345755
open scoped Classical
noncomputable section

open Real

-- Arbitrarily placed gaps, without any grid constraint.
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → e < 2 → ∃ x : ℕ, 2 ≤ x ∧ ∀ p : ℕ, p.Prime → x < p →
    (x : ℝ) + 34 * (log x / log 2) ^ e < p

def H2 : Prop :=
  ∀ e : ℝ, 0 < e → e < 2 → ∀ n : ℕ, 2 ≤ n →
    boundary (n+2) e ≤ boundary n e + 34 * (log n / log 2) ^ e

lemma base (x : ℝ) (h : 2 ≤ x) : 1 ≤ log x / log 2 := by
  exact (one_le_div (by linarith [Real.log_two_gt_d9])).mpr (log_le_log (by norm_num) h)

lemma grow (e : ℝ) (he : 0 < e) (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) ≤ boundary n e :=
  le_mul_of_one_le_right (by positivity) (one_le_rpow (base _ (by exact_mod_cast hn)) he.le)

-- The two-step estimate is unconditional.
lemma twoSteps : H2 := by
  intro e he he' n hn
  unfold boundary
  push_cast
  generalize hx : (n : ℝ) = x
  have h : 2 ≤ x := by rw [← hx]; exact_mod_cast hn
  have px : 0 < x := by linarith
  have l2 := Real.log_two_gt_d9
  have lp : 0 < log 2 := by linarith
  have lx : 1/2 ≤ log x := by linarith [log_le_log (by norm_num) h]
  have a := log_le_sub_one_of_pos (show 0 < (x+2)/x by positivity)
  rw [log_div (by positivity) px.ne'] at a
  have b : log (x+2) / log 2 ≤ (log x / log 2) * (1+4/x) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right lp).mpr
    have f := (le_div_iff₀ px).mp (show log (x+2) - log x + 1 ≤ (x+2)/x by linarith)
    field_simp
    nlinarith
  have u : 1 ≤ 1+4/x := le_add_of_nonneg_right (by positivity)
  have size : (x+2)*(1+4/x)^2 ≤ x+34 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 24*x+16 by positivity)]
  have bp := base x h
  have bp' := base (x+2) (by linarith)
  calc
    _ ≤ (x+2)*((log x / log 2)*(1+4/x))^e :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) b he.le) (by positivity)
    _ ≤ (x+2)*((log x / log 2)^e*(1+4/x)^2) := by
      rw [mul_rpow (by linarith) (by linarith)]
      have hpow := rpow_le_rpow_of_exponent_le u he'.le
      rw [rpow_two] at hpow
      gcongr
    _ = (x+2)*(1+4/x)^2*(log x / log 2)^e := by ring
    _ ≤ (x+34)*(log x / log 2)^e :=
      mul_le_mul_of_nonneg_right size (Real.rpow_nonneg (by linarith) _)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a345755_R1.H2 := by
  intro gap spacing e he he'
  obtain ⟨x,hx,hg⟩ := gap e he he'
  have high : ∃ k : ℕ, (x : ℝ) < boundary (k+2) e :=
    ⟨x,lt_of_lt_of_le (by push_cast; linarith) (grow e he _ (by omega))⟩
  have below : boundary 2 e ≤ x := by
    have lp : log 2 ≠ 0 := by linarith [Real.log_two_gt_d9]
    unfold boundary
    push_cast
    rw [div_self lp,Real.one_rpow,mul_one]
    exact_mod_cast hx
  have hs := Nat.find_spec high
  cases H : Nat.find high with
  | zero =>
    rw [H] at hs
    exact False.elim (not_lt_of_ge below hs)
  | succ k =>
    have hmin := Nat.find_min high (show k < Nat.find high by rw [H]; omega)
    let n := k+2
    have hn : 2 ≤ n := by unfold n; omega
    have low : boundary n e ≤ x := le_of_not_gt hmin
    have nx := (grow e he n hn).trans low
    rw [H,show k.succ+2 = n+1 by unfold n; omega] at hs
    refine ⟨n+1,by omega,?_⟩
    rintro ⟨p,hp,hpl,hpu⟩
    have hxp : x < p := by exact_mod_cast hs.trans hpl
    have lp : 0 < log 2 := by linarith [Real.log_two_gt_d9]
    have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have ratio := div_le_div_of_nonneg_right (log_le_log (by linarith) nx) lp.le
    have mono := rpow_le_rpow (by linarith [base n n2]) ratio he.le
    exact (hg p hp hxp).not_ge (hpu.trans ((spacing e he he' n hn).trans
      (add_le_add low (mul_le_mul_of_nonneg_left mono (by norm_num)))))

end
end OMA.R_oeis_a345755_R1_H2_R1
