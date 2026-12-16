import OMAReductions.R_OeisA232194_conjecture_5_R1_H2_R1
import Mathlib

/-! A truncated divisor identity for the prime-power step of
@Alewawa's quartic reduction. The short divisor statistic is compared
to complete root counts. Beyond the cutoff we index the signed error
by complementary factors. Each argument contributes at most one
logarithm, regardless of the exponent of a prime power. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA232194_conjecture_5_R1_H2_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open ArithmeticFunction

private def band (n : ℕ) := Ico ((n+1)/2) n
private def Q (n x : ℕ) := x^4 + n*(n-x)
private def cap (n : ℕ) := Real.log ((n^4+n^2 : ℕ) : ℝ)

private def w (n d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (Real.log (Nat.sqrt n : ℝ) - Real.log (d : ℝ))

private def short (n v : ℕ) : ℝ :=
  ∑ d ∈ v.divisors, if d ≤ Nat.sqrt n then w n d else 0

private def switched (n v : ℕ) : ℝ :=
  ∑ e ∈ v.divisors, if v/e ≤ Nat.sqrt n then 0 else w n (v/e)

private def model (n : ℕ) : ℝ :=
  ((band n).card : ℝ) * ∑ d ∈ Icc 1 (Nat.sqrt n),
    w n d * (((range d).filter (fun r => d ∣ Q n r)).card : ℝ) / (d : ℝ)

private theorem split (n v : ℕ) (hv : 1 < v) :
    short n v + switched n v = Λ v := by
  let f := fun d (_ : ℕ) => if d ≤ Nat.sqrt n then (0 : ℝ) else w n d
  have h : switched n v = ∑ d ∈ v.divisors, f d (v/d) := by
    exact (Nat.sum_divisorsAntidiagonal' f (n := v)).symm.trans
      (Nat.sum_divisorsAntidiagonal f)
  rw [h,short,← sum_add_distrib]
  have hm : (∑ d ∈ v.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [show v ≠ 1 by omega]
  calc
    _ = ∑ d ∈ v.divisors, w n d := by
      apply sum_congr rfl
      intro d _
      by_cases hd : d ≤ Nat.sqrt n <;> simp [f,hd]
    _ = Λ v := by
      simp only [w,mul_sub,sum_sub_distrib,← sum_mul,hm,zero_mul]
      have ht := sum_moebius_mul_log_eq (n := v)
      simp only [log_apply] at ht
      rw [ht,sub_neg_eq_add,zero_add]

private theorem bounds (n x : ℕ) (hn : 1000 < n) (hx : x ∈ band n) :
    1 < Q n x ∧ Q n x ≤ n^4+n^2 := by
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  unfold Q
  have h := Nat.pow_le_pow_left (show 2 ≤ x by omega) 4
  refine ⟨by omega, Nat.add_le_add (Nat.pow_le_pow_left b.le 4) ?_⟩
  rw [sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem upper (n : ℕ) (hn : 1000 < n) :
    (∑ x ∈ band n, Λ (Q n x)) ≤
      (((band n).filter (fun x => IsPrimePow (Q n x))).card : ℝ) * cap n := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨a,b⟩ := bounds n x hn hx
  split
  · exact vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < Q n x by omega)) (by exact_mod_cast b))
  · next h => exact (vonMangoldt_eq_zero_iff.mpr h).le

/-- One-sided discrepancy of the short divisors from complete periods. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
  model n - (Nat.sqrt n : ℝ) ≤ ∑ x ∈ band n, short n (Q n x)

/-- Cancellation in the complementary Möbius sum, measured against the
complete-period main term with a reserve for two exceptional arguments. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
  2 * cap n + (Nat.sqrt n : ℝ) - model n < ∑ x ∈ band n, switched n (Q n x)

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_5_R1_H2_R1.H1 := by
  intro a b n hn
  have eq : (∑ x ∈ band n, short n (Q n x)) + (∑ x ∈ band n, switched n (Q n x)) =
      ∑ x ∈ band n, Λ (Q n x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => split n _ (bounds n x hn hx).1
  change 2 < ((band n).filter fun x => IsPrimePow (Q n x)).card
  by_contra! h
  have pos : 0 ≤ cap n := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n^4+n^2 from
      (Nat.one_le_pow 4 n (by omega)).trans (Nat.le_add_right _ _))
  have bound := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : _ ≤ (↑(2 : ℕ) : ℝ)) pos
  norm_num only [Nat.cast_ofNat] at bound
  linarith [upper n hn,a n hn,b n hn]

end
end OMA.R_OeisA232194_conjecture_5_R1_H2_R1_H1_R1

