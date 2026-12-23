import OMAReductions.R_oeis_a091666_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a091666_R1_H3_R1
open Finset OMA.S_oeis_a091666
open scoped Classical
noncomputable section

open Filter Topology Real

-- H1 probes bounded observables only, at each fixed positive frequency.
def H1 : Prop := ∀ t : ℝ, 0 < t → Tendsto (fun N : ℕ =>
    (∑ n ∈ Icc 1 N, (1 - exp (-(t * ((gap (primeAt n) : ℝ) / log N))))) / N)
    atTop (𝓝 (2*t/(1+2*t)))

-- H2 prevents a vanishing fraction of very long gaps from carrying the mean.
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 1 N, ((gap (primeAt n) : ℝ) / log N)^2) / N ≤ C

theorem sandwich (x : ℝ) (hx : 0 ≤ x) :
    1 - exp (-x) ≤ x ∧ x ≤ 1 - exp (-x) + x^2 := by
  constructor
  · linarith [add_one_le_exp (-x)]
  have he : exp (-x) * (x+1) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-x)).le
    rwa [← exp_add,neg_add_cancel,exp_zero] at h
  have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) hx
  nlinarith

theorem averaged (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (t : ℝ) (ht : 0 < t) :
    let L := (∑ n ∈ Icc 1 N, (1 - exp (-(t * f n)))) / N
    L ≤ t * ((∑ n ∈ Icc 1 N, f n) / N) ∧
    t * ((∑ n ∈ Icc 1 N, f n) / N) ≤ L + t^2 * ((∑ n ∈ Icc 1 N, (f n)^2) / N) := by
  dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun n _ =>
      (sandwich _ (mul_nonneg ht.le (hf n))).1) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro n _
    rw [← mul_pow]
    exact (sandwich _ (mul_nonneg ht.le (hf n))).2

theorem main : H1 → H2 → OMA.R_oeis_a091666_R1.H3 := by
  rintro lap ⟨C,hC,hm⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := min (ε/20) (ε/(4*C))
  have ht : 0 < t := by unfold t; positivity
  have h1 : t ≤ ε/20 := min_le_left ..
  have h2 : t * (4*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have ht2 : 0 < ε*t/4 := by positivity
  have lo : 2*t - ε*t/4 ≤ 2*t/(1+2*t) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right h1 ht.le, mul_nonneg he.le (sq_nonneg t)]
  have up : 2*t/(1+2*t) ≤ 2*t := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  filter_upwards [hm, (Metric.tendsto_nhds.mp (lap t ht)) _ ht2, eventually_ge_atTop 2]
    with N hM hL hN
  rw [Real.dist_eq, abs_lt] at hL ⊢
  let f (n : ℕ) := (gap (primeAt n) : ℝ) / log N
  have log0 := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
  have hf (n : ℕ) : 0 ≤ f n := div_nonneg (by positivity) log0
  obtain ⟨a1,a2⟩ := averaged N f hf t ht
  have eq : (∑ n ∈ Icc 1 N, f n) / N =
      (∑ n ∈ Icc 1 N, (gap (primeAt n) : ℝ)) / (N * log N) := by
    unfold f
    rw [← sum_div, div_div, mul_comm (log _)]
  rw [eq] at a1 a2
  have hh := mul_le_mul_of_nonneg_left hM (sq_nonneg t)
  have cost : t^2*C ≤ ε*t/4 := by nlinarith [mul_le_mul_of_nonneg_right h2 ht.le]
  unfold f at a1 a2
  constructor
  · apply lt_of_mul_lt_mul_left _ ht.le
    linarith
  · apply lt_of_mul_lt_mul_left _ ht.le
    linarith

end
end OMA.R_oeis_a091666_R1_H3_R1
