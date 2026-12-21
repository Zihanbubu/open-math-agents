import OMAReductions.R_oeis_a381781_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a381781_R1_H2_R1
open Finset OMA.S_oeis_a381781
open scoped Classical
noncomputable section

/-- A parity-restricted approximation condition on pi only. The nearest
multiple of pi to the reciprocal error should have nonzero residue
modulo three, and a sufficiently large quotient. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ (n : ℕ) (a b r : ℤ),
    0 ≤ a ∧ 3*a + (N : ℤ) + 1 < b ∧ (r = 1 ∨ r = 2) ∧
    let d := (a : ℝ) * Real.pi + Real.pi / 2 - n
    0 < d ∧ d < 1 / 30 ∧
    |d⁻¹ - (3*(b : ℝ) + r)*Real.pi| ≤ Real.pi / 2

/-- A uniform local analytic estimate at a pole. -/
def H2 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 10 → |(Real.tan t)⁻¹ - t⁻¹| ≤ t

lemma near_pole (h : H2) (x t : ℝ) (a : ℤ)
    (he : x = (a : ℝ) * Real.pi + Real.pi / 2 - t)
    (ht : 0 < t) (hu : t ≤ 1/10) : |Real.tan x - t⁻¹| ≤ t := by
  rw [show x = Real.pi/2 - t + (a : ℝ)*Real.pi by linarith,
    Real.tan_add_int_mul_pi, Real.tan_pi_div_two_sub]
  exact h t ht hu

theorem main : H1 → H2 → OMA.R_oeis_a381781_R1.H2 := by
  intro approx pole N
  obtain ⟨n, a, b, r, ha, hb, hr, hd, hu, hphase⟩ := approx N
  let d := (a : ℝ)*Real.pi + Real.pi/2 - n
  let e := d⁻¹ - (3*(b : ℝ) + r)*Real.pi
  change 0 < d at hd
  change d < 1/30 at hu
  change |e| ≤ Real.pi/2 at hphase
  obtain ⟨lo, hi⟩ := abs_le.mp hphase
  have dn : (n : ℝ) = (a : ℝ)*Real.pi + Real.pi/2 - d := by unfold d; ring
  have hpi : Real.pi < 16/5 := by linarith [Real.pi_lt_d2]
  have hn := abs_le.mp (near_pole pole n d a dn hd (by linarith))
  by_cases ep : 7/10 < e
  · refine ⟨n, a-3*b-r, by omega, ?_⟩
    push_cast
    unfold e at ep hi
    apply abs_lt.mpr
    constructor <;> linarith [Real.pi_gt_three]
  by_cases en : e < -(7/10)
  · refine ⟨n, a-3*b-r+1, by omega, ?_⟩
    push_cast
    unfold e at en lo
    apply abs_lt.mpr
    constructor <;> linarith [Real.pi_gt_three]
  -- If the first landing is close to a midpoint, triple the integer.
  -- The reciprocal error is divided by three, giving a phase gain.
  have dt : ((3*n : ℕ) : ℝ) = ((3*a+1 : ℤ) : ℝ)*Real.pi + Real.pi/2 - 3*d := by
    push_cast
    linarith
  have ht := abs_le.mp (near_pole pole (3*n : ℕ) (3*d) (3*a+1) dt (by linarith) (by linarith))
  have et : (3*d)⁻¹ = (3:ℝ)⁻¹ * d⁻¹ := by rw [mul_inv]
  rw [et] at ht
  refine ⟨3*n, 3*a+1-b, by omega, ?_⟩
  unfold e at ep en
  rcases hr with rfl | rfl <;> push_cast at * <;> apply abs_lt.mpr <;>
    constructor <;> linarith [Real.pi_gt_three]

end
end OMA.R_oeis_a381781_R1_H2_R1
