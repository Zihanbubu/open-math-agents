import OMAStatements.S_oeis_a228993
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a228993_R1
open Finset OMA.S_oeis_a228993
open scoped Classical
noncomputable section

open Filter Topology

/-- Three-step capture and one-step trapping, including possible rational iterates. -/
def H1 : Prop :=
  let I := Set.Icc (3.276 : ℝ) 3.277
  Set.MapsTo (f^[3]) (Set.Ioo 3 4) I ∧ Set.MapsTo f I I

/-- Stability in the displacement scale of a rational cut. -/
def H2 : Prop :=
  ∀ q : ℚ, (q:ℝ) ∈ Set.Icc (3.276 : ℝ) 3.277 →
    ∀ x ∈ Set.Icc (3.276 : ℝ) 3.277, 2 * |x - q| ≤ |f q - q| →
      2 * |f x - f q| ≤ |f q - q|

/-- A large oscillation must straddle a cut moving much farther than the jump. -/
def H3 : Prop :=
  ∀ x ∈ Set.Icc (3.276 : ℝ) 3.277, ∀ y ∈ Set.Icc (3.276 : ℝ) 3.277,
    x ≤ y → y - x < 2 * |f x - f y| →
    ∃ q : ℚ, x ≤ q ∧ (q:ℝ) ≤ y ∧ 4 * |f x - f y| < |f q - q|

lemma shrink (stable : H2) (jump : H3) {x y D : ℝ}
    (hx : x ∈ Set.Icc (3.276 : ℝ) 3.277) (hy : y ∈ Set.Icc (3.276 : ℝ) 3.277)
    (xy : |x-y| ≤ D) (xx : |f x-x| ≤ D) (xy' : |f x-y| ≤ D)
    (yy : |f y-y| ≤ D) (yx : |f y-x| ≤ D) :
    |f x - f y| ≤ D/2 := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm]
    exact this hy hx (by rwa [abs_sub_comm]) yy yx xx xy' (le_of_not_ge h)
  by_contra! bad
  obtain ⟨q,hxq,hqy,hq⟩ := jump x hx y hy h (by linarith [(abs_le.mp xy).1])
  have hqI : (q:ℝ) ∈ Set.Icc (3.276:ℝ) 3.277 := ⟨hx.1.trans hxq,hqy.trans hy.2⟩
  have near : |x - q| ≤ D := abs_le.mpr
    ⟨by linarith [(abs_le.mp xy).1],by linarith [abs_nonneg (x-y)]⟩
  have far : |f x - q| ≤ D := abs_le.mpr
    ⟨by linarith [(abs_le.mp xy').1],by linarith [(abs_le.mp xx).2]⟩
  have small := stable q hqI x hx (by linarith)
  have tr := abs_sub_le (f q) (f x) (q:ℝ)
  rw [abs_sub_comm (f q) (f x)] at tr
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a228993.main := by
  intro trap stable jump x _ lo hi
  let I := Set.Icc (3.276 : ℝ) 3.277
  have enter : Set.MapsTo (f^[3]) (Set.Ioo 3 4) I := trap.1
  have maps : Set.MapsTo f I I := trap.2
  have diam (N : ℕ) : ∀ a ∈ I, ∀ b ∈ I, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |f^[m] a - f^[n] b| ≤ (1/2:ℝ)^N := by
    induction N with
    | zero =>
      intro a ha b hb m n _ _
      obtain ⟨l,r⟩ := maps.iterate m ha
      obtain ⟨s,t⟩ := maps.iterate n hb
      rw [pow_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | succ N ih =>
      rintro a ha b hb (_|m) (_|n) hm hn <;> try omega
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ,
        ← div_eq_mul_one_div]
      apply shrink stable jump (maps.iterate m ha) (maps.iterate n hb)
      · exact ih a ha b hb m n (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih a ha a ha (m+1) m (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih a ha b hb (m+1) n (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih b hb b hb (n+1) n (by omega) (by omega)
      · rw [← Function.iterate_succ_apply' f]
        exact ih b hb a ha (n+1) m (by omega) (by omega)
  let a := f^[3] x
  let b := f^[3] Real.pi
  have ha : a ∈ I := enter ⟨lo,hi⟩
  have hb : b ∈ I := enter ⟨Real.pi_gt_three,Real.pi_lt_four⟩
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have cc : CauchySeq (fun n : ℕ => f^[n] a) := by
    refine cauchySeq_of_le_tendsto_0 _ (fun m n N hm hn => ?_) hz
    simpa only [Real.dist_eq] using diam N a ha a ha m n hm hn
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete cc
  have hb' : Tendsto (fun n : ℕ => f^[n] b) atTop (𝓝 l) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim := hz.add (tendsto_iff_dist_tendsto_zero.mp hl)
    rw [zero_add] at hlim
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
    exact (dist_triangle _ (f^[n] a) _).trans
      (add_le_add_left (by simpa only [Real.dist_eq] using diam n b hb a ha n n le_rfl le_rfl) _)
  refine ⟨l,(tendsto_add_atTop_iff_nat 3).mp ?_,(tendsto_add_atTop_iff_nat 3).mp ?_⟩
  · simpa only [Function.iterate_add_apply] using hl
  · simpa only [Function.iterate_add_apply] using hb'

end
end OMA.R_oeis_a228993_R1
