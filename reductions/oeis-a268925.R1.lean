import OMAStatements.S_oeis_a268925
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a268925_R1
open Finset OMA.S_oeis_a268925
open scoped Classical
noncomputable section

open Filter Topology

def H1 : Prop := ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
    (∑ n ∈ Icc 1 N, ((2 * Real.log (e n)^2 - (a n : ℝ)) / (c * n * Real.log n) - 1)^2) / (N:ℝ)) atTop (𝓝 0)

def H2 : Prop := ∃ b δ : ℝ, 0 < δ ∧ 1/3+2*δ < b ∧ b+δ < 2 ∧
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ((2 * Real.log (e n)^2 / (n:ℝ)^2 - b)/δ)^2) / (N:ℝ)) atTop (𝓝 0)

theorem density (Q : ℕ → Prop) (w : ℕ → ℝ) (pos : ∀ n, 0 ≤ w n)
    (avg : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, w n) / (N:ℝ)) atTop (𝓝 0))
    (imp : ∀ᶠ n in atTop, w n < 1 → Q n) : AlmostAlways Q := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 imp
  have tj : Tendsto (fun N : ℕ => (J:ℝ) / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have base : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have tl : Tendsto (fun N : ℕ => 1 - (J:ℝ)/N - (∑ n ∈ Icc 1 N, w n)/N) atTop (𝓝 1) := by
    simpa using (base.sub tj).sub avg
  unfold AlmostAlways
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tl base
  · filter_upwards [eventually_gt_atTop 0] with N hN
    let G := (Icc 1 N).filter Q
    have e : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} = (G : Set ℕ) := by
      ext i; simp [G,and_assoc]
    rw [e,Set.ncard_coe_finset]
    have step : ∑ _i ∈ Icc 1 N, (1:ℝ) ≤
        ∑ i ∈ Icc 1 N, ((if Q i then (1:ℝ) else 0) + (if i < J then (1:ℝ) else 0) + w i) := by
      apply sum_le_sum
      intro i _
      have p := pos i
      split_ifs with a b b
      · linarith
      · linarith
      · linarith
      · have := mt (hJ i (by omega)) a
        linarith
    have low : ((Icc 1 N).filter fun i => i < J).card ≤ J := by
      apply le_trans (card_le_card (t:=range J) ?_) (card_range J).le
      exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole] at step
    have nc : (Icc 1 N).card = N := by simp [Nat.card_Icc]
    rw [sum_const,nc,nsmul_eq_mul,mul_one] at step
    have l : (N:ℝ) ≤ G.card + (J:ℝ) + ∑ n ∈ Icc 1 N, w n := by
      have l' : (((Icc 1 N).filter fun i => i < J).card:ℝ) ≤ J := by exact_mod_cast low
      unfold G
      linarith
    have hn : 0 < (N:ℝ) := by positivity
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have e : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} = ((Icc 1 N).filter Q : Finset ℕ) := by
      ext i; simp [and_assoc]
    rw [e,Set.ncard_coe_finset]
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    rw [one_mul]
    have lt : ((Icc 1 N).filter Q).card ≤ N := (card_filter_le (Icc 1 N) Q).trans (by simp [Nat.card_Icc])
    exact_mod_cast lt

theorem closeTo {u : ℝ} (h : u^2 < 1) : -1 < u ∧ u < 1 := by
  constructor <;> nlinarith [sq_nonneg (u-1),sq_nonneg (u+1)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268925.main := by
  rintro ⟨c,hc,hd⟩ ⟨b,δ,hδ,l,u,he⟩
  let w (n : ℕ) := ((2 * Real.log (e n)^2 - (a n : ℝ)) / (c * n * Real.log n) - 1)^2
  let v (n : ℕ) := ((2 * Real.log (e n)^2 / (n:ℝ)^2 - b)/δ)^2
  let r := fun n => w n + v n
  have pos (n : ℕ) : 0 ≤ r n := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have avg : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, r n) / (N:ℝ)) atTop (𝓝 0) := by
    simpa only [r,w,v,sum_add_distrib,add_div,add_zero] using hd.add he
  have lg : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have joint : ∀ᶠ n : ℕ in atTop, r n < 1 →
      (a n:ℝ) < 2 * Real.log (e n)^2 ∧
      (2 * (n:ℝ)^2/6 < a n ∧ (a n:ℝ) < 2*(n:ℝ)^2) := by
    filter_upwards [eventually_gt_atTop 1, lg.eventually (gt_mem_nhds
      (show 0 < δ/(2*c) by positivity))] with n hn small
    intro t
    have h : 1 < (n:ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have logp := Real.log_pos h
    have p : 0 < c * n * Real.log n := by positivity
    have a1 : w n < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) t
    have a2 : v n < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) t
    unfold w at a1
    unfold v at a2
    obtain ⟨d1,d2⟩ := closeTo a1
    obtain ⟨e1,e2⟩ := closeTo a2
    have d3 := (lt_div_iff₀ p).mp (by linarith :
      0 < (2 * Real.log (e n)^2 - (a n:ℝ)) / (c*n*Real.log n))
    have d4 := (div_lt_iff₀ p).mp (by linarith :
      (2 * Real.log (e n)^2 - (a n:ℝ)) / (c*n*Real.log n) < 2)
    rw [lt_div_iff₀ hδ] at e1
    rw [div_lt_iff₀ hδ] at e2
    have sq : 0 < (n:ℝ)^2 := by positivity
    have low := (lt_div_iff₀ sq).mp (by linarith :
      1/3 + δ < 2*Real.log (e n)^2 / (n:ℝ)^2)
    have high := (div_lt_iff₀ sq).mp (by linarith :
      2*Real.log (e n)^2 / (n:ℝ)^2 < 2)
    have m := (div_lt_div_iff₀ hn0 (by positivity : 0 < 2*c)).mp small
    have t' := mul_lt_mul_of_pos_right m hn0
    refine ⟨by linarith,by linarith,by linarith⟩
  constructor
  · exact density _ r pos avg (joint.mono (fun _ h t => (h t).1))
  · exact density _ r pos avg (joint.mono (fun _ h t => (h t).2))

end
end OMA.R_oeis_a268925_R1
