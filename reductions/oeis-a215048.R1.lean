import OMAStatements.S_oeis_a215048
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a215048_R1
open Finset OMA.S_oeis_a215048
open scoped Classical
noncomputable section

open Real Filter Topology MeasureTheory

private theorem integrate {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (log t)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro t ht
  have lo : 1 < t := by linarith [ht.1]
  exact ((Real.continuousAt_log (by linarith : t ≠ 0)).inv₀ (log_pos lo).ne').continuousWithinAt

private theorem ends {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b-a)*(log b)⁻¹ ≤ (∫ t in a..b, (log t)⁻¹) ∧
    (∫ t in a..b, (log t)⁻¹) ≤ (b-a)*(log a)⁻¹ := by
  have f := integrate ha hab
  have g (y : ℝ) : IntervalIntegrable (fun _ => (log y)⁻¹) volume a b :=
    continuous_const.intervalIntegrable _ _
  have h : AntitoneOn (fun t => (log t)⁻¹) (Set.Icc a b) := by
    intro x hx y _ xy
    exact inv_anti₀ (log_pos (by linarith [hx.1] : 1 < x)) (log_le_log (by linarith [hx.1]) xy)
  have a1 := intervalIntegral.integral_mono_on hab (g b) f
    (fun t ht => h ht ⟨hab,le_rfl⟩ ht.2)
  have a2 := intervalIntegral.integral_mono_on hab f (g a)
    (fun t ht => h ⟨le_rfl,hab⟩ ht ht.1)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at a1 a2
  exact ⟨a1,a2⟩

private def cut (x : ℝ) := x/(log x)^2

private theorem cut_ok : ∀ᶠ x in atTop, 2 ≤ cut x ∧ cut x ≤ x := by
  have h : Tendsto (fun x : ℝ => (log x)^2/x) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n:=2)).tendsto_div_nhds_zero
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℝ)] with x h l u
  dsimp [cut]
  have v := (div_lt_iff₀ u).mp h
  have p : 0 < (log x)^2 := by
    have : 0 < log x := by linarith
    positivity
  exact ⟨(le_div_iff₀ p).mpr (by linarith), div_le_self u.le (by nlinarith)⟩

private theorem log_cut :
    Tendsto (fun x => log x / log (cut x)) atTop (𝓝 1) := by
  have v : Tendsto (fun x : ℝ => log (log x)/log x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have w := ((tendsto_const_nhds (x:=(1:ℝ))).sub (v.const_mul 2)).inv₀ (by norm_num)
  norm_num at w
  refine w.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),cut_ok] with x hx ok
  have l := log_pos hx
  have ly : 0 < log (cut x) := log_pos (by linarith [ok.1])
  have eq : log (cut x) = log x - 2 * log (log x) := by
    unfold cut
    rw [log_div (by linarith) (by positivity),log_pow]
    norm_num
  have e : 1 - 2 * (log (log x) / log x) = log (cut x) / log x := by
    rw [eq];field_simp
  simp only [e,inv_div]

def H1 : Prop := Tendsto (fun x : ℝ => li x * (log x / x)) atTop (𝓝 1)

theorem logarithmic_integral : H1 := by
  have lo : Tendsto (fun x : ℝ => 1-2/x) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 2)
  have hi : Tendsto (fun x => (log x)⁻¹ * (log 2)⁻¹ + log x / log (cut x))
      atTop (𝓝 1) := by
    simpa using (((tendsto_inv_atTop_zero.comp tendsto_log_atTop).mul_const
      ((log 2)⁻¹)).add log_cut)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have u : 0 < x := by linarith
    have v := log_pos (show 1 < x by linarith)
    calc
      _ = (x-2)*(log x)⁻¹*(log x/x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (ends le_rfl hx).1 (by positivity)
  · filter_upwards [cut_ok] with x ok
    have u : 0 < x := by linarith [ok.1,ok.2]
    have v := log_pos (show 1 < x by linarith [ok.1,ok.2])
    have w := log_pos (show 1 < cut x by linarith [ok.1])
    have two := log_pos (by norm_num : (1:ℝ) < 2)
    have a := (ends le_rfl ok.1).2
    have b := (ends ok.1 ok.2).2
    have c := add_le_add a b
    rw [intervalIntegral.integral_add_adjacent_intervals (integrate le_rfl ok.1)
      (integrate ok.1 ok.2)] at c
    calc
      _ ≤ (cut x*(log 2)⁻¹+x*(log (cut x))⁻¹)*(log x/x) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply c.trans
        gcongr
        · linarith
        · linarith [ok.1]
      _ = _ := by
        have eq : cut x * (log x/x) = (log x)⁻¹ := by unfold cut;field_simp
        rw [add_mul,mul_right_comm (cut x),eq]
        field_simp

private def roots (p : ℕ) : ℝ := if p = 2 then 1 else if p%8=1 then 4 else 0

private def localProduct (N : ℕ) : ℝ :=
  (∏ p ∈ (range (N+1)).filter Nat.Prime, ((p:ℝ)-roots p)/(p-1))/4

private def bases (n : ℕ) := (Icc 2 (10^n-1)).filter fun b : ℕ => (1+b^4).Prime

private def mass (n : ℕ) := ∑ b ∈ bases n, log b

def H2 : Prop := ∃ C : ℝ, |C-66974/10^5| ≤ 1/10^5 ∧ Tendsto localProduct atTop (𝓝 C)

def H3 : Prop := Tendsto (fun n : ℕ => mass n / (10:ℝ)^n - localProduct (10^n))
    atTop (𝓝 0)

section Weights

private theorem squeeze (n : ℕ) (ok : 2 ≤ cut (10^n) ∧ cut (10^n) ≤ 10^n) :
    mass n / (10:ℝ)^n ≤ (a n:ℝ) * (log (10^n) / 10^n) ∧
    (a n:ℝ) * (log (10^n) / 10^n) ≤
      (log (10^n))⁻¹ + mass n / (10:ℝ)^n * (log (10^n) / log (cut (10^n))) := by
  let x : ℝ := 10^n
  let S := bases n
  let B := S.filter fun i : ℕ => (i:ℝ) ≤ cut x
  let R := S \ B
  have lo : 2 ≤ cut x := ok.1
  have hi : cut x ≤ x := ok.2
  have xp : 0 < x := by linarith
  have lx := log_pos (show 1 < x by linarith)
  have lc := log_pos (show 1 < cut x by linarith)
  have bb (b : ℕ) (h : b ∈ S) : 2 ≤ (b:ℝ) ∧ (b:ℝ) ≤ x := by
    obtain ⟨m,r⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact ⟨by exact_mod_cast m,by unfold x; exact_mod_cast (show b ≤ 10^n by omega)⟩
  have size : (B.card:ℝ) ≤ cut x := by
    have sub : B ⊆ Icc 1 ⌊cut x⌋₊ := by
      intro b h
      obtain ⟨t,d⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨by have := (mem_Icc.mp (mem_filter.mp t).1).1;omega,Nat.le_floor d⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    exact (show (B.card:ℝ) ≤ ⌊cut x⌋₊ by exact_mod_cast (show B.card ≤ ⌊cut x⌋₊ by omega)).trans
      (Nat.floor_le (by linarith))
  have lower : (R.card:ℝ)*log (cut x) ≤ mass n := by
    calc
      _ = ∑ _i ∈ R, log (cut x) := by simp
      _ ≤ ∑ i ∈ R, log i := by
        apply sum_le_sum
        intro i h
        obtain ⟨t,d⟩ := mem_sdiff.mp h
        exact log_le_log (by linarith) (le_of_not_ge fun g => d (mem_filter.mpr ⟨t,g⟩))
      _ ≤ ∑ i ∈ S, log i := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun i h _ => log_nonneg (by linarith [(bb i h).1]))
  have upp : mass n ≤ (a n:ℝ)*log x := by
    calc
      _ ≤ ∑ _i ∈ S, log x := sum_le_sum fun i h =>
        log_le_log (by linarith [(bb i h).1]) (bb i h).2
      _ = (S.card:ℝ)*log x := by simp
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right upp xp.le
  have ca : a n = B.card + R.card := by
    have s : B ⊆ S := filter_subset _ _
    exact (Nat.add_comm B.card R.card |>.trans (card_sdiff_add_card_eq_card s)).symm
  have h : (a n:ℝ) ≤ cut x + mass n / log (cut x) := by
    rw [ca,Nat.cast_add]
    exact add_le_add size ((le_div_iff₀ lc).mpr lower)
  apply (mul_le_mul_of_nonneg_right h (div_nonneg lx.le xp.le)).trans
  have e : cut x * (log x / x) = (log x)⁻¹ := by unfold cut;field_simp
  rw [add_mul,e]
  exact le_of_eq (by change _ = (log x)⁻¹ + mass n / x * (log x/log (cut x));ring)

end Weights

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a215048.main := by
  rintro liLaw ⟨C,hC,c⟩ dist
  refine ⟨C,hC,?_⟩
  have tx := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)
  have tn := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 10)
  have t : Tendsto (fun n => mass n / (10:ℝ)^n) atTop (𝓝 C) := by
    simpa [Function.comp_def] using dist.add (c.comp tn)
  have v := (tendsto_inv_atTop_zero.comp tendsto_log_atTop).comp tx
  have up := v.add (t.mul (log_cut.comp tx))
  rw [mul_one,zero_add] at up
  have st : Tendsto (fun n => (a n:ℝ)*(log (10^n)/10^n)) atTop (𝓝 C) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t up
    · filter_upwards [tx.eventually cut_ok] with n h using (squeeze n h).1
    · filter_upwards [tx.eventually cut_ok] with n h using (squeeze n h).2
  have r := st.div ((show Tendsto _ _ _ from liLaw).comp tx) one_ne_zero
  rw [div_one] at r
  refine r.congr' ?_
  filter_upwards [tx.eventually (eventually_gt_atTop 1)] with n h
  have u := log_pos h
  have z : log ((10:ℝ)^n)/(10:ℝ)^n ≠ 0 := by positivity
  exact mul_div_mul_right _ _ z

end
end OMA.R_oeis_a215048_R1
