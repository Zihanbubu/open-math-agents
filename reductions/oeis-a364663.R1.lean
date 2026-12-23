import OMAStatements.S_oeis_a364663
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a364663_R1
open Finset OMA.S_oeis_a364663
open scoped Classical
noncomputable section

open Filter Topology

def H1 : Prop := Tendsto (fun n : ℕ => n - a n * a (n-1)) atTop atTop

def H2 : Prop := Tendsto
  (fun n : ℕ => ((a n : ℝ) * a (n-1)) / (a (n+1) : ℝ)^2) atTop (𝓝 1)

lemma tableLen (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

lemma readOld (n i : ℕ) (h : i ≤ n) : (table n).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    by_cases hi : i = n+1
    · subst i; rfl
    rw [table]
    unfold extend
    rw [List.getD_append _ _ _ _ (by rw [tableLen]; omega)]
    exact ih (by omega)

lemma recur (n : ℕ) (h : a n * a (n-1) ≤ n) :
    a (n+1) = a (n - a n * a (n-1)) + 1 := by
  have app (l : List ℕ) (x : ℕ) : (l ++ [x]).getD l.length 0 = x := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_concat_length]; rfl
  change (table (n+1)).getD (n+1) _ = _
  rw [table]
  unfold extend
  rw [← tableLen n, app, tableLen, Nat.add_sub_cancel, readOld _ _ le_rfl,
    readOld n (n-1) (by omega), Nat.dist_comm, Nat.dist_eq_sub_of_le h, readOld _ _ (by omega)]

lemma safe (h : H1) : ∀ᶠ n in atTop, a n * a (n-1) ≤ n := by
  filter_upwards [tendsto_atTop.mp h 1] with n hn
  omega

lemma grow (h : H1) : Tendsto a atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ k ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((safe h).and (h.eventually ih))
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    obtain ⟨good,high⟩ := hN r (by omega)
    rw [recur r good]
    exact Nat.succ_le_succ high

lemma rate (h : H1) (g : H2) :
    Tendsto (fun n : ℕ =>
      ((a (n+1) : ℝ)^3 - ((a (n+1) : ℝ)-1)^3) /
        (3*(1+(a n : ℝ)*a (n-1)))) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (a (n+1) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ((grow h).comp (tendsto_add_atTop_nat 1))).inv_tendsto_atTop
  have ht := (((tendsto_const_nhds (x:=(3:ℝ))).sub
    ((tendsto_const_nhds (x:=(3:ℝ))).mul hi)).add (hi.pow 2)).div
    ((tendsto_const_nhds (x:=(3:ℝ))).mul ((hi.pow 2).add g)) (by norm_num)
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_atTop.mp ((grow h).comp (tendsto_add_atTop_nat 1)) 1] with n hn
  have pos : 0 < (a (n+1) : ℝ) := by
    change 1 ≤ a (n+1) at hn
    exact_mod_cast hn
  dsimp [Function.comp_def]
  field_simp
  ring

-- Error is additive along any parent chain, even when the chain skips
-- intermediate indices. Only its terminal point needs a finite constant.
lemma control (h : H1) (g : H2) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, ∀ n : ℕ, |(a n : ℝ)^3 - 3*n| ≤ C + e*(3*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((safe h).and ((Metric.tendsto_nhds.1 (rate h g)) e he))
  obtain ⟨C,hC⟩ := ((Set.finite_Iic N).image
    (fun j : ℕ => |(a j : ℝ)^3 - 3*j|)).bddAbove
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n ≤ N
    · exact le_add_of_le_of_nonneg (hC ⟨n,low,rfl⟩) (by positivity)
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    obtain ⟨good,s⟩ := hN k (by omega)
    let j := k - a k * a (k-1)
    have breal : (a j : ℝ) = (a (k+1) : ℝ) - 1 := by
      rw [recur k good,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    have lag : (k : ℝ)+1 - j = 1+(a k : ℝ)*a (k-1) := by
      unfold j
      rw [Nat.cast_sub good,Nat.cast_mul]
      ring
    have parent := ih j (by unfold j; omega)
    let D := 3*(1+(a k : ℝ)*a (k-1))
    have hd : 0 < D := by unfold D; positivity
    rw [Real.dist_eq, abs_lt] at s
    have l := (lt_div_iff₀ hd).mp (show 1-e <
      ((a (k+1) : ℝ)^3 - ((a (k+1) : ℝ)-1)^3) / D by unfold D; linarith)
    have r := (div_lt_iff₀ hd).mp (show
      ((a (k+1) : ℝ)^3 - ((a (k+1) : ℝ)-1)^3) / D < 1+e by unfold D; linarith)
    have dz : D = 3*((k : ℝ)+1-j) := by rw [lag]
    rw [dz,← breal] at l r
    rw [abs_le] at parent ⊢
    push_cast
    constructor <;> linarith only [parent.1,parent.2,l,r]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364663.main := by
  intro h g
  have cub : Tendsto (fun n : ℕ => (a n : ℝ)^3 / (3*n)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨C,hC⟩ := control h g (e/2) (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (C/(e/2)))] with n hn hbig
    have hb := (div_lt_iff₀ (by positivity : 0 < e/2)).mp hbig
    have pos : 0 < 3*(n : ℝ) := by positivity
    rw [Real.dist_eq,div_sub_one pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    nlinarith [hC n]
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have y := cub.rpow_const (p:=1/3) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at y
    refine y.congr (fun n => ?_)
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num [Pi.div_apply]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    positivity

end
end OMA.R_oeis_a364663_R1
