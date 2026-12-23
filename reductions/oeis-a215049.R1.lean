import OMAStatements.S_oeis_a215049
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a215049_R1
open Finset OMA.S_oeis_a215049
open scoped Classical
noncomputable section

open Real Filter Topology MeasureTheory

private def level (n : ℕ) := (10^(n+1):ℕ)^4

private def moduli (n : ℕ) := (Icc 2 (level n)).filter fun p : ℕ =>
  p.Prime ∧ (p=2 ∨ p%16=1)

private def strip (n : ℕ) := Ico (10^n:ℕ) (10^(n+1))

private def sieved (n : ℕ) := (strip n).filter fun b => ∀ p ∈ moduli n, ¬ p ∣ 1+b^8

private theorem cutoff (n b : ℕ) (hn : 0 < n) (hb : b ∈ strip n) :
    (1+b^8).Prime ↔ ∀ p ∈ moduli n, ¬ p ∣ 1+b^8 := by
  obtain ⟨l,r⟩ := mem_Ico.mp hb
  have pos : 0 < b := lt_of_lt_of_le (by positivity) l
  have big : level n < 1+b^8 := by
    unfold level
    have h : 10^(n+1) ≤ b^2 := by
      calc
        10^(n+1) ≤ (10:ℕ)^(n*2) := by gcongr <;> omega
        _ = ((10:ℕ)^n)^2 := by rw [pow_mul]
        _ ≤ b^2 := by gcongr
    have z := Nat.pow_le_pow_left h 4
    rw [← pow_mul b] at z
    exact lt_of_le_of_lt z (Nat.lt_add_of_pos_left (by decide))
  constructor
  · intro pr p h d
    have k := mem_Icc.mp (mem_filter.mp h).1
    rcases (Nat.dvd_prime pr).mp d with e|e <;> omega
  intro h
  by_contra bad
  let p := (1+b^8).minFac
  have q : 0 < b^8 := by positivity
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have bound : p^2 ≤ 1+b^8 := Nat.minFac_sq_le_self (by omega) bad
  have upper : p ≤ level n := by
    have s : b^8 < level n ^ 2 := by
      unfold level
      rw [← pow_mul]
      exact Nat.pow_lt_pow_left r (by decide)
    by_contra! lt
    have := Nat.pow_lt_pow_left lt (show (2:ℕ) ≠ 0 by decide)
    omega
  have dvd : p ∣ 1+b^8 := Nat.minFac_dvd _
  apply h p _ dvd
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨hp.two_le,upper⟩,hp,?_⟩
  by_cases e : p=2
  · exact Or.inl e
  right
  rw [add_comm] at dvd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (a:=b) (n:=3) hp e dvd
  norm_num at hk
  omega

def H1 : Prop := ∀ n : ℕ, 0 < n → (a (n+1):ℝ) - a n = ((sieved n).card:ℝ)

theorem exact_strip : H1 := by
  intro n hn
  let A := fun t : ℕ => (Icc 2 (10^t-1)).filter fun b : ℕ => (1+b^8).Prime
  have l : 2 ≤ (10:ℕ)^n := by
    have h : (10:ℕ)^1 ≤ 10^n := by gcongr <;> omega
    norm_num at h
    omega
  have r : (10:ℕ)^n < 10^(n+1) := by rw [pow_succ];omega
  have eq : A (n+1) = A n ∪ sieved n := by
    ext b
    by_cases m : b ∈ strip n
    · have h := mem_Ico.mp m
      rw [mem_union,show b ∈ sieved n ↔ (1+b^8).Prime from
        (mem_filter.trans (and_iff_right m)).trans (cutoff n b hn m).symm]
      simp only [A,mem_filter,mem_Icc]
      have q : 2 ≤ b ∧ b ≤ 10^(n+1)-1 := by omega
      simp [q.1,q.2]
    · have h : b ∉ sieved n := fun t => m (mem_filter.mp t).1
      rw [mem_union,or_iff_left h]
      simp only [A,mem_filter,mem_Icc]
      simp only [strip,mem_Ico] at m
      have w : (2 ≤ b ∧ b ≤ 10^(n+1)-1) ↔ (2 ≤ b ∧ b ≤ 10^n-1) := by omega
      rw [w]
  have dis : Disjoint (A n) (sieved n) := by
    apply disjoint_left.mpr
    intro b m u
    have h := mem_Icc.mp (mem_filter.mp m).1
    have t := mem_Ico.mp (mem_filter.mp u).1
    omega
  have z : a (n+1) = a n + (sieved n).card := by
    change (A (n+1)).card = (A n).card + _
    rw [eq,card_union_of_disjoint dis]
  rw [z,Nat.cast_add];ring

private def D (n : ℕ) := li (10^n)

def H2 : Prop := (∀ n : ℕ, 0 < n → D n < D (n+1)) ∧ Tendsto D atTop atTop

theorem denominator : H2 := by
  have inc (n : ℕ) (hn : 0 < n) : (1:ℝ)/2 ≤ D (n+1) - D n := by
    let x := (10:ℝ)^n
    let y := (10:ℝ)^(n+1)
    have xy : y = x*10 := pow_succ _ _
    have lo : 2 ≤ x := by
      have h : (10:ℝ)^1 ≤ (10:ℝ)^n := pow_le_pow_right₀ (by norm_num) hn
      dsimp [x]
      norm_num at h
      linarith
    have h : x ≤ y := by linarith
    have py : 0 < y := by linarith
    have l := log_pos (show 1 < y by linarith)
    have int {u v : ℝ} (hu : 2 ≤ u) (h : u ≤ v) :
        IntervalIntegrable (fun t => (log t)⁻¹) volume u v := by
      apply ContinuousOn.intervalIntegrable_of_Icc h
      intro t ht
      have f : 1 < t := by linarith [ht.1]
      exact ((Real.continuousAt_log (by linarith : t ≠ 0)).inv₀ (log_pos f).ne').continuousWithinAt
    have r := intervalIntegral.integral_mono_on h
      (show IntervalIntegrable (fun _ => (log y)⁻¹) volume x y from
        continuous_const.intervalIntegrable _ _) (int lo h)
      (fun t ht => inv_anti₀ (log_pos (by linarith [ht.1] : 1 < t))
        (log_le_log (by linarith [ht.1]) ht.2))
    have f := intervalIntegral.integral_add_adjacent_intervals (int le_rfl lo) (int lo h)
    rw [intervalIntegral.integral_const,smul_eq_mul,← div_eq_mul_inv] at r
    have z : (1:ℝ)/2 ≤ (y-x)/log y := (le_div_iff₀ l).mpr (by linarith [log_le_self py.le])
    change _ ≤ (∫ t in (2:ℝ)..y, (log t)⁻¹) - ∫ t in (2:ℝ)..x, (log t)⁻¹
    rw [← f]
    linarith
  refine ⟨fun n hn => by linarith [inc n hn],tendsto_atTop.2 ?_⟩
  intro z
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(z-D 1)+1)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have bound (i : ℕ) (hi : 1 ≤ i) : D 1 + ((i:ℝ)-1)/2 ≤ D i := by
    induction i,hi using Nat.le_induction with
    | base => norm_num
    | succ k h ih => push_cast; linarith [inc k h]
  have : (N:ℝ) < n := by exact_mod_cast (by omega : N < n)
  linarith [bound n (by omega)]

private def constant (n : ℕ) : ℝ :=
  (∏ p ∈ (Icc 2 (level n)).filter Nat.Prime,
    ((p:ℝ) - (if p=2 then 1 else if p%16=1 then 8 else 0))/(p-1))/8

def H3 : Prop := ∃ C : ℝ, |C-261599/10^6| ≤ 1/10^6 ∧ Tendsto constant atTop (𝓝 C)

def H4 : Prop := Tendsto (fun n => ((sieved n).card:ℝ)/(D (n+1)-D n) - constant n)
    atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a215049.main := by
  rintro stripLaw ⟨inc,top⟩ ⟨C,hC,cv⟩ err
  refine ⟨C,hC,?_⟩
  have slope : Tendsto (fun n => ((a (n+1):ℝ)-a n)/(D (n+1)-D n)) atTop (𝓝 C) := by
    have v := err.add cv
    rw [zero_add] at v
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [stripLaw n hn,sub_add_cancel]
  have pos := top.eventually (eventually_gt_atTop 0)
  have ratio (K c : ℝ) : Tendsto (fun n => c + K / D n) atTop (𝓝 c) := by
    simpa [div_eq_mul_inv,Function.comp_def] using
      (tendsto_const_nhds (x:=c)).add ((tendsto_inv_atTop_zero.comp top).const_mul K)
  change Tendsto (fun n => (a n:ℝ) / D n) atTop (𝓝 C)
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨c,zc,cc⟩ := exists_between hz
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((eventually_gt_atTop 0).and ((tendsto_order.1 slope).1 c cc))
    let K := (a N:ℝ)-c*D N
    have h (n : ℕ) (hn : N ≤ n) : c*D n + K ≤ a n := by
      induction n,hn using Nat.le_induction with
      | base => dsimp [K];linarith
      | succ n h ih =>
        have r := (lt_div_iff₀ (sub_pos.mpr (inc n (hN n h).1))).mp (hN n h).2
        linarith
    filter_upwards [eventually_ge_atTop N,pos,(tendsto_order.1 (ratio K c)).1 z zc] with n hn p t
    apply t.trans_le
    rw [show c + K/D n = (c*D n + K)/D n by field_simp]
    exact div_le_div_of_nonneg_right (h n hn) p.le
  · intro z hz
    obtain ⟨c,cc,cz⟩ := exists_between hz
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((eventually_gt_atTop 0).and ((tendsto_order.1 slope).2 c cc))
    let K := (a N:ℝ)-c*D N
    have h (n : ℕ) (hn : N ≤ n) : (a n:ℝ) ≤ c*D n + K := by
      induction n,hn using Nat.le_induction with
      | base => dsimp [K];linarith
      | succ n h ih =>
        have r := (div_lt_iff₀ (sub_pos.mpr (inc n (hN n h).1))).mp (hN n h).2
        linarith
    filter_upwards [eventually_ge_atTop N,pos,(tendsto_order.1 (ratio K c)).2 z cz] with n hn p t
    apply lt_of_le_of_lt _ t
    rw [show c + K/D n = (c*D n + K)/D n by field_simp]
    exact div_le_div_of_nonneg_right (h n hn) p.le

end
end OMA.R_oeis_a215049_R1
