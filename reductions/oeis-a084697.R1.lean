import OMAStatements.S_oeis_a084697
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a084697_R1
open Finset OMA.S_oeis_a084697
open scoped Classical
noncomputable section

open Filter Topology Real

def H1 : Prop :=
  ∀ T : ℕ, 0 < T → ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
    (∑ i ∈ range N, (i : ℝ) * min
      ((sInf {k : ℕ | 0 < k ∧ (a i + k*i).Prime} : ℕ) : ℝ)
      ((T : ℝ) * log N)) / ((N : ℝ)^2 * log N)) atTop (𝓝 c)

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ range N, ((sInf {k : ℕ | 0 < k ∧ (a i + k*i).Prime} : ℕ) : ℝ)^2)
      ≤ C * N * (log N)^2

lemma primeStep (n : ℕ) (hn : 0 < n) (hp : (a n).Prime) (ha : n < a n) :
    (a (n+1)).Prime ∧ n+1 < a (n+1) ∧
    a (n+1) = a n + sInf {k : ℕ | 0 < k ∧ (a n + k*n).Prime} * n := by
  let S := {k : ℕ | 0 < k ∧ (a n + k*n).Prime}
  let R := {p : ℕ | p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ p = a n + k*n}
  have co := hp.coprime_iff_not_dvd.mpr (fun d => ha.not_ge (Nat.le_of_dvd hn d))
  obtain ⟨p,hp',P,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (a n) hn.ne' co
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hp'.le).mp eq.symm
  have e : p = a n + k*n := by rw [mul_comm]; omega
  have non : S.Nonempty := by
    refine ⟨k,?_,e ▸ P⟩
    by_contra! h
    have : k = 0 := by omega
    simp [this] at e
    omega
  obtain ⟨pos,prime⟩ := Nat.sInf_mem non
  have rr : a n + sInf S * n ∈ R := ⟨prime,sInf S,pos,rfl⟩
  have amin : a (n+1) = sInf R := by
    unfold R
    cases n with
    | zero => omega
    | succ k => rw [a]
  have best : a (n+1) = a n + sInf S * n := by
    rw [amin]
    refine le_antisymm (Nat.sInf_le rr) ?_
    obtain ⟨pr,l,hl,el⟩ := Nat.sInf_mem (show R.Nonempty from ⟨_,rr⟩)
    have hl' : l ∈ S := ⟨hl,el ▸ pr⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right n (Nat.sInf_le hl')) _).trans_eq el.symm
  rw [best]
  have := Nat.mul_pos pos hn
  exact ⟨prime,by omega,rfl⟩

lemma state (n : ℕ) (hn : 0 < n) : (a n).Prime ∧ n < a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 0 < n
    · have z := primeStep n h (ih h).1 (ih h).2
      exact ⟨z.1,z.2.1⟩
    have : n = 0 := by omega
    subst n
    change Nat.Prime 2 ∧ 1 < 2
    decide

lemma limitByCaps (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (C : ℝ)
    (hv : ∀ T : ℕ, 0 < T → ∃ c : ℝ, 0 < c ∧ Tendsto (v T) atTop (𝓝 c))
    (error : ∀ T : ℕ, 0 < T → ∀ᶠ N in atTop, v T N ≤ u N ∧ u N - v T N ≤ C/T) :
    ∃ c : ℝ, 0 < c ∧ Tendsto u atTop (𝓝 c) := by
  have cau : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro e he
    obtain ⟨T,hT,hC⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop C).eventually
        (gt_mem_nhds (show 0 < e/4 by positivity)))).exists
    obtain ⟨c,_,hc⟩ := hv T hT
    obtain ⟨B,hB⟩ := eventually_atTop.mp ((error T hT).and
      ((Metric.tendsto_nhds.mp hc) (e/4) (by positivity)))
    refine ⟨B,fun m hm n hn => ?_⟩
    have a₁ := hB m hm
    have a₂ := hB n hn
    simp only [Real.dist_eq,abs_lt] at a₁ a₂ ⊢
    constructor <;> linarith
  obtain ⟨d,hd⟩ := cauchySeq_tendsto_of_complete cau
  obtain ⟨c,pos,hc⟩ := hv 1 one_pos
  exact ⟨d,pos.trans_le (le_of_tendsto_of_tendsto hc hd
    ((error 1 one_pos).mono fun _ h => h.1)),hd⟩

lemma capEstimate (K : ℕ → ℝ) (T N : ℕ) (hT : 0 < T) (hN : 1 < N) (C : ℝ)
    (h : (∑ i ∈ range N, (K i)^2) ≤ C * N * (log N)^2) :
    let u := (∑ i ∈ range N, (i:ℝ)*K i) / ((N:ℝ)^2*log N)
    let v := (∑ i ∈ range N, (i:ℝ)*min (K i) (T * log N)) / ((N:ℝ)^2*log N)
    v ≤ u ∧ u-v ≤ C/T := by
  have p : 0 < (N:ℝ) := by positivity
  have t : 0 < (T:ℝ) := by positivity
  have l : 0 < log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have d : 0 < (N:ℝ)^2 * log N := by positivity
  dsimp only
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) d.le
  rw [← sub_div,div_le_div_iff₀ d t,← sum_sub_distrib]
  have pt (i : ℕ) (hi : i ∈ range N) :
      ((i:ℝ) * K i - i * min (K i) (T * log N)) * ((T:ℝ)*log N)
      ≤ (N:ℝ)*(K i)^2 := by
    have b : (i:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
    rw [← mul_sub,mul_assoc]
    apply mul_le_mul b _ _ p.le
    · rcases le_total (K i) (T * log N) with f|f
      · rw [min_eq_left f,sub_self,zero_mul]; positivity
      rw [min_eq_right f]
      nlinarith [sq_nonneg (K i-T * log N),sq_nonneg (K i)]
    · exact mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by positivity)
  have z := sum_le_sum pt
  rw [← sum_mul,← mul_sum] at z
  apply le_of_mul_le_mul_right _ l
  have r := z.trans (mul_le_mul_of_nonneg_left h p.le)
  linarith only [r]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084697.main := by
  intro caps moment
  let K (i : ℕ) : ℝ := (sInf {k : ℕ | 0 < k ∧ (a i + k*i).Prime} : ℕ)
  let D (N : ℕ) := (N : ℝ)^2 * log N
  let u (N : ℕ) := (∑ i ∈ range N, (i : ℝ)*K i) / D N
  let v (T N : ℕ) := (∑ i ∈ range N, (i : ℝ)*min (K i) (T * log N)) / D N
  obtain ⟨C,hC,mom⟩ := moment
  obtain ⟨c,hc,lim⟩ := limitByCaps u v C caps (by
    intro T hT
    filter_upwards [mom,eventually_gt_atTop (1:ℕ)] with N h hN
    exact capEstimate K T N hT hN C h)
  have sumId (n : ℕ) (hn : 0 < n) :
      (a n : ℝ) = 2 + ∑ i ∈ range n, (i : ℝ)*K i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : 0 < n
      · rw [(primeStep n h (state n h).1 (state n h).2).2.2,
          Nat.cast_add, Nat.cast_mul, ih h, sum_range_succ]
        unfold K
        ring
      have : n = 0 := by omega
      subst n; simp [a]
  have den : Tendsto D atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop B), eventually_gt_atTop (1:ℕ)] with n hn big
    have b : (1:ℝ) < n := by exact_mod_cast big
    exact le_trans hn (le_mul_of_one_le_left (Real.log_pos b).le (one_le_pow₀ b.le))
  refine ⟨c,hc,?_⟩
  have t := (den.const_div_atTop 2).add lim
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [sumId n hn,add_div]

end
end OMA.R_oeis_a084697_R1
