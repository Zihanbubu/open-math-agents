import OMAStatements.S_oeis_a217552
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a217552_R1
open Finset OMA.S_oeis_a217552
open scoped Classical
noncomputable section

open Filter Real

private def cand (s : ℕ × Finset ℕ) :=
  {x : ℕ | s.1 < x ∧ Admissible (insert x s.2)}

private def build : ℕ → ℕ × Finset ℕ
  | 0 => (0,{0})
  | n+1 =>
    let s := build n
    let y := sInf (cand s)
    (y,insert y s.2)

private theorem extend (s : ℕ × Finset ℕ) (hs : s.1 ∈ s.2) (ha : Admissible s.2) :
    (cand s).Nonempty := by
  let y := s.1+(s.2.card+1).factorial
  refine ⟨y,Nat.lt_add_of_pos_right (Nat.factorial_pos _),fun p hp => ?_⟩
  by_cases small : p ≤ s.2.card+1
  · obtain ⟨r,hr,f⟩ := ha p hp
    refine ⟨r,hr,fun x hx => ?_⟩
    rcases mem_insert.mp hx with eq|m
    · rw [eq]
      unfold y
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp.pos small),add_zero,Nat.mod_mod]
      exact f _ hs
    · exact f x m
  · by_contra! h
    have sub : range p ⊆ (insert y s.2).image (· % p) := by
      intro r hr
      obtain ⟨x,hx,e⟩ := h r (mem_range.mp hr)
      exact mem_image.mpr ⟨x,hx,e⟩
    have b := ((card_le_card sub).trans card_image_le).trans (card_insert_le _ _)
    rw [card_range] at b
    exact small b

private theorem offsets : ∃ g, GreedyOffsets g := by
  let g := fun n => (build n).1
  have spec (n : ℕ) : (build n).1 ∈ (build n).2 ∧ Admissible (build n).2 ∧
      (build n).2 = (range (n+1)).image g := by
    induction n with
    | zero =>
      refine ⟨by simp [build],fun p hp => ⟨1,hp.one_lt,?_⟩,by simp [g,build]⟩
      intro x hx
      simp [build] at hx
      simp [hx]
    | succ n ih =>
      have m := Nat.sInf_mem (extend _ ih.1 ih.2.1)
      refine ⟨mem_insert_self _ _,m.2,?_⟩
      rw [range_add_one,image_insert,← ih.2.2]
      rfl
  refine ⟨g,rfl,fun n => ?_⟩
  rw [← (spec n).2.2]
  have e := extend _ (spec n).1 (spec n).2.1
  exact ⟨Nat.sInf_mem e,fun _ h => Nat.sInf_le (s := cand (build n)) h⟩

private theorem weight (g : ℕ → ℕ) (hg : GreedyOffsets g) :
    ∃ K : ℝ, 0 < K ∧ HasSum (fun i : ℕ => exp (-(g i : ℝ)/K)) (exp (2/K)) := by
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun n => (hg.2 n).1.1
  let a := 1/(4*((g 1:ℝ)+2))
  have pa : 0 < a := by unfold a;positivity
  have ua : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (g 1)]
  let f := fun (i : ℕ) (t : ℝ) => exp (-((g i:ℝ)+2)*t)
  let F := fun t => ∑' i, f i t
  have dom (u : ℝ) (hu : 0 < u) : Summable (fun i : ℕ => exp (-u)^i) :=
    summable_geometric_of_lt_one (exp_pos _).le (by rw [exp_lt_one_iff];linarith)
  have cmp (i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a 1) : ‖f i t‖ ≤ exp (-a)^i := by
    unfold f
    rw [Real.norm_of_nonneg (exp_pos _).le,← exp_nat_mul,exp_le_exp]
    have hi : (i:ℝ) ≤ g i := by exact_mod_cast (show i ≤ g i from mono.id_le i)
    nlinarith [ht.1, mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sub_nonneg.mpr ht.1)]
  have cont : ContinuousOn F (Set.Icc a 1) :=
    continuousOn_tsum (f := f) (fun i => by unfold f;fun_prop) (dom _ pa) cmp
  have sm (t : ℝ) (ht : t ∈ Set.Icc a 1) : Summable (fun i => f i t) :=
    (dom _ pa).of_norm_bounded (fun i => cmp i t ht)
  have hi : 1 ≤ F a := by
    have l := (sm a ⟨le_rfl,ua⟩).sum_le_tsum (range 2) (fun i _ => (exp_pos _).le)
    rw [sum_range_succ,sum_range_one] at l
    apply le_trans _ l
    have p : ((g 1:ℝ)+2)*a = 1/4 := by unfold a;field_simp
    have t : (g 0:ℝ) ≤ g 1 := by exact_mod_cast mono.monotone (show 0 ≤ 1 by decide)
    nlinarith [add_one_le_exp (-((g 0:ℝ)+2)*a),add_one_le_exp (-((g 1:ℝ)+2)*a)]
  have lo : F 1 ≤ 1 := by
    have lt : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
    have hs := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have b := hs.mul_left (1/2:ℝ)
    have e : (1/2:ℝ)*(1-1/2)⁻¹ = 1 := by norm_num
    rw [e] at b
    apply hasSum_le _ (sm 1 ⟨ua,le_rfl⟩).hasSum b
    intro i
    calc
      f i 1 ≤ exp (-1) * exp (-1)^i := by
        unfold f
        rw [← exp_nat_mul,← exp_add,exp_le_exp]
        have hi : (i:ℝ) ≤ g i := by exact_mod_cast (show i ≤ g i from mono.id_le i)
        linarith
      _ ≤ (1/2:ℝ)*(1/2:ℝ)^i := by gcongr
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' ua cont ⟨lo,hi⟩
  have pt := pa.trans_le ht.1
  refine ⟨t⁻¹,by positivity,?_⟩
  have s : HasSum (fun i => f i t) 1 := eq ▸ (show HasSum (fun i => f i t) (F t) from (sm t ht).hasSum)
  have h := s.mul_right (exp (2*t))
  have z : (fun i => f i t * exp (2*t)) = (fun i => exp (-(g i:ℝ)/t⁻¹)) := by
    funext i
    dsimp [f]
    rw [← exp_add,div_inv_eq_mul]
    ring_nf
  rw [z,one_mul] at h
  simpa only [div_inv_eq_mul] using h

private abbrev Tail (P : ℕ) := {p : ℕ // p.Prime ∧ P ≤ p}

private def witness (n P : ℕ) : Prop := 5 ≤ P ∧ P.Prime ∧
  ∃ S : Finset (Tail P), eulerFactor n (P-2) < ∏ p ∈ S, eulerFactor n p

theorem finite_test (n P : ℕ) (hn : 0 < n) : RoundingFails n P ↔ witness n P := by
  let f := fun p : Tail P => eulerFactor n p
  have low (p : Tail P) : (2:ℝ) ≤ (p.val:ℝ)^(2*n) := by
    have h : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.1.two_le
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have pos (p : Tail P) : 1 ≤ f p := by
    dsimp [f,eulerFactor]
    rw [le_div_iff₀ (by linarith [low p])]
    linarith
  constructor
  · rintro ⟨a,hp,c,hc,lt⟩
    change Tendsto (fun s : Finset (Tail P) => ∏ p ∈ s, f p) atTop (nhds c) at hc
    exact ⟨a,hp,((tendsto_order.mp hc).1 _ lt).exists⟩
  rintro ⟨a,hp,S,hS⟩
  have sm : Summable (fun p : Tail P => f p - 1) := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2*n by omega)).comp_injective
      (show Function.Injective (fun p : Tail P => p.val) from Subtype.val_injective)
    apply (h.mul_left (4:ℝ)).of_norm_bounded
    intro p
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (pos p))]
    change eulerFactor n p - 1 ≤ 4 * (1 / (p.val:ℝ)^(2*n))
    unfold eulerFactor
    have e := low p
    generalize (p.val:ℝ)^(2*n) = z at e ⊢
    have z1 : 0 < z-1 := by linarith
    have z2 : 0 < z := by linarith
    field_simp
    linarith
  have mf : Multipliable f := by
    simpa only [add_comm (1:ℝ),sub_add_cancel] using Real.multipliable_one_add_of_summable sm
  refine ⟨a,hp,∏' p, f p,mf.hasProd,lt_of_lt_of_le hS ?_⟩
  have hc : Tendsto (fun s : Finset (Tail P) => ∏ p ∈ s, f p) atTop (nhds (∏' p, f p)) :=
    mf.hasProd
  apply ge_of_tendsto hc
  filter_upwards [eventually_ge_atTop S] with T ht
  exact prod_le_prod_of_subset_of_one_le ht (fun p _ => zero_le_one.trans (pos p))
    (fun p _ _ => pos p)

def H1 : Prop := ∃ (g : ℕ → ℕ) (K : ℝ), GreedyOffsets g ∧ 0 < K ∧
    HasSum (fun i : ℕ => exp (-(g i : ℝ)/K)) (exp (2/K))

theorem existence : H1 := by
  obtain ⟨g,hg⟩ := offsets
  obtain ⟨K,hK,s⟩ := weight g hg
  exact ⟨g,K,hg,hK,s⟩

def H2 : Prop := ∀ (g : ℕ → ℕ) (K : ℝ), GreedyOffsets g → 0 < K →
  HasSum (fun i : ℕ => exp (-(g i : ℝ)/K)) (exp (2/K)) →
  PrimeTuples → ∀ r : ℝ, r < K → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, (P:ℝ) ≤ 2*n*r → ¬witness n P

def H3 : Prop := ∀ (g : ℕ → ℕ) (K : ℝ), GreedyOffsets g → 0 < K →
  HasSum (fun i : ℕ => exp (-(g i : ℝ)/K)) (exp (2/K)) →
  PrimeTuples → ∀ r : ℝ, K < r → ∃ᶠ n : ℕ in atTop,
    ∃ P : ℕ, (P:ℝ) < 2*n*r ∧ witness n P

def H4 : Prop := ∃ c C : ℝ, c < 83/25 ∧ ∀ n : ℕ, 0 < n →
  ∃ P : ℕ, (P:ℝ) ≤ 2*n*c+C ∧ witness n P

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a217552.main := by
  rintro ⟨g,K,hg,hK,hs⟩ low often ⟨c,C,hc,bd⟩
  let a := fun n => sInf {P : ℕ | witness n P}
  have least (n : ℕ) (hn : 0 < n) : IsLeast {P : ℕ | witness n P} (a n) := by
    obtain ⟨P,_,hp⟩ := bd n hn
    exact ⟨Nat.sInf_mem ⟨P,hp⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨a,g,K,?_,hg,hK,hs,?_,?_⟩
  · intro n hn
    simp only [finite_test n _ hn]
    exact least n hn
  · intro pt
    apply le_antisymm
    · apply (liminf_le_iff (u := scaledFailure a) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)).mpr
      intro y hy
      obtain ⟨r,hr,ry⟩ := EReal.exists_between_coe_real hy
      have freq := often g K hg hK hs pt r (EReal.coe_lt_coe_iff.mp hr)
      apply (freq.and_eventually (eventually_gt_atTop 0)).mono
      rintro n ⟨⟨P,lt,w⟩,hn⟩
      apply lt_trans _ ry
      apply EReal.coe_lt_coe_iff.mpr
      rw [div_lt_iff₀ (by positivity)]
      have h : (a n:ℝ) ≤ P := by exact_mod_cast (show a n ≤ P from (least n hn).2 w)
      nlinarith
    · apply (le_liminf_iff (u := scaledFailure a) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)).mpr
      intro y hy
      obtain ⟨r,yr,hr⟩ := EReal.exists_between_coe_real hy
      filter_upwards [eventually_gt_atTop 0,low g K hg hK hs pt r
        (EReal.coe_lt_coe_iff.mp hr)] with n hn h
      apply yr.trans
      apply EReal.coe_lt_coe_iff.mpr
      rw [lt_div_iff₀ (by positivity)]
      by_contra! bad
      exact h (a n) (by linarith) (least n hn).1
  · intro L lim
    have t : limsup (scaledFailure a) atTop ≤ (c:EReal) := by
      apply (limsup_le_iff (u := scaledFailure a) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)).mpr
      intro y hy
      obtain ⟨r,cr,ry⟩ := EReal.exists_between_coe_real hy
      have d := EReal.coe_lt_coe_iff.mp cr
      obtain ⟨N,hN⟩ := exists_nat_gt (C/(2*(r-c)))
      filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with n hn nn
      obtain ⟨P,hp,w⟩ := bd n hn
      have h : (a n:ℝ) ≤ P := by exact_mod_cast (show a n ≤ P from (least n hn).2 w)
      have p := (div_lt_iff₀ (by linarith : 0 < 2*(r-c))).mp
        (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast nn))
      apply lt_trans _ ry
      apply EReal.coe_lt_coe_iff.mpr
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    rw [lim] at t
    exact (EReal.coe_le_coe_iff.mp t).trans_lt hc

end
end OMA.R_oeis_a217552_R1
