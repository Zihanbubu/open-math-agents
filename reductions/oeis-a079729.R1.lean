import OMAStatements.S_oeis_a079729
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a079729_R1
open Finset OMA.S_oeis_a079729
open scoped Classical
noncomputable section

open Filter

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m ≥ M,
    |(∑ i ∈ range m, (a (3*i+3) : ℝ)) - ∑ i ∈ range m, (a (3*i+4) : ℝ)| ≤ ε * m

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m ≥ M,
    |(∑ i ∈ range m, (a (3*i+4) : ℝ)) - ∑ i ∈ range m, (a (3*i+5) : ℝ)| ≤ ε * m

lemma shape (m : ℕ) :
    m+3 ≤ (build m).length ∧ ∀ x ∈ build m, 1 ≤ x ∧ x ≤ 3 := by
  induction m with
  | zero => simp [build]
  | succ m ih =>
    have h := ih.1
    have hi : m+2 < (build m).length := by omega
    have hj := ih.2 _ (List.getElem_mem hi)
    rw [build, List.getD_eq_getElem _ _ hi]
    constructor
    · simp only [List.length_append, List.length_replicate]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hl|hr
      · exact ih.2 x hl
      · have := (List.mem_replicate.mp hr).2
        omega

lemma stable (m i : ℕ) (hi : i < (build m).length) :
    a (i+1) = (build m).getD i 0 := by
  have grow : ∀ (n k : ℕ), i < (build n).length →
      (build (n+k)).getD i 0 = (build n).getD i 0 := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hn
      have mono : Monotone (fun t => (build t).length) := by
        refine monotone_nat_of_le_succ ?_
        intro t
        simp [build]
      have hlt := lt_of_lt_of_le hn (mono (Nat.le_add_right n k))
      rw [← Nat.add_assoc, build, List.getD_append _ _ _ _ hlt, ih hn]
  simp only [a, Nat.add_sub_cancel]
  rcases le_total m (i+1) with h|h
  · simpa [Nat.add_sub_of_le h] using grow m (i+1-m) hi
  · have h' : i < (build (i+1)).length := by have := (shape (i+1)).1; omega
    simpa [Nat.add_sub_of_le h] using (grow (i+1) (m-(i+1)) h').symm

lemma extend (m : ℕ) :
    build (m+1) = build m ++ List.replicate (a (m+3)) ((m+2)%3+1) := by
  rw [build, ← stable m (m+2) (by have := (shape m).1; omega)]

lemma triple (m : ℕ) :
    build (3*(m+1)) = build (3*m) ++ List.replicate (a (3*m+3)) 3 ++
      List.replicate (a (3*m+4)) 1 ++ List.replicate (a (3*m+5)) 2 := by
  rw [show 3*(m+1) = 3*m+1+1+1 by omega, extend, extend, extend,
    show (3*m+1+1+2)%3+1=2 by omega, show (3*m+1+2)%3+1=1 by omega,
    show (3*m+2)%3+1=3 by omega]

lemma tally (a : ℕ → ℕ) (v : ℕ) (w : List ℕ)
    (h : ∀ i < w.length, a (i+1) = w.getD i 0) :
    ((Icc 1 w.length).filter (fun i => a i = v)).card = w.count v := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have hx : a (l.length + 1) = x := by
      rw [h l.length (by simp), List.getD_eq_getElem _ _ (by simp)]
      simp
    have hl := ih (fun i hi => by
      rw [h i (by simp; omega), List.getD_append _ _ _ _ hi])
    have he : Icc 1 (l.length + 1) = insert (l.length+1) (Icc 1 l.length) := by
      ext i
      simp
      omega
    simp only [List.length_append, List.length_singleton, he, filter_insert,
      List.count_append, List.count_singleton, hx]
    by_cases h1 : x = v
    · simp [h1, hl]
    · simp [h1, hl]

lemma interpolate (L C : ℕ → ℕ) (h : ∀ m, m ≤ L m ∧ L (m+1) ≤ L m + 9)
    (hc : ∀ x y, x ≤ y → C x ≤ C y ∧ C y ≤ C x + (y-x))
    (hl : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m ≥ M, |3 * (C (L m) : ℝ) - L m| ≤ 5 + ε * m) :
    Tendsto (fun n => (C n : ℝ) / n) atTop (nhds (1/3 : ℝ)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨M,hM⟩ := hl ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (41/ε)
  filter_upwards [eventually_ge_atTop (L M + K + 1)] with n hn
  have he : ∃ j, n < L (M + (j+1)) := ⟨n, by have := (h (M + (n+1))).1; omega⟩
  let m := M + Nat.find he
  have hgt : n < L (m+1) := by simpa [m, Nat.add_assoc] using Nat.find_spec he
  have hle : L m ≤ n := by
    by_cases hz : Nat.find he = 0
    · simp only [m, hz, Nat.add_zero]; omega
    · have ht := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
      rw [Nat.sub_add_cancel (by omega)] at ht
      exact not_lt.mp ht
  have hm : (m : ℝ) ≤ n := by exact_mod_cast (h m).1.trans hle
  have hsc := mul_le_mul_of_nonneg_left hm hε.le
  have hlarge : 41 < ε * n := by
    rw [mul_comm]
    apply (div_lt_iff₀ hε).mp
    exact hK.trans_le (by exact_mod_cast (show K ≤ n by omega))
  have hb : (n : ℝ) ≤ L m + 9 := by exact_mod_cast (show n ≤ L m + 9 by have := (h m).2; omega)
  have ha : (L m : ℝ) ≤ n := by exact_mod_cast hle
  have hf : (C (L m) : ℝ) ≤ C n := by exact_mod_cast (hc _ _ hle).1
  have hg : (C n : ℝ) ≤ C (L m) + 9 := by
    exact_mod_cast (show C n ≤ C (L m) + 9 by have := (hc _ _ hle).2; have := (h m).2; omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hu,hv⟩ := abs_le.mp (hM m (by unfold m; omega))
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hn', div_lt_iff₀ hn']
  constructor <;> linarith

lemma totals (m : ℕ) :
    ((build (3*m)).length : ℝ) = 3 +
      (∑ i ∈ range m, (a (3*i+3) : ℝ)) +
      (∑ i ∈ range m, (a (3*i+4) : ℝ)) +
      (∑ i ∈ range m, (a (3*i+5) : ℝ)) ∧
    ((build (3*m)).count 1 : ℝ) = 1 + ∑ i ∈ range m, (a (3*i+4) : ℝ) ∧
    ((build (3*m)).count 2 : ℝ) = 2 + ∑ i ∈ range m, (a (3*i+5) : ℝ) ∧
    ((build (3*m)).count 3 : ℝ) = ∑ i ∈ range m, (a (3*i+3) : ℝ) := by
  induction m with
  | zero => norm_num [build, List.count_cons]
  | succ m ih =>
    simp only [triple, List.length_append, List.length_replicate, List.count_append,
      List.count_replicate, sum_range_succ, Nat.cast_add, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    norm_num
    all_goals repeat' apply And.intro
    all_goals first | trivial | ring

lemma slow (a : ℕ → ℕ) (v x y : ℕ) (h : x ≤ y) :
    ((Icc 1 x).filter (fun i => a i = v)).card ≤ ((Icc 1 y).filter (fun i => a i = v)).card ∧
    ((Icc 1 y).filter (fun i => a i = v)).card ≤ ((Icc 1 x).filter (fun i => a i = v)).card + (y-x) := by
  constructor
  · exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))
  · have hall : (Icc 1 y).filter (fun i => a i = v) ⊆
        ((Icc 1 x).filter fun i => a i = v) ∪ Ioc x y := by
      intro i hi
      simp only [mem_filter, mem_Icc, mem_union, mem_Ioc] at *
      rcases le_or_gt i x with hl|hr
      · exact Or.inl ⟨⟨hi.1.1, hl⟩, hi.2⟩
      · exact Or.inr ⟨hr,hi.1.2⟩
    exact (card_le_card hall).trans (by simpa using card_union_le ((Icc 1 x).filter fun i => a i = v) (Ioc x y))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079729.main := by
  intro h₁ h₂ v hv
  apply interpolate (fun m => (build (3*m)).length)
  · intro m
    have bound (j : ℕ) : a (j+1) ≤ 3 := by
      have hj : j < (build (j+1)).length := by have := (shape (j+1)).1; omega
      simp only [a, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj]
      exact ((shape (j+1)).2 _ (List.getElem_mem hj)).2
    have h := (shape (3*m)).1
    have h₃ := bound (3*m+2)
    have h₄ := bound (3*m+3)
    have h₅ := bound (3*m+4)
    change a (3*m+3) ≤ 3 at h₃
    change a (3*m+4) ≤ 3 at h₄
    change a (3*m+5) ≤ 3 at h₅
    simp only [triple, List.length_append, List.length_replicate]
    omega
  · exact slow a v
  · intro ε he
    obtain ⟨m₁,hm₁⟩ := h₁ (ε/3) (by positivity)
    obtain ⟨m₂,hm₂⟩ := h₂ (ε/3) (by positivity)
    refine ⟨max m₁ m₂, ?_⟩
    intro m hm
    rw [tally a v _ (stable (3*m))]
    obtain ⟨ha,hb⟩ := abs_le.mp (hm₁ m (by omega))
    obtain ⟨hc,hd⟩ := abs_le.mp (hm₂ m (by omega))
    obtain ⟨hx,hy,hz,hw⟩ := totals m
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> apply abs_le.mpr <;> constructor <;> linarith

end
end OMA.R_oeis_a079729_R1
