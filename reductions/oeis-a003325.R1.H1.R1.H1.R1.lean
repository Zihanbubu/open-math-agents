import OMAReductions.R_oeis_a003325_R1_H1_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a003325_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a003325
open scoped Classical
noncomputable section

/-- Abstract comparison of a partitioned sum with a factored model. -/
private theorem transfer {ι : Type} (s : Finset ι) (d : ι → ℕ) (r : Finset ℕ)
    (h : ∀ k ∈ s, d k ∈ r) (w : ι → ℝ) (A : ℕ → ℝ) (C δ : ℝ)
    (hc : 0 ≤ C) (ha : δ ≤ ∑ q ∈ r, A q)
    (he : (∑ q ∈ r, |(∑ k ∈ s with d k = q, w k) - A q * C|) ≤ δ/2 * C) :
    δ/2 * C ≤ ∑ k ∈ s, w k := by
  have h' : ∀ k ∈ s, d k ∈ r := h
  have e := Finset.abs_sum_le_sum_abs (fun q =>
    (∑ k ∈ s with d k = q, w k) - A q * C) r
  have g := (abs_le.mp (e.trans he)).1
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h', ← Finset.sum_mul] at g
  linarith [mul_le_mul_of_nonneg_right ha hc]

/-- Lower bound for the truncated singular series. Index q means denominator q+1.
These complete sums have no dependence on the box size or the Fourier grid. -/
def H1 : Prop :=
  let A := fun q : ℕ =>
    ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a (q+1)),
      (((∑ x : ZMod (q+1), ZMod.stdAddChar ((a : ZMod (q+1)) * x^3) : ℂ) /
        ((q:ℂ)+1))^3 * ZMod.stdAddChar ((a : ZMod (q+1)) * (-3))).re
  ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j ≥ J, δ ≤ ∑ q ∈ range (j+1), A q

/-- L1 error after grouping by the least eligible denominator.
No disjointness of the rational neighborhoods is required. -/
def H2 : Prop :=
  let A := fun q : ℕ =>
    ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a (q+1)),
      (((∑ x : ZMod (q+1), ZMod.stdAddChar ((a : ZMod (q+1)) * x^3) : ℂ) /
        ((q:ℂ)+1))^3 * ZMod.stdAddChar ((a : ZMod (q+1)) * (-3))).re
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J,
    let B : ℕ := 2^(16*j)
    let M : ℕ := 8*B^3+1
    let T := Icc (-(B:ℤ)) (B:ℤ)
    let central := univ.filter (fun k : ZMod M => min k.val (M-k.val) ≤ 2^j)
    let den := fun k : ZMod M => (Icc 1 (j+1)).filter (fun q : ℕ =>
      let a := (q : ZMod M) * k
      min a.val (M-a.val) ≤ 2^j)
    let arcs := univ.filter (fun k => (den k).Nonempty)
    let idx := fun k => if h : (den k).Nonempty then (den k).min' h - 1 else 0
    let weight := fun k : ZMod M =>
      ((∑ x ∈ T, ZMod.stdAddChar (k * (x : ZMod M)^3))^3 * ZMod.stdAddChar (k * (-3))).re
    (∑ q ∈ range (j+1), |(∑ k ∈ arcs with idx k = q, weight k) -
      A q * (∑ k ∈ central, weight k)|) ≤ ε * (M:ℝ) * j

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a003325_R1_H1_R1.H1 := by
  intro series approx
  let A := fun q : ℕ =>
    ∑ a ∈ (range (q+1)).filter (fun a => Nat.Coprime a (q+1)),
      (((∑ x : ZMod (q+1), ZMod.stdAddChar ((a : ZMod (q+1)) * x^3) : ℂ) /
        ((q:ℂ)+1))^3 * ZMod.stdAddChar ((a : ZMod (q+1)) * (-3))).re
  obtain ⟨δ,hd,L,hL⟩ := series
  obtain ⟨K,hK⟩ := approx (δ/8192) (by positivity)
  refine ⟨δ/2,by positivity,L+K+1,?_⟩
  intro j hj B M T central arcs weight
  let den := fun k : ZMod M => (Icc 1 (j+1)).filter (fun q : ℕ =>
    let a := (q : ZMod M) * k
    min a.val (M-a.val) ≤ 2^j)
  let idx := fun k => if h : (den k).Nonempty then (den k).min' h - 1 else 0
  have maps : ∀ k ∈ arcs, idx k ∈ range (j+1) := by
    intro k hk
    have ex : (den k).Nonempty := (mem_filter.mp hk).2
    have r := mem_Icc.mp (mem_filter.mp (Finset.min'_mem (den k) ex)).1
    unfold idx
    rw [dif_pos ex,mem_range]
    omega
  have lower : (M:ℝ) * (1/4096 * j) ≤ ∑ k ∈ central, weight k :=
    OMA.R_oeis_a003325_R1_H1_R1.central_lower_at j (by omega)
  apply transfer arcs idx (range (j+1)) maps weight A _ δ
    (le_trans (by positivity) lower) (hL j (by omega))
  refine le_trans (hK j (by omega)) ?_
  calc
    δ / 8192 * (M:ℝ) * j = δ/2 * (M * ((1/4096:ℝ) * j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

end
end OMA.R_oeis_a003325_R1_H1_R1_H1_R1

