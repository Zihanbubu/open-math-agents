import OMAReductions.R_OeisA167604_conjecture_R1

-- Reduction OeisA167604.conjecture.R1.H2.R2 of step OeisA167604.conjecture.R1.H2
-- Credit: @Zihanbubu

/-!
Harmonic excess instead of a relative-density gap (root board #766751).
The obstruction calculation adapts @Alewawa's R1 on this step, cf. #982445.
H1 counts distinct selected primes, with no fixed proportional margin.
H2 concerns ordinary primes only: Mertens in reduced progressions at
a fixed odd prime, with the possible singleton p itself charged to C.
The nonsquare premise removes characteristic two.
-/
/-!
Harmonic excess instead of a relative-density gap (root board #766751).
The obstruction calculation adapts @Alewawa's R1 on this step, cf. #982445.
H1 counts distinct selected primes, with no fixed proportional margin.
H2 concerns ordinary primes only: Mertens in reduced progressions at
a fixed odd prime, with the possible singleton p itself charged to C.
The nonsquare premise removes characteristic two.
-/
namespace OMA.R_OeisA167604_conjecture_R1_H2_R2
open OeisA167604 Finset

def H1 : Prop :=
  ∀ D : ℝ, ∃ X : ℕ, ∃ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≤ X ∧ ∃ i, a (i+1) = q) ∧
    (∑ q ∈ (range (X+1)).filter Nat.Prime, (q : ℝ)⁻¹) + D <
      2 * ∑ q ∈ S, (q : ℝ)⁻¹

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ z : ZMod p, ¬ IsSquare z) →
    ∃ C : ℝ, ∀ X : ℕ, ∀ T : Finset ℕ,
      (∀ q ∈ T, q.Prime ∧ q ≤ X ∧ IsSquare (q : ZMod p)) →
      2 * (∑ q ∈ T, (q : ℝ)⁻¹) ≤
        (∑ q ∈ (range (X+1)).filter Nat.Prime, (q : ℝ)⁻¹) + C

theorem escape (h : H1) (bound : H2) (p : ℕ) (hp : p.Prime)
    (nz : ∃ z : ZMod p, ¬ IsSquare z) (b : ℕ) :
    ∃ j ≥ b, ¬ IsSquare (a (j+1) : ZMod p) := by
  classical
  let U := (range b).image (fun i => a (i+1))
  let w := fun q : ℕ => (q : ℝ)⁻¹
  obtain ⟨C,bc⟩ := bound p hp nz
  obtain ⟨X,S,hS,large⟩ := h (C + 2 * ∑ q ∈ U, w q)
  by_contra! trapped
  have small := bc X (S.filter (fun q => q ∉ U)) (by
    intro q hq
    obtain ⟨mem,out⟩ := mem_filter.mp hq
    obtain ⟨prime,le,i,rfl⟩ := hS q mem
    exact ⟨prime,le,trapped i (le_of_not_gt (fun hi =>
      out (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)))⟩)
  have low : ∑ q ∈ S.filter (fun q => q ∈ U), w q ≤ ∑ q ∈ U, w q := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun q hq => (mem_filter.mp hq).2
    · intro q _ _
      dsimp [w]
      positivity
  have part := sum_filter_add_sum_filter_not S (fun q => q ∈ U) w
  dsimp [w] at part low large
  linarith

theorem main : H1 → H2 → OMA.R_OeisA167604_conjecture_R1.H2 := by
  intro h bound p hp b
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra lack
  have nonsq (n : ℕ) (hn : b ≤ n) : ¬ IsSquare (-(product n : ZMod p)) := by
    rintro ⟨r,hr⟩
    apply lack
    refine ⟨n,hn,r.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    rw [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, pow_two, ← hr]
    exact neg_add_cancel _
  obtain ⟨j,hj,notSq⟩ := escape h bound p hp ⟨_,nonsq b le_rfl⟩ b
  have eq : (product (j+1) : ZMod p) =
      (product j : ZMod p) * (a (j+1) : ZMod p) := by
    change ((product j * a (j+1) : ℕ) : ZMod p) = _
    rw [Nat.cast_mul]
  have hn := quadraticChar_neg_one_iff_not_isSquare.mpr (nonsq (j+1) (by omega))
  rw [eq, ← neg_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr (nonsq j hj),
    quadraticChar_neg_one_iff_not_isSquare.mpr notSq] at hn
  norm_num at hn

end OMA.R_OeisA167604_conjecture_R1_H2_R2
