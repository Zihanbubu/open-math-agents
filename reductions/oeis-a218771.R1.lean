import OMAStatements.S_oeis_a218771
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a218771_R1
open Finset OMA.S_oeis_a218771
open scoped Classical
noncomputable section

private theorem separate {u : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w u)
    (A B : Finset ℕ) (ha : A ⊆ range u) (hb : B ⊆ range u)
    (no : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) :
    (∑ t ∈ range u, (∑ a ∈ A, (w^a)^t) * (∑ b ∈ B, (w^(u-b))^t)) = 0 := by
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a aa
  rw [sum_comm]
  apply sum_eq_zero
  intro b bb
  have al := mem_range.mp (ha aa)
  have bl := mem_range.mp (hb bb)
  have ne : w^(a+(u-b)) ≠ 1 := by
    intro e
    obtain ⟨r,hr⟩ := (hw.pow_eq_one_iff_dvd _).mp e
    have : r < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left u h
      omega
    have := no a aa b bb
    interval_cases r <;> simp at hr <;> omega
  simp_rw [← mul_pow,← pow_add]
  apply (mul_eq_zero.mp (show (∑ t ∈ range u, (w^(a+(u-b)))^t) *
      (w^(a+(u-b)) - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr ne)
  rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow, sub_self]

def H1 : Prop := ∀ L : ℕ, ∃ u : ℕ, L < u ∧ 30 ∣ u ∧
  let A := (range u).filter fun v => (u-v).Prime ∧ (u+v).Prime
  let B := (range u).filter fun v => (5*u^2-v^2).Prime
  (u : ℝ)^2 < (Nat.log 2 u : ℝ)^4 * ((A.card : ℝ) * B.card)

def H2 : Prop := ∃ L : ℕ, ∀ u : ℕ, L < u → 30 ∣ u →
  let A := (range u).filter fun v => (u-v).Prime ∧ (u+v).Prime
  let B := (range u).filter fun v => (5*u^2-v^2).Prime
  let w := Complex.exp (2 * Real.pi * Complex.I / (u : ℂ));
  -((u : ℝ)^2) ≤ (Nat.log 2 u : ℝ)^4 *
    (∑ t ∈ (range u).erase 0, (∑ a ∈ A, (w^a)^t) * (∑ b ∈ B, (w^(u-b))^t)).re

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218771.main := by
  intro support corr
  obtain ⟨L,corr⟩ := corr
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨u,lu,d,big⟩ := support (L+M)
  specialize corr u (by omega) d
  let A := (range u).filter fun v => (u-v).Prime ∧ (u+v).Prime
  let B := (range u).filter fun v => (5*u^2-v^2).Prime
  let w := Complex.exp (2 * Real.pi * Complex.I / (u : ℂ))
  have hu : 0 < u := by omega
  have hw : IsPrimitiveRoot w u := Complex.isPrimitiveRoot_exp _ hu.ne'
  have ex : ∃ v ∈ A, v ∈ B := by
    by_contra! no
    have e := separate hw A B (filter_subset _ _) (filter_subset _ _)
      (fun a aa b bb eq => no a aa (eq.symm ▸ bb))
    rw [← add_sum_erase _ _ (mem_range.mpr hu)] at e
    have e' := congrArg Complex.re e
    simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one,Complex.add_re,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.zero_re] at e'
    change (u : ℝ)^2 < (Nat.log 2 u : ℝ)^4 * ((A.card : ℝ) * B.card) at big
    rw [add_eq_zero_iff_neg_eq] at e'
    change -((u : ℝ)^2) ≤ (Nat.log 2 u : ℝ)^4 * (∑ t ∈ (range u).erase 0,
      (∑ a ∈ A, (w^a)^t) * (∑ b ∈ B, (w^(u-b))^t)).re at corr
    rw [← e',mul_neg] at corr
    linarith
  obtain ⟨v,ha,hb⟩ := ex
  obtain ⟨lt,hp,hq⟩ := mem_filter.mp ha
  have h := mem_range.mp lt
  have id : 5*u^2-v^2 = (u-v)^2 + 3*(u-v)*(u+v) + (u+v)^2 := by
    have e : u = (u-v)+v := by omega
    apply Nat.sub_eq_of_eq_add
    generalize u-v = k at e ⊢
    rw [e]
    ring
  refine ⟨5*u^2-v^2,⟨(mem_filter.mp hb).2,u-v,u+v,hp,hq,id⟩,?_⟩
  rw [id]
  nlinarith

end
end OMA.R_oeis_a218771_R1
