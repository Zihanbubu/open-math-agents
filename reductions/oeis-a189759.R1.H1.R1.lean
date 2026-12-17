import OMAReductions.R_oeis_a189759_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a189759_R1_H1_R1
open Finset OMA.S_oeis_a189759
open scoped Classical
noncomputable section

/- Fix only p=2. The target plus four is (q+2)(r+2).
   Split the bilinear transform around multiples of 1/30.
   Orthogonality is as in my work on OeisA218656.conjecture_3. -/
open AddChar
private abbrev M (x : ℕ) := 30*(2*x+3)^2
private instance (x : ℕ) : NeZero (M x) := ⟨by unfold M; positivity⟩
private abbrev F (x : ℕ) := ZMod (M x)
private def window (x : ℕ) := (Icc x (2*x)).filter Nat.Prime
private def out (x : ℕ) := (range (M x - 4)).filter Nat.Prime
private def coeff (x : ℕ) (j : F x) : ℂ :=
  (∑ q ∈ window x, ∑ r ∈ window x,
    ZMod.stdAddChar ((((q+2)*(r+2) : ℕ) : F x)*j)) *
  (∑ s ∈ out x, ZMod.stdAddChar (-(((s+4 : ℕ) : F x)*j)))
private def near (x : ℕ) (j : F x) :=
  (30*j).val ≤ x ∨ M x ≤ (30*j).val + x
private def scale (x : ℕ) := (x : ℝ)^4 / (Real.log x)^3

private lemma vanish (x b : ℕ) (hb : b < x) (h : ∀ t ∈ terms, t ≤ b) :
    ∑ j : F x, coeff x j = 0 := by
  let t := fun q r s : ℕ => (((q+2)*(r+2) : ℕ) : F x) - ((s+4 : ℕ) : F x)
  have ex (j : F x) : coeff x j = ∑ q ∈ window x, ∑ r ∈ window x, ∑ s ∈ out x,
      ZMod.stdAddChar (t q r s * j) := by
    simp only [coeff, sum_mul]
    simp only [mul_sum, t, sub_eq_add_neg, add_mul, neg_mul, map_add_eq_mul]
  simp only [ex]
  rw [sum_comm]
  refine sum_eq_zero fun q hq => ?_
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  rw [sum_comm]
  refine sum_eq_zero fun s hs => ?_
  refine sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ (show t q r s ≠ 0 from ?_))
  intro eq
  obtain ⟨iq,pq⟩ := mem_filter.mp hq
  obtain ⟨ir,pr⟩ := mem_filter.mp hr
  obtain ⟨is,ps⟩ := mem_filter.mp hs
  obtain ⟨ql,qu⟩ := mem_Icc.mp iq
  obtain ⟨rl,ru⟩ := mem_Icc.mp ir
  have h1 : (q+2)*(r+2) < M x := by
    have := Nat.mul_le_mul (Nat.add_le_add_right qu 2) (Nat.add_le_add_right ru 2)
    unfold M
    nlinarith
  have h2 : s+4 < M x := by have := mem_range.mp is; omega
  have he := (ZMod.natCast_eq_natCast_iff' _ _ (M x)).mp (sub_eq_zero.mp eq)
  rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at he
  have ht : 2*q*r ∈ terms :=
    ⟨2,q,r,Nat.prime_two,pq,pr,rfl,by rw [show 2*q+2*r+q*r = s by nlinarith]; exact ps⟩
  have := h _ ht
  nlinarith

def H1 : Prop := ∃ B : ℕ, ∀ x > B,
  scale x < (∑ j ∈ univ.filter (near x), coeff x j).re

def H2 : Prop := ∃ B : ℕ, ∀ x > B,
  -(scale x) ≤ (∑ j ∈ univ.filter (fun j => ¬ near x j), coeff x j).re

theorem main : H1 → H2 → OMA.R_oeis_a189759_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  by_contra! h
  let x := b+A+B+1
  have hz := vanish x b (by unfold x; omega) h
  rw [← sum_filter_add_sum_filter_not _ (near x)] at hz
  have eq := congrArg Complex.re hz
  rw [Complex.add_re, Complex.zero_re] at eq
  linarith only [eq,hA x (by unfold x;omega),hB x (by unfold x;omega)]

end
end OMA.R_oeis_a189759_R1_H1_R1

