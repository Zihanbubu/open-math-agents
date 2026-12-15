import OMAReductions.R_OeisA303656_conjecture_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

-- Reduction OeisA303656.conjecture.R1.H2.R2 of step OeisA303656.conjecture.R1.H2
-- Credit: @Zihanbubu
/-! Dirichlet convolution on locally admissible shifts. Separate modes 1 and 11:
-- the first estimate is a modular incidence bound, the second an aggregate
-- discrepancy estimate on the remaining divisors. Neither demands a prime value. -/
namespace OMA.R_OeisA303656_conjecture_R1_H2_R2
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

theorem detect (m : ℕ) (hm : 0 < m)
    (h : (∑ d ∈ m.divisors, (if d%4=1 then (1:ℤ) else if d%4=3 then -1 else 0)) ≠ 0) :
    ∃ x y : ℕ, m=x^2+y^2 := by
  let f : ArithmeticFunction ℤ := ⟨fun d => if d%4=1 then 1 else if d%4=3 then -1 else 0, by decide⟩
  have fm (a b : ℕ) : f (a*b) = f a * f b := by
    change (if (a*b)%4=1 then (1:ℤ) else if (a*b)%4=3 then -1 else 0) =
      (if a%4=1 then (1:ℤ) else if a%4=3 then -1 else 0) *
      (if b%4=1 then (1:ℤ) else if b%4=3 then -1 else 0)
    rw [Nat.mul_mod]
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    have hb := Nat.mod_lt b (by decide : 0 < 4)
    interval_cases a%4 <;> interval_cases b%4 <;> decide
  have hf : f.IsMultiplicative := ⟨rfl, fun {a b} _ => fm a b⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h4
  by_contra hodd
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hodd
  have hf' : (f * ζ : ArithmeticFunction ℤ).IsMultiplicative :=
    hf.mul isMultiplicative_zeta.natCast
  have hz : (f * ζ : ArithmeticFunction ℤ) m = 0 := by
    rw [IsMultiplicative.multiplicative_factorization _ hf' hm.ne']
    unfold Finsupp.prod
    apply Finset.prod_eq_zero (i := p) (by simpa using hp)
    have pp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_def _ pp, hk]
    dsimp only
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow pp]
    have fp : f p = -1 := by
      change (if p%4=1 then (1:ℤ) else if p%4=3 then -1 else 0) = -1
      simp [h4]
    clear hk
    induction k with
    | zero => simp [Finset.sum_range_succ, fp, show f 1 = 1 from rfl]
    | succ k ih =>
      rw [show 2*k.succ+1+1 = 2*k+1+1+1+1 by omega, sum_range_succ, sum_range_succ, ih, pow_succ p (2*k+1+1), fm, fp]
      ring
  rw [coe_mul_zeta_apply] at hz
  exact h hz

def H1 : Prop := ∀ n : ℕ, 500 < n →
  let R (z : ℕ × ℕ) := n - (3^z.1 + 5^z.2)
  let S := ((range (Nat.log 3 n + 1)) ×ˢ (range (Nat.log 5 n + 1))).filter fun z =>
    0 < R z ∧ Even (padicValNat 3 (R z)) ∧ (R z / 2^padicValNat 2 (R z)) % 4 = 1
  2 * (S.filter fun z => 11 ∣ R z).card ≤ S.card

def H2 : Prop := ∀ n : ℕ, 500 < n →
  let R (z : ℕ × ℕ) := n - (3^z.1 + 5^z.2)
  let S := ((range (Nat.log 3 n + 1)) ×ˢ (range (Nat.log 5 n + 1))).filter fun z =>
    0 < R z ∧ Even (padicValNat 3 (R z)) ∧ (R z / 2^padicValNat 2 (R z)) % 4 = 1
  0 < (S.card : ℤ) + 2 * ∑ z ∈ S, ∑ d ∈ (R z).divisors,
    (if d=1 ∨ d=11 then (0:ℤ) else if d%4=1 then 1 else if d%4=3 then -1 else 0)

theorem main : H1 → H2 → OMA.R_OeisA303656_conjecture_R1.H2 := by
  intro h1 h2 n hn
  let R (z : ℕ × ℕ) := n - (3^z.1 + 5^z.2)
  let S := ((range (Nat.log 3 n + 1)) ×ˢ (range (Nat.log 5 n + 1))).filter fun z =>
    0 < R z ∧ Even (padicValNat 3 (R z)) ∧ (R z / 2^padicValNat 2 (R z)) % 4 = 1
  have a : 2 * (S.filter fun z => 11 ∣ R z).card ≤ S.card := h1 n hn
  let F (d : ℕ) : ℤ := if d%4=1 then 1 else if d%4=3 then -1 else 0
  let G (d : ℕ) : ℤ := if d=1 ∨ d=11 then 0 else F d
  have b : 0 < (S.card : ℤ) + 2 * ∑ z ∈ S, ∑ d ∈ (R z).divisors, G d := h2 n hn
  by_contra no
  have aux (z : ℕ × ℕ) (hz : z ∈ S) :
      (∑ d ∈ (R z).divisors, G d) = (if 11 ∣ R z then (1:ℤ) else 0) - 1 := by
    have pos : 0 < R z := (mem_filter.mp hz).2.1
    have van : (∑ d ∈ (R z).divisors, F d) = 0 := by
      by_contra h
      obtain ⟨x,y,hxy⟩ := detect (R z) pos h
      apply no
      refine ⟨x,y,z.1,z.2,?_⟩
      unfold R at hxy pos
      omega
    have idg (d : ℕ) : G d = F d + (if 11 = d then 1 else 0) - (if 1 = d then 1 else 0) := by
      by_cases h : d=1
      · subst d; norm_num [G,F]
      by_cases k : d=11
      · subst d; norm_num [G,F]
      simp [G,h,k,Ne.symm h,Ne.symm k]
    simp_rw [idg]
    rw [sum_sub_distrib, sum_add_distrib, van]
    simp [Nat.mem_divisors, pos.ne']
  rw [sum_congr rfl aux, sum_sub_distrib, ← sum_filter] at b
  simp only [sum_const, nsmul_eq_mul, mul_one] at b
  omega

end OMA.R_OeisA303656_conjecture_R1_H2_R2
