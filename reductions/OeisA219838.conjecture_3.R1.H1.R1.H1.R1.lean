import OMAReductions.R_OeisA219838_conjecture_3_R1_H1_R1
import Mathlib

/-! Prime plus a square along m²+1, with a triangular weight for the
square root. No congruence restriction on the prime or root is needed.
The finite character expansion follows the method of @perturbedmuffin
in OeisA230507.conjecture_1.R2, here for a mixed linear/quadratic sum. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA219838_conjecture_3_R1_H1_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open AddChar

private def primes (m : ℕ) := (Icc 2 (m^2+1)).filter Nat.Prime

private theorem recover {m d p : ℕ} (hm : 2 ≤ m) (hd : d < m)
    (hp : p.Prime) (e : p+d^2=m^2+1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=m ∧ Nat.Prime (4*a*b+1) := by
  have odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h|h
    · have h1 := Nat.pow_le_pow_left (show d+1 ≤ m by omega) 2
      have h2 := Nat.pow_le_pow_left hm 2
      have : d = 0 := by nlinarith
      nlinarith
    · exact h
  have parity (x : ℕ) : x^2%2 = x%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]
  have u := parity m
  have v := parity d
  let a := (m-d)/2
  have em : m = 2*a+d := by unfold a; omega
  refine ⟨a,a+d,by omega,by omega,by omega,?_⟩
  have ep : 4*a*(a+d)+1 = p := by rw [em] at e; nlinarith
  rwa [ep]

private abbrev F (m : ℕ) := ZMod (2*m^2+3)

private def coeff (m : ℕ) (j : F m) : ℂ :=
  (∑ p ∈ primes m, ZMod.stdAddChar ((p : F m)*j)) *
  (∑ d ∈ range m, ((m-d : ℕ) : ℂ) * ZMod.stdAddChar (((d^2 : ℕ) : F m)*j)) *
  ZMod.stdAddChar (-(((m^2+1 : ℕ) : F m)*j))

private def arcs (m : ℕ) : Finset (F m) :=
  univ.filter fun j => ∃ q ∈ Icc 1 ((Nat.log 2 m)^4), ∃ a ∈ range (q+1),
    Int.natAbs (((q*j.val : ℕ) : ℤ) - ((a*(2*m^2+3) : ℕ) : ℤ)) ≤ (Nat.log 2 m)^4

private def scale (m : ℕ) : ℝ := ((Nat.log 2 m : ℝ)+1)^2
private def mass (m : ℕ) : ℝ := (2*(m : ℝ)^2+3) * (m : ℝ)^2
private def major (m : ℕ) := (∑ j ∈ arcs m, coeff m j).re
private def minor (m : ℕ) := (∑ j ∈ (arcs m)ᶜ, coeff m j).re

private theorem vanish (m : ℕ) (hm : 2 ≤ m)
    (no : ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=m ∧ Nat.Prime (4*a*b+1)) :
    ∑ j : F m, coeff m j = 0 := by
  let t := fun p d : ℕ => (((p+d^2 : ℕ) : F m) - ((m^2+1 : ℕ) : F m))
  have ex (j : F m) : coeff m j =
      ∑ p ∈ primes m, ∑ d ∈ range m,
        ((m-d : ℕ) : ℂ) * ZMod.stdAddChar (t p d * j) := by
    unfold coeff
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    dsimp only [t]
    simp only [Nat.cast_add,neg_mul,sub_eq_add_neg,add_mul,map_add_eq_mul]
    ring
  simp only [ex]
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  have ne : t p d ≠ 0 := by
    intro ht
    have bp := (mem_Icc.mp (mem_filter.mp hp).1).2
    have bd := Nat.pow_le_pow_left (mem_range.mp hd).le 2
    have h := congrArg ZMod.val (sub_eq_zero.mp ht)
    rw [ZMod.val_natCast_of_lt (show p+d^2 < 2*m^2+3 by omega),
      ZMod.val_natCast_of_lt (show m^2+1 < 2*m^2+3 by omega)] at h
    exact no (recover hm (mem_range.mp hd) (mem_filter.mp hp).2 h)
  have cancel : ∑ j : F m, ZMod.stdAddChar (t p d * j) = 0 :=
    sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ ne)
  rw [← mul_sum,cancel,mul_zero]

/-- An eventual lower bound for the main term with a logarithmic loss. -/
def H1 : Prop := ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
  2 * mass m ≤ scale m * major m

/-- One-sided cancellation away from the small denominators. -/
def H2 : Prop := ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
  -mass m ≤ scale m * minor m

theorem main : H1 → H2 → OMA.R_OeisA219838_conjecture_3_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨A+B+2,fun m hm => ?_⟩
  have pos : 0 < mass m := by
    have : 0 < m := by omega
    unfold mass
    positivity
  have x := hA m (by omega)
  have y := hB m (by omega)
  by_contra no
  have z := congrArg Complex.re (vanish m (by omega) no)
  have e := congrArg Complex.re (sum_compl_add_sum (s := arcs m) (coeff m))
  rw [Complex.add_re] at e
  change minor m + major m = _ at e
  rw [← e, Complex.zero_re] at z
  have h := congrArg (fun a : ℝ => scale m * a) z
  rw [mul_add,mul_zero] at h
  linarith

end
end OMA.R_OeisA219838_conjecture_3_R1_H1_R1_H1_R1

