import OMAReductions.R_OeisA232194_conjecture_1_R1_H2_R1
import Mathlib

/-! A weighted binary Goldbach equation, without an extra congruence
restriction on either prime. Oddness restores the missing factor of two.
The frequency split uses the finite circle method as in @perturbedmuffin's
OeisA230507.conjecture_1.R2, now with two distinct dilations. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA232194_conjecture_1_R1_H2_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

open AddChar

private def leftP (n : ℕ) := (Ioc n (n^2)).filter Nat.Prime
private def rightP (n : ℕ) := (Ioc 2 (n^2)).filter Nat.Prime

private theorem recover {n p q : ℕ} (hn : 1500 < n)
    (hp : p ∈ leftP n) (hq : q ∈ rightP n)
    (eq : (n+1)*p + (n-1)*q = n^3+n) : 0 < OeisA232194.a n := by
  obtain ⟨i,pp⟩ := mem_filter.mp hp
  obtain ⟨j,qp⟩ := mem_filter.mp hq
  obtain ⟨np,pb⟩ := mem_Ioc.mp i
  obtain ⟨q2,qb⟩ := mem_Ioc.mp j
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le np.le
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le qb
  have eq' : (n+1)*p + n*q = n^3+n+q := by
    have h : n*q = (n-1)*q + q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega
  have rel : n*a + a + b = n*b := by
    nlinarith only [eq',ha,hb,congrArg (n * ·) ha,congrArg (n * ·) hb]
  have lt : a < b := by
    by_contra! no
    have := Nat.mul_le_mul_left n no
    omega
  have parity : n^2 % 2 = n % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one n with u|u <;> rw [u]
  have op := pp.eq_two_or_odd
  have oq := qp.eq_two_or_odd
  let x := (b-a)/2
  have twice : b = a + 2*x := by unfold x; omega
  have ex : n*x = a+x := by nlinarith only [rel,twice,congrArg (n * ·) twice]
  have xl : 1 ≤ x := by omega
  have xu : x < n := by
    by_contra! no
    have := Nat.mul_le_mul_left n no
    nlinarith only [this,twice,ex,hb,q2]
  have pform : n*x+(n-x) = p := by omega
  have qform : n*(n-x)-x = q := by
    have z : n*(n-x)+n*x = n^2 := by rw [← mul_add,Nat.sub_add_cancel xu.le,sq]
    omega
  unfold OeisA232194.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,mem_Ico.mpr ⟨xl,xu⟩,?_⟩
  simp [pform,qform,pp,qp]

private abbrev F (n : ℕ) := ZMod (2*n^3+1)

private def coeff (n : ℕ) (j : F n) : ℂ :=
  (∑ p ∈ leftP n, ZMod.stdAddChar ((((n+1)*p : ℕ) : F n)*j)) *
  (∑ q ∈ rightP n, ZMod.stdAddChar ((((n-1)*q : ℕ) : F n)*j)) *
  ZMod.stdAddChar (-(((n^3+n : ℕ) : F n)*j))

private def arcs (n : ℕ) : Finset (F n) :=
  univ.filter fun j => ∃ d ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (d+1),
    ((d * j.val : ℕ) : ℤ) - ((a * (2*n^3+1) : ℕ) : ℤ) ∈
      Set.Icc (-(Nat.log 2 n : ℤ)) (Nat.log 2 n : ℤ)

private def major (n : ℕ) := (∑ j ∈ arcs n, coeff n j).re
private def minor (n : ℕ) := (∑ j ∈ (arcs n)ᶜ, coeff n j).re

private theorem vanish (n : ℕ) (hn : 1500 < n) (hz : ¬ 0 < OeisA232194.a n) :
    ∑ j : F n, coeff n j = 0 := by
  let t := fun p q : ℕ => (((n+1)*p + (n-1)*q : ℕ) : F n) - ((n^3+n : ℕ) : F n)
  have expand (j : F n) : coeff n j =
      ∑ p ∈ leftP n, ∑ q ∈ rightP n, ZMod.stdAddChar (t p q * j) := by
    unfold coeff
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun q _ => ?_
    dsimp only [t]
    simp only [Nat.cast_add,neg_mul,sub_eq_add_neg,add_mul,map_add_eq_mul]
  simp only [expand]
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [sum_comm]
  refine sum_eq_zero fun q hq => ?_
  have ne : t p q ≠ 0 := by
    intro ht
    have bp := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have bq := (mem_Ioc.mp (mem_filter.mp hq).1).2
    have low : (n+1)*p + (n-1)*q < 2*n^3+1 := by
      have z : (n+1)+(n-1) = 2*n := by omega
      calc
        _ ≤ (n+1)*n^2+(n-1)*n^2 := Nat.add_le_add
          (Nat.mul_le_mul_left _ bp) (Nat.mul_le_mul_left _ bq)
        _ < _ := by rw [← add_mul,z]; nlinarith
    have high : n^3+n < 2*n^3+1 := by
      have := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)
      rw [pow_one] at this
      omega
    have h := congrArg ZMod.val (sub_eq_zero.mp ht)
    rw [ZMod.val_natCast_of_lt low,ZMod.val_natCast_of_lt high] at h
    exact hz (recover hn hp hq h)
  exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ ne)

/-- The contribution near rationals of small denominator is positive. -/
def H1 : Prop := ∀ n : ℕ, 1500 < n → 0 < major n

/-- Uniform one-sided cancellation bound on the complementary frequencies. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, 1500 < n →
    -(C : ℝ) * major n ≤ ((C : ℝ)+1) * minor n

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_1_R1_H2_R1.H2 := by
  rintro good ⟨C,bound⟩ n _ hn
  have pos := good n hn
  have estimate := bound n hn
  by_contra h
  have z := congrArg Complex.re (vanish n hn h)
  have split := congrArg Complex.re (sum_compl_add_sum (s := arcs n) (coeff n))
  rw [Complex.add_re] at split
  change minor n + major n = _ at split
  rw [← split, Complex.zero_re] at z
  nlinarith [congrArg (fun a : ℝ => (C : ℝ)*a) z]

end
end OMA.R_OeisA232194_conjecture_1_R1_H2_R1_H2_R1

