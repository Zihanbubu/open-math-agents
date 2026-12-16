import OMAReductions.R_OeisA218585_conjecture_2_R1
import Mathlib

/-! For @eltociear's open tail, complete the square and restrict the
prime to a short interval. There is no need to impose parity on the
square variable. The offset makes modulus n^2+1 sufficient.
Use finite major arcs (cf. @perturbedmuffin, OeisA230507.conjecture_1.R2).
The shared scale includes a local correction for primes dividing n:
at a split prime the number of forbidden classes drops from two to one,
at an inert prime it rises from zero to one. Neither bound refers
to the other sum. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA218585_conjecture_2_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

open AddChar
private abbrev F (n : ℕ) := ZMod (n^2+1)
private def P (n : ℕ) := (range (n^2+1)).filter fun p => p.Prime ∧ 3*n^2 < 4*p
private def T (n : ℕ) := (range n).filter fun t => n < 3*t
private def off (n p : ℕ) := 4*p-3*n^2

private def coeff (n : ℕ) (j : F n) : ℂ :=
  (∑ p ∈ P n, ZMod.stdAddChar ((off n p : F n)*j)) *
  (∑ t ∈ T n, ZMod.stdAddChar (-(((t^2 : ℕ) : F n)*j)))

private def radius (n : ℕ) := (Nat.log 2 n)^2

private def arcs (n : ℕ) : Finset (F n) :=
  univ.filter fun j => ∃ d ∈ Icc 1 (radius n), ∃ a ∈ range (d+1),
    ((d * j.val : ℕ) : ℤ) - ((a * (n^2+1) : ℕ) : ℤ) ∈
      Set.Icc (-(radius n : ℤ)) (radius n : ℤ)

private def scale (n : ℕ) : ℝ :=
  (n : ℝ)^3 / (10 * (Nat.log 2 n : ℝ)) *
    ∏ p ∈ n.primeFactors,
      if p % 3 = 1 then ((p : ℝ)-1)/(p-2)
      else if p % 3 = 2 then ((p : ℝ)-1)/p else 1

private def major (n : ℕ) := (∑ j ∈ arcs n, coeff n j).re
private def minor (n : ℕ) := (∑ j ∈ (arcs n)ᶜ, coeff n j).re

private def Good (n : ℕ) : Prop :=
  ∃ x : ℕ, 0 < x ∧ 3*x < n ∧ Nat.Prime (n*x+(n-x)^2)

private theorem decode {n p t : ℕ} (hp : p ∈ P n) (ht : t ∈ T n)
    (he : (off n p : F n) = ((t^2 : ℕ) : F n)) : Good n := by
  obtain ⟨pr,prime,lo⟩ := mem_filter.mp hp
  obtain ⟨tr,tl⟩ := mem_filter.mp ht
  have tp := mem_range.mp tr
  have pp := mem_range.mp pr
  have pb : off n p < n^2+1 := by unfold off; omega
  have tb : t^2 < n^2+1 := by nlinarith
  have eq := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt pb,ZMod.val_natCast_of_lt tb,off] at eq
  have e : 4*p = t^2 + 3*n^2 := by omega
  have sqmod (m : ℕ) : m^2 % 2 = m % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one m with h|h <;> rw [h]
  have a := sqmod n
  have b := sqmod t
  let x := (n-t)/2
  have hx : n = t + 2*x := by unfold x; omega
  refine ⟨x,by omega,by omega,?_⟩
  have f : n*x + (n-x)^2 = p := by
    rw [hx] at e ⊢
    rw [show t+2*x-x=t+x by omega]
    nlinarith only [e]
  exact f.symm ▸ prime

private theorem vanish (n : ℕ) (h : ¬ Good n) :
    ∑ j : F n, coeff n j = 0 := by
  let z := fun p t : ℕ => (off n p : F n) - ((t^2 : ℕ) : F n)
  have ex (j : F n) : coeff n j =
      ∑ p ∈ P n, ∑ t ∈ T n, ZMod.stdAddChar (z p t * j) := by
    unfold coeff
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [z,neg_mul,sub_eq_add_neg,add_mul,map_add_eq_mul]
  simp only [ex]
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [sum_comm]
  refine sum_eq_zero fun t ht => ?_
  have ne : z p t ≠ 0 := fun a => h (decode hp ht (sub_eq_zero.mp a))
  exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ ne)

/-- Major-arc lower bound with a split/inert correction. -/
def H1 : Prop := ∀ n : ℕ, 20000 < n → scale n ≤ major n

/-- One-sided cancellation for the remaining prime-square correlation. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → -scale n < minor n

theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_2_R1.H2 := by
  intro a b n hn
  change Good n
  by_contra h
  have z := congrArg Complex.re (vanish n h)
  have split := congrArg Complex.re (sum_compl_add_sum (s := arcs n) (coeff n))
  rw [Complex.add_re] at split
  change minor n + major n = _ at split
  rw [← split,Complex.zero_re] at z
  linarith [a n hn,b n hn]

end
end OMA.R_OeisA218585_conjecture_2_R1_H2_R1

