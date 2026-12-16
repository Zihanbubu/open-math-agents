import OMAReductions.R_oeis_a232270_R1
import Mathlib

/-! A two-coordinate convolution for @RicoMinovo's existence step.
Keep only squares and twice squares on the sigma side. Use radix B
to encode both the sum of the arguments and the sum of the arithmetic
functions. Frequencies divisible by 2n+1 test just the low digit,
leaving the two arguments independent. The other frequencies correct
the average to the desired diagonal. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a232270_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open AddChar
private abbrev sig (x : ℕ) := ArithmeticFunction.sigma 1 x

private def xs (n : ℕ) :=
  (Icc 1 (n/2)).filter fun x => IsSquare x ∨ ∃ a : ℕ, x = 2*a^2

private def B (n : ℕ) := (∑ x ∈ xs n, sig x) + n + 1
private abbrev M (n : ℕ) := (2*n+1) * B n
private instance (n : ℕ) : NeZero (M n) := ⟨by unfold M B; positivity⟩
private abbrev F (n : ℕ) := ZMod (M n)

private def ps (n : ℕ) := (range (B n)).filter Nat.Prime
private def X (n x : ℕ) := x*B n + sig x
private def Y (n y : ℕ) := y*B n + y.totient
private def Z (n p : ℕ) := n*B n + p

private def coeff (n : ℕ) (j : F n) : ℂ :=
  (∑ x ∈ xs n, ZMod.stdAddChar ((X n x : F n)*j)) *
  (∑ y ∈ Icc 1 n, ZMod.stdAddChar ((Y n y : F n)*j)) *
  (∑ p ∈ ps n, ZMod.stdAddChar (-((Z n p : F n)*j)))

private def low (n : ℕ) : Finset (F n) := univ.filter fun j => 2*n+1 ∣ j.val
private def mean (n : ℕ) := (∑ j ∈ low n, coeff n j).re
private def corr (n : ℕ) := (∑ j ∈ (low n)ᶜ, coeff n j).re

private theorem decode {n x y p : ℕ} (hx : x ∈ xs n) (hy : y ∈ Icc 1 n)
    (hp : p ∈ ps n) (eq : ((X n x + Y n y : ℕ) : F n) = (Z n p : F n)) :
    0 < OMA.S_oeis_a232270.a n := by
  have a := (mem_filter.mp hx).1
  have b := (mem_Icc.mp a).2
  have c := (mem_Icc.mp hy).2
  obtain ⟨pr,prime⟩ := mem_filter.mp hp
  have pb := mem_range.mp pr
  have vl : sig x + y.totient < B n := by
    have h := single_le_sum (f := sig) (fun _ _ => Nat.zero_le _) hx
    unfold B
    exact Nat.lt_succ_of_le (Nat.add_le_add h ((Nat.totient_le y).trans c))
  have pack : X n x + Y n y = (x+y)*B n + (sig x + y.totient) := by
    unfold X Y
    ring
  have lim (u v : ℕ) (hu : u ≤ 2*n) (hv : v < B n) :
      u*B n + v < M n := by
    unfold M
    rw [add_mul,one_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hu) hv
  have z := congrArg ZMod.val eq
  rw [pack,Z,ZMod.val_natCast_of_lt (lim _ _ (by omega) vl),
    ZMod.val_natCast_of_lt (lim _ _ (by omega) pb)] at z
  have d : x+y = n := by
    rcases lt_trichotomy (x+y) n with h|h|h
    · have l := Nat.mul_le_mul_right (B n) (show x+y+1 ≤ n from h)
      rw [add_mul,one_mul] at l
      omega
    · exact h
    · have l := Nat.mul_le_mul_right (B n) (show n+1 ≤ x+y from h)
      rw [add_mul,one_mul] at l
      omega
  rw [d] at z
  have e : sig x + (n-x).totient = p := by rw [show n-x=y by omega]; omega
  apply card_pos.mpr
  exact ⟨x,mem_filter.mpr ⟨a,e.symm ▸ prime⟩⟩

private theorem vanish (n : ℕ) (no : ¬ 0 < OMA.S_oeis_a232270.a n) :
    ∑ j : F n, coeff n j = 0 := by
  let t := fun x y p => ((X n x + Y n y : ℕ) : F n) - (Z n p : F n)
  have ex (j : F n) : coeff n j = ∑ x ∈ xs n, ∑ y ∈ Icc 1 n, ∑ p ∈ ps n,
      ZMod.stdAddChar (t x y p * j) := by
    unfold coeff
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [t,Nat.cast_add,neg_mul,sub_eq_add_neg,add_mul,map_add_eq_mul]
  simp only [ex]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  have ne : t x y p ≠ 0 := fun h => no (decode hx hy hp (sub_eq_zero.mp h))
  exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ ne)

/-- Lower bound for the independent incidence mass in low-digit modes. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 < n →
  c * (B n : ℝ) * n * (xs n).card ≤ (1 + Real.log (n : ℝ))^3 * mean n

/-- A uniform one-sided saving relative to the independent average. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, 1 < n →
  -(C : ℝ) * mean n ≤ ((C : ℝ)+1) * corr n

theorem main : H1 → H2 → OMA.R_oeis_a232270_R1.H1 := by
  rintro ⟨c,hc,a⟩ ⟨C,b⟩ n hn
  have bx : 0 < (xs n).card :=
    card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,Or.inl ⟨1,by simp⟩⟩⟩
  have bn : 0 < B n := by unfold B; omega
  have pos : 0 < mean n := by
    have t : 0 < (1 + Real.log (n : ℝ))^3 * mean n := lt_of_lt_of_le (by positivity) (a n hn)
    exact pos_of_mul_pos_right t (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hn.le))) _)
  by_contra h
  have z := congrArg Complex.re (vanish n h)
  have e := congrArg Complex.re (sum_compl_add_sum (s := low n) (coeff n))
  rw [Complex.add_re] at e
  change corr n + mean n = _ at e
  rw [← e, Complex.zero_re] at z
  nlinarith [b n hn,congrArg (fun a : ℝ => (C : ℝ)*a) z]

end
end OMA.R_oeis_a232270_R1_H1_R1

