import OMAReductions.R_oeis_a384132_R1_H2_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a384132_R1_H2_R2_H2_R1
open Finset OMA.S_oeis_a384132
open scoped Classical
noncomputable section

/- The twisted fourth power can be estimated without any ordering
   or distinctness restriction. The second estimate is ternary. -/
def H1 : Prop :=
  ∀ t : ℕ, 121 < t →
    let N := 4*t^3
    ∃ ζ : ℂ, IsPrimitiveRoot ζ N ∧
      (N:ℝ) * t ≤ 3 * (∑ j ∈ range N,
        (∑ x ∈ Ico 1 t, ζ^(x^3*j))^4 * ζ^(3*t^3*j)).re

def H2 : Prop :=
  ∀ t : ℕ, 121 < t →
    let S := Ico 1 t
    18 * (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
      if 2*x^3+y^3+z^3=t^3 then 1 else 0) < t

lemma orthog (t A : ℕ) (ht : 0 < t) (ha : A < 4*t^3) (ζ : ℂ)
    (hz : IsPrimitiveRoot ζ (4*t^3)) :
    (∑ j ∈ range (4*t^3), ζ^((A+3*t^3)*j)) =
      (((4*t^3)*(if A=t^3 then 1 else 0) : ℕ) : ℂ) := by
  have ht3 : 0 < t^3 := by positivity
  by_cases e : A=t^3
  · rw [if_pos e,show A+3*t^3 = 4*t^3 by omega]
    simp [pow_mul,hz.pow_eq_one]
  rw [if_neg e,mul_zero,Nat.cast_zero]
  have ne : ζ^(A+3*t^3) ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ := (hz.pow_eq_one_iff_dvd _).mp h
    rcases k with _|_|k
    · simp at hk; omega
    · simp at hk; omega
    have hle := Nat.mul_le_mul_left (4*t^3) (show 2 ≤ k+1+1 by omega)
    omega
  have h := geom_sum_mul (ζ^(A+3*t^3)) (4*t^3)
  rw [← pow_mul,mul_comm (A+3*t^3),pow_mul,hz.pow_eq_one,one_pow,sub_self] at h
  simp only [pow_mul]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne)

lemma expand4 (S : Finset ℕ) (f : ℕ → ℂ) (v : ℂ) :
    (∑ x ∈ S, f x)^4*v = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
      f a*f b*f c*f d*v := by
  rw [show (∑ x ∈ S, f x)^4 = (∑ x ∈ S, f x)*(∑ x ∈ S, f x)*
      (∑ x ∈ S, f x)*(∑ x ∈ S, f x) by ring]
  simp only [sum_mul,mul_sum]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

lemma total (t : ℕ) (ht : 0<t) (ζ : ℂ) (hz : IsPrimitiveRoot ζ (4*t^3)) :
    let S := Ico 1 t
    (∑ j ∈ range (4*t^3), (∑ x ∈ S, ζ^(x^3*j))^4*ζ^(3*t^3*j)) =
      ((4*t^3 * (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        if a^3+b^3+c^3+d^3=t^3 then 1 else 0) : ℕ) : ℂ) := by
  dsimp only
  simp only [expand4, ← pow_add, ← add_mul, mul_sum, Nat.cast_sum]
  have lt (x : ℕ) (hx : x ∈ Ico 1 t) : x^3 < t^3 :=
    Nat.pow_lt_pow_left (mem_Ico.mp hx).2 (by decide)
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  exact orthog t _ ht (by have := lt a ha; have := lt b hb; have := lt c hc; have := lt d hd; omega) ζ hz

lemma ordered {t a b c d : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (e : a^3+b^3+c^3+d^3=t^3) : IsSumOfFourDistinctCubes t := by
  let s : Finset ℕ := {a,b,c,d}
  have hs : s.card = 4 := by simp [s,ab,ac,ad,bc,bd,cd]
  let f := s.orderEmbOfFin hs
  have pos : 0 < f 0 := by
    have h : f 0 ∈ s := s.orderEmbOfFin_mem hs 0
    simp only [s,mem_insert,mem_singleton] at h
    omega
  refine ⟨f 0,f 1,f 2,f 3,pos,f.strictMono (by decide),f.strictMono (by decide),
    f.strictMono (by decide),?_⟩
  have h : (∑ i ∈ s, i^3) = t^3 := by
    simp [s,ab,ac,ad,bc,bd,cd]
    linarith only [e]
  rw [← s.map_orderEmbOfFin_univ hs,sum_map,Fin.sum_univ_four] at h
  exact h

lemma collisions (t : ℕ) (bad : ¬ IsSumOfFourDistinctCubes t) :
    let S := Ico 1 t
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
       if a^3+b^3+c^3+d^3=t^3 then 1 else 0) ≤
       6*(∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if 2*x^3+y^3+z^3=t^3 then 1 else 0) := by
  let S := Ico 1 t
  let D (x y z : ℕ) : ℕ := if 2*x^3+y^3+z^3=t^3 then 1 else 0
  let F (a b c d : ℕ) : ℕ :=
    (if a=b then D a c d else 0) + (if a=c then D a b d else 0) +
    (if a=d then D a b c else 0) + (if b=c then D b a d else 0) +
    (if b=d then D b a c else 0) + (if c=d then D c a b else 0)
  refine le_trans (b := ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, F a b c d) ?_ ?_
  · apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro c hc
    apply sum_le_sum
    intro d hd
    split_ifs with e
    · have a0 := (mem_Ico.mp ha).1
      have b0 := (mem_Ico.mp hb).1
      have c0 := (mem_Ico.mp hc).1
      have d0 := (mem_Ico.mp hd).1
      unfold F
      by_cases ab : a=b
      · have h : D a c d=1 := if_pos (by rw [← ab] at e; linarith only [e])
        rw [if_pos ab,h]; omega
      by_cases ac : a=c
      · have h : D a b d=1 := if_pos (by rw [← ac] at e; linarith only [e])
        rw [if_pos ac,h]; omega
      by_cases ad : a=d
      · have h : D a b c=1 := if_pos (by rw [← ad] at e; linarith only [e])
        rw [if_pos ad,h]; omega
      by_cases bc : b=c
      · have h : D b a d=1 := if_pos (by rw [← bc] at e; linarith only [e])
        rw [if_pos bc,h]; omega
      by_cases bd : b=d
      · have h : D b a c=1 := if_pos (by rw [← bd] at e; linarith only [e])
        rw [if_pos bd,h]; omega
      by_cases cd : c=d
      · have h : D c a b=1 := if_pos (by rw [← cd] at e; linarith only [e])
        rw [if_pos cd,h]; omega
      exact (bad (ordered a0 b0 c0 d0 ab ac ad bc bd cd e)).elim
    · exact Nat.zero_le _
  let R := ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, D x y z
  have D1 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, D b a c) = R := by
    rw [sum_comm]
  have D2 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, D c a b) = R := by
    calc
      _ = ∑ a ∈ S, ∑ c ∈ S, ∑ b ∈ S, D c a b := by
        apply sum_congr rfl; intro a _; rw [sum_comm]
      _ = R := D1
  have lift (P : Prop) [Decidable P] (g : ℕ → ℕ) :
      (∑ x ∈ S, if P then g x else 0) = if P then ∑ x ∈ S, g x else 0 := by
    by_cases h : P <;> simp [h]
  have erase (g : ℕ → ℕ) :
      (∑ x ∈ S, if x ∈ S then g x else 0) = ∑ x ∈ S, g x := by
    apply sum_congr rfl; intro x hx; rw [if_pos hx]
  change (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, F a b c d) ≤ 6*R
  simp only [F,sum_add_distrib,lift,sum_ite_eq,erase]
  rw [D1,D2]
  unfold R
  omega

theorem main : H1 → H2 → OMA.R_oeis_a384132_R1_H2_R2.H2 := by
  intro h1 h2 t ht _
  by_contra bad
  obtain ⟨ζ,hz,lower⟩ := h1 t ht
  let S := Ico 1 t
  let R : ℕ := ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
    if a^3+b^3+c^3+d^3=t^3 then 1 else 0
  let D : ℕ := ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if 2*a^3+b^3+c^3=t^3 then 1 else 0
  have up : 18*D < t := h2 t ht
  have bound : R ≤ 6*D := collisions t bad
  have eq : (∑ j ∈ range (4*t^3), (∑ x ∈ S, ζ^(x^3*j))^4*ζ^(3*t^3*j)) =
      ((4*t^3*R : ℕ) : ℂ) := total t (by omega) ζ hz
  rw [eq,Complex.natCast_re] at lower
  have hh : 4*t^3*t ≤ 3*(4*t^3*R) := by exact_mod_cast lower
  have hlt := Nat.mul_lt_mul_of_pos_left (show 3*R<t by omega)
    (show 0<4*t^3 by positivity)
  linarith only [hh,hlt]

end
end OMA.R_oeis_a384132_R1_H2_R2_H2_R1
