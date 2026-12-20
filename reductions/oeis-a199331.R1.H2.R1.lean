import OMAReductions.R_oeis_a199331_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a199331_R1_H2_R1
open OMA.S_oeis_a199331

open Finset
open scoped Classical

/-- Compare prime residuals with fourth-root rough composites, discarding prime squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≠ 114 → n ≠ 389 →
    let S := (range n).filter fun x => IsSemiprime (n-x)
    let P := S.filter Nat.Prime
    let C := S.filter fun x => 1 < x ∧ ¬x.Prime ∧ x < x.minFac^4 ∧ x ≠ x.minFac^2
    P.card < 4*C.card

/-- First moment over divisibility progressions, with a second hit at prime squares. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n ≠ 114 → n ≠ 389 →
    let S := (range n).filter fun x => IsSemiprime (n-x)
    let P := S.filter Nat.Prime
    let C := S.filter fun x => 1 < x ∧ ¬x.Prime ∧ x < x.minFac^4 ∧ x ≠ x.minFac^2
    let w := fun x : ℕ =>
      let D := (Icc 2 x).filter fun p => p.Prime ∧ p^2 ≤ x ∧ p ∣ x
      D.card + (D.filter fun p => p^2 ∣ x).card
    15 * (∑ x ∈ C, w x) ≤ 26*C.card + P.card

theorem twoHits {x : ℕ} (hx : 1 < x) (hnp : ¬x.Prime) (hbad : ¬ IsSemiprime x) :
    let D := (Icc 2 x).filter fun p => p.Prime ∧ p^2 ≤ x ∧ p ∣ x
    2 ≤ D.card + (D.filter fun p => p^2 ∣ x).card := by
  intro D
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ x := Nat.minFac_dvd x
  have hps : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
  have hpl : p ≤ x := Nat.le_of_dvd (by omega) hd
  have hpD : p ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpl⟩,hp,hps,hd⟩
  let y := x/p
  have hxpy : p*y=x := Nat.mul_div_cancel' hd
  have hpy : p ≤ y := Nat.minFac_le_div (by omega) hnp
  have hy : 1 < y := lt_of_lt_of_le hp.one_lt hpy
  have hyn : ¬y.Prime := fun h => hbad ⟨p,y,hp,h,hxpy⟩
  have hyx : y ∣ x := ⟨p,by rw [mul_comm];exact hxpy.symm⟩
  let q := y.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hdq : q ∣ y := Nat.minFac_dvd y
  have hqx := hdq.trans hyx
  have hqD : q ∈ D := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hq.two_le, Nat.le_of_dvd (by omega) hqx⟩, hq,
      (Nat.minFac_sq_le_self (by omega) hyn).trans (Nat.le_of_dvd (by omega) hyx), hqx⟩
  by_cases he : p = q
  · have hpp : p^2 ∣ x := by
      rw [sq,← hxpy]
      exact Nat.mul_dvd_mul_left p (show p ∣ y by rw [he]; exact hdq)
    have h1 := card_pos.mpr (show D.Nonempty from ⟨p,hpD⟩)
    have h2 := card_pos.mpr (show (D.filter fun r => r^2 ∣ x).Nonempty from
      ⟨p,mem_filter.mpr ⟨hpD,hpp⟩⟩)
    omega
  · have hsub : ({p,q} : Finset ℕ) ⊆ D := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl <;> assumption
    have hh := card_le_card hsub
    rw [card_pair he] at hh
    omega

theorem main : H1 → H2 → OMA.R_oeis_a199331_R1.H2 := by
  intro h1 h2 n hn
  by_cases he : n = 114
  · subst n
    exact ⟨21,93,⟨3,7,by norm_num,by norm_num,rfl⟩,⟨3,31,by norm_num,by norm_num,rfl⟩,rfl⟩
  by_cases hf : n = 389
  · subst n
    exact ⟨34,355,⟨2,17,by norm_num,by norm_num,rfl⟩,⟨5,71,by norm_num,by norm_num,rfl⟩,rfl⟩
  let S := (range n).filter fun x => IsSemiprime (n-x)
  let P := S.filter Nat.Prime
  let C := S.filter fun x => 1 < x ∧ ¬x.Prime ∧ x < x.minFac^4 ∧ x ≠ x.minFac^2
  let w := fun x : ℕ =>
      let D := (Icc 2 x).filter fun p => p.Prime ∧ p^2 ≤ x ∧ p ∣ x
      D.card + (D.filter fun p => p^2 ∣ x).card
  have hP : P.card < 4*C.card := h1 n hn he hf
  have hW : 15 * (∑ x ∈ C, w x) ≤ 26*C.card + P.card := h2 n hn he hf
  by_contra h
  have lower : ∀ x ∈ C, 2 ≤ w x := by
    intro x hx
    obtain ⟨hxS,hx1,hxn,_⟩ := mem_filter.mp hx
    obtain ⟨hxlt,hs⟩ := mem_filter.mp hxS
    exact twoHits hx1 hxn (fun hp =>
      h ⟨x,n-x,hp,hs,Nat.add_sub_of_le (mem_range.mp hxlt).le⟩)
  have hh := sum_le_sum lower
  rw [sum_const, smul_eq_mul] at hh
  omega

end OMA.R_oeis_a199331_R1_H2_R1

