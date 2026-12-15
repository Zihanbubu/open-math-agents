import OMAReductions.R_OeisA230241_conjecture_R1_H2_R1
import Mathlib

/-! A moving prime, two rough values, and a switch of the exceptional
sets to ordered prime factors. The quadratic inverse retains its branch.
Together the estimates give a quantitative representation bound. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA230241_conjecture_R1_H2_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

private def u (p : ℕ) := 3*p-10
private def v (n p : ℕ) := (p-1)*(n-p)-1
private def rough (x : ℕ) := x^4 < x.minFac^9

private def S (n : ℕ) :=
  (Ico 5 n).filter fun p => p.Prime ∧ rough (u p) ∧ rough (v n p)

/-- The cofactor window for a composite surviving the short trial divisions. -/
private def boxes (N : ℕ) :=
  ((Icc 2 N) ×ˢ (Icc 2 N)).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.2^4 < t.1^5

private theorem switch {x N : ℕ} (hx : 2 ≤ x) (xn : x ≤ N) (h : rough x) (c : ¬x.Prime) :
    ∃ t ∈ boxes N, t.1*t.2 = x := by
  let d := x.minFac
  have dp : d.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r,hr⟩ := Nat.minFac_dvd x
  change x = d*r at hr
  have rpos : 0 < r := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hr; omega)
  have rne : r ≠ 1 := by
    intro e
    rw [e,mul_one] at hr
    exact c (hr.symm ▸ dp)
  have dr : d ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime rne).two_le
    (dvd_trans (Nat.minFac_dvd r) (show r ∣ x by rw [hr]; exact dvd_mul_left _ _))
  have re : d ≤ r := dr.trans (Nat.minFac_le rpos)
  have short : r^4 < d^5 := by
    apply (Nat.mul_lt_mul_left (pow_pos dp.pos 4)).mp
    rw [← mul_pow,← hr,← pow_add]
    exact h
  have rp : r.Prime := by
    by_contra no
    have z : d^2 ≤ r := le_trans (Nat.pow_le_pow_left dr 2) (Nat.minFac_sq_le_self rpos no)
    have c' := Nat.pow_le_pow_left z 4
    rw [← pow_mul] at c'
    exact (not_le.mpr short) ((Nat.pow_le_pow_right dp.pos (by decide : 5 ≤ 2*4)).trans c')
  have rn : r ≤ N := (Nat.le_of_dvd (by omega : 0 < x)
    (show r ∣ x by rw [hr]; exact dvd_mul_left _ _)).trans xn
  exact ⟨(d,r),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨dp.two_le,re.trans rn⟩,
    mem_Icc.mpr ⟨rp.two_le,rn⟩⟩,dp,rp,re,short⟩,hr.symm⟩

private def discr (n : ℕ) (t : ℕ × ℕ) :=
  (n-1)^2 - 4*(t.1*t.2+1)

private def root (n : ℕ) (s : (ℕ × ℕ) × Bool) :=
  if s.2 then (n+1+(discr n s.1).sqrt)/2 else (n+1-(discr n s.1).sqrt)/2

private theorem roots {n p : ℕ} (hp : 5 ≤ p) (pn : p < n) (t : ℕ × ℕ)
    (e : t.1*t.2 = v n p) :
    let k := (discr n t).sqrt
    k^2+4*(t.1*t.2+1) = (n-1)^2 ∧
    ∃ b : Bool, (b = true → 0 < k) ∧ root n (t,b) = p := by
  have pos : 1 ≤ (p-1)*(n-p) := Nat.mul_pos (by omega) (by omega)
  have ev : t.1*t.2+1 = (p-1)*(n-p) := by rw [e]; unfold v; omega
  have en : n-1 = (p-1)+(n-p) := by omega
  let j := if n+1 < 2*p then 2*p-(n+1) else n+1-2*p
  have sq : j^2+4*(t.1*t.2+1) = (n-1)^2 := by
    rw [en,ev]
    unfold j
    split_ifs with h
    · have := show p-1 = 2*p-(n+1)+(n-p) by omega
      rw [this]; ring
    · have := show n-p = n+1-2*p+(p-1) by omega
      rw [this]; ring
  have sr : (discr n t).sqrt = j := by
    unfold discr
    rw [← sq,Nat.add_sub_cancel,pow_two,Nat.sqrt_eq]
  dsimp only
  rw [sr]
  refine ⟨sq,?_⟩
  by_cases h : n+1 < 2*p
  · refine ⟨true,by unfold j; rw [if_pos h]; omega,?_⟩
    simp only [root,if_true,sr,j,if_pos h]
    omega
  · refine ⟨false,by simp,?_⟩
    simp only [root,Bool.false_eq_true,if_false,sr,j,if_neg h]
    omega

private def decode (t : ℕ × ℕ) := (t.1*t.2+10)/3

/-- Switch the linear loss to a bilinear form in a short box.
Test only the other polynomial for roughness. -/
private def lin (n : ℕ) :=
  (boxes (3*n)).filter fun t =>
    let p := decode t
    t.1*t.2+10 = 3*p ∧ 5 ≤ p ∧ p < n ∧ p.Prime ∧ rough (v n p)

/-- The two inverse branches of the quadratic map, with a double
root counted only on the lower branch. -/
private def quad (n : ℕ) :=
  (boxes (n^2) ×ˢ (univ : Finset Bool)).filter fun s =>
    let p := root n s
    let k := (discr n s.1).sqrt
    k^2+4*(s.1.1*s.1.2+1) = (n-1)^2 ∧ (s.2 = true → 0 < k) ∧
    5 ≤ p ∧ p < n ∧ p.Prime ∧ rough (u p)

private theorem account (n : ℕ) :
    (S n).card ≤ OeisA230241.a n + (lin n).card + (quad n).card := by
  let G := (Ico 1 n).filter fun p => p.Prime ∧ (u p).Prime ∧ (v n p).Prime
  have count : G.card = OeisA230241.a n := by
    unfold OeisA230241.a
    simp only [G,u,v,← Finset.sum_filter,sum_const,smul_eq_mul,mul_one]
    apply congrArg Finset.card
    ext p
    exact ⟨fun z => mem_filter.mpr (mem_filter.mp z), fun z => mem_filter.mpr (mem_filter.mp z)⟩
  have sub : S n ⊆ G ∪ (lin n).image decode ∪ (quad n).image (root n) := by
    intro p hp
    obtain ⟨h,pr,ru,rv⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    by_cases cu : (u p).Prime
    · by_cases cv : (v n p).Prime
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr
          ⟨mem_Ico.mpr ⟨by omega,hi⟩,pr,cu,cv⟩))))
      · have vpos : 2 ≤ v n p := by
          have h4 := Nat.mul_le_mul (by omega : 4 ≤ p-1) (by omega : 1 ≤ n-p)
          unfold v
          omega
        have vn : v n p ≤ n^2 := by
          rw [pow_two]
          exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul (by omega) (by omega))
        obtain ⟨t,ht,e⟩ := switch vpos vn rv cv
        obtain ⟨eq,b,hb,ep⟩ := roots lo hi t e
        refine mem_union.mpr (.inr (mem_image.mpr ⟨(t,b),mem_filter.mpr
          ⟨mem_product.mpr ⟨ht,mem_univ _⟩,eq,hb,?_⟩,ep⟩))
        rw [ep]
        exact ⟨lo,hi,pr,ru⟩
    · have up : 2 ≤ u p := by unfold u; omega
      have un : u p ≤ 3*n := by unfold u; omega
      obtain ⟨t,ht,e⟩ := switch up un ru cu
      have ht' : t.1*t.2+10 = 3*p := by rw [e]; unfold u; omega
      have ep : decode t = p := by unfold decode; omega
      refine mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨t,mem_filter.mpr
        ⟨ht,?_⟩,ep⟩))))
      rw [ep]
      exact ⟨ht',lo,hi,pr,rv⟩
  rw [← count]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) card_image_le))

/-- A lower bound with one logarithm of slack for the rough sift. -/
def H1 : Prop := ∀ n : ℕ, 6000 < n → n ≤ (Nat.log 2 n)^4 * (S n).card

/-- Linear loss estimate in prime-pair coordinates. -/
def H2 : Prop := ∀ n : ℕ, 6000 < n → 13*(lin n).card ≤ 6*(S n).card

/-- Quadratic loss estimate in signed prime-pair coordinates. -/
def H3 : Prop := ∀ n : ℕ, 6000 < n → 13*(quad n).card ≤ 6*(S n).card

theorem main : H1 → H2 → H3 → OMA.R_OeisA230241_conjecture_R1_H2_R1.H2 := by
  intro a b c n _ hn
  have q : n ≤ (Nat.log 2 n)^4 * (13 * OeisA230241.a n) := by
    apply le_trans (a n hn)
    apply Nat.mul_le_mul_left
    have := account n
    have hl := b n hn
    have hq := c n hn
    omega
  by_contra! e
  rw [show OeisA230241.a n = 0 by omega,mul_zero,mul_zero] at q
  omega

end
end OMA.R_OeisA230241_conjecture_R1_H2_R1_H2_R1

