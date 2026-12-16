import OMAReductions.R_OeisA230507_conjecture_1_R1_H2_R1
import Mathlib

/-! A symmetric three-sevenths sieve for the cubic entries. Each
exceptional cubic splits as p*q with p ≤ q and q³ < p⁴. Cyclic
rotation lets a single convolution bound control the entire loss.
The last two auxiliary lemmas are from @perturbedmuffin's
OeisA230507.conjecture_1.R2, used here for sorting only. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA230507_conjecture_1_R1_H2_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

private def cubic (x : ℕ) := 2*x^3+1

private def pass (x : ℕ) : Prop :=
  (2*x+1).Prime ∧ (cubic x)^3 < (cubic x).minFac^7

private def split (x : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^3 < p^4 ∧ p*q = cubic x

private def triples (n : ℕ) :=
  ((Icc 1 n) ×ˢ ((Icc 1 n) ×ˢ (Icc 1 n))).filter fun t =>
    t.1+t.2.1+t.2.2=n ∧ pass t.1 ∧ pass t.2.1 ∧ pass t.2.2

private def loss (n : ℕ) := (triples n).filter fun t => split t.1

private def rot (t : ℕ × ℕ × ℕ) := (t.2.1,t.2.2,t.1)

private theorem splitFactors {m : ℕ} (hm : 2 ≤ m) (hc : m < m.minFac^3)
    (small : m.minFac < m) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ q < m.minFac^2 ∧ m.minFac*q = m := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q,e⟩ := Nat.minFac_dvd m
  have q2 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp at e <;> omega
  have lower : m.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd q).trans (show q ∣ m from ⟨m.minFac,e.trans (mul_comm _ _)⟩))
  have upper : q < m.minFac^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m.minFac)
    rw [← e,← pow_succ']
    exact hc
  refine ⟨q,?_,lower.trans (Nat.minFac_le (by omega)),upper,e.symm⟩
  by_contra np
  exact (not_le.mpr upper) ((Nat.pow_le_pow_left lower 2).trans
    (Nat.minFac_sq_le_self (by omega) np))

private theorem promote {x : ℕ} (hx : 1 ≤ x) (s : pass x) (h : ¬ split x) :
    (2*x+1).Prime ∧ (2*x^3+1).Prime := by
  refine ⟨s.1,?_⟩
  let m := cubic x
  change m.Prime
  have h2 : 2 ≤ m := by
    have h3 : 1 ≤ x^3 := Nat.one_le_pow _ _ hx
    unfold m cubic
    omega
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have bound : m^3 < m.minFac^7 := s.2
  have hc : m < m.minFac^3 := by
    by_contra! he
    have r := Nat.pow_le_pow_left he 3
    rw [← pow_mul] at r
    exact (not_lt.mpr ((Nat.pow_le_pow_right hp.pos (by decide : 7 ≤ 3*3)).trans r)) bound
  by_contra np
  have neq : m.minFac ≠ m := fun e => np (e ▸ hp)
  obtain ⟨q,hq,lo,_,e⟩ := splitFactors h2 hc (lt_of_le_of_ne (Nat.minFac_le (by omega)) neq)
  apply h
  refine ⟨m.minFac,q,hp,hq,lo,?_,e⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (m.minFac^3))
  rw [← mul_pow, e, ← pow_add]
  exact bound

private theorem pos_of_ordered_triple {n x y z : ℕ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hsum : x + y + z = n)
    (px : (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime)
    (py : (2 * y + 1).Prime ∧ (2 * y ^ 3 + 1).Prime)
    (pz : (2 * z + 1).Prime ∧ (2 * z ^ 3 + 1).Prime) :
    0 < OeisA230507.a n := by
  have hxi : x ∈ Icc 1 (n / 3) := mem_Icc.mpr ⟨hx, by omega⟩
  have hyi : y ∈ Icc x ((n - x) / 2) := mem_Icc.mpr ⟨hxy, by omega⟩
  have hz : n - x - y = z := by omega
  unfold OeisA230507.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, hxi, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, hyi, ?_⟩
  simp [hz, px.1, px.2, py.1, py.2, pz.1, pz.2]

private theorem pos_of_triple {n x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hsum : x + y + z = n)
    (px : (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime)
    (py : (2 * y + 1).Prime ∧ (2 * y ^ 3 + 1).Prime)
    (pz : (2 * z + 1).Prime ∧ (2 * z ^ 3 + 1).Prime) :
    0 < OeisA230507.a n := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact pos_of_ordered_triple hx hxy hyz hsum px py pz
    · rcases le_total x z with hxz | hzx
      · exact pos_of_ordered_triple hx hxz hzy (by omega) px pz py
      · exact pos_of_ordered_triple hz hzx hxy (by omega) pz px py
  · rcases le_total x z with hxz | hzx
    · exact pos_of_ordered_triple hy hyx hxz (by omega) py px pz
    · rcases le_total y z with hyz | hzy
      · exact pos_of_ordered_triple hy hyz hzx (by omega) py pz px
      · exact pos_of_ordered_triple hz hzy hyx (by omega) pz py px

/-- Supply with all three cubic conditions relaxed. -/
def H1 : Prop := ∀ n : ℕ, 1200 < n → (triples n).Nonempty

/-- At most 30 percent of the ordered triples meet the balanced
product region in the first coordinate. -/
def H2 : Prop := ∀ n : ℕ, 1200 < n →
  10 * (loss n).card ≤ 3 * (triples n).card

theorem main : H1 → H2 → OMA.R_OeisA230507_conjecture_1_R1_H2_R1.H2 := by
  intro supply estimate n _ hn
  have pos := card_pos.mpr (supply n hn)
  have cap := estimate n hn
  let bad := loss n ∪ (loss n).image rot ∪ (loss n).image (rot ∘ rot)
  have lt : bad.card < (triples n).card := by
    have h1 := card_union_le (loss n) ((loss n).image rot)
    have h2 := card_union_le (loss n ∪ (loss n).image rot) ((loss n).image (rot ∘ rot))
    have h3 : ((loss n).image rot).card ≤ (loss n).card := card_image_le
    have h4 : ((loss n).image (rot ∘ rot)).card ≤ (loss n).card := card_image_le
    unfold bad
    omega
  obtain ⟨⟨x,y,z⟩,ht,hb⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨ht',e,sx,sy,sz⟩ := mem_filter.mp ht
  obtain ⟨hx,hyz⟩ := mem_product.mp ht'
  obtain ⟨hy,hz⟩ := mem_product.mp hyz
  change x+y+z = n at e
  refine pos_of_triple (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 (mem_Icc.mp hz).1 e
    (promote (mem_Icc.mp hx).1 sx ?_) (promote (mem_Icc.mp hy).1 sy ?_)
    (promote (mem_Icc.mp hz).1 sz ?_)
  · intro h
    exact hb (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)))
  · intro h
    apply hb
    apply mem_union_right
    refine mem_image.mpr ⟨(y,z,x),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_product.mpr ⟨hz,hx⟩⟩,
      show y+z+x = n by omega,sy,sz,sx⟩,h⟩
  · intro h
    apply hb
    apply mem_union_left
    apply mem_union_right
    refine mem_image.mpr ⟨(z,x,y),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,mem_product.mpr ⟨hx,hy⟩⟩,
      show z+x+y = n by omega,sz,sx,sy⟩,h⟩

end
end OMA.R_OeisA230507_conjecture_1_R1_H2_R1_H2_R1

