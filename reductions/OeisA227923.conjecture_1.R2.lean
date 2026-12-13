import FormalConjectures.OEIS.«227923»

/-!
# Large-modulus averaging and the two corner triangles
H1 is a modular convolution estimate. H2 compares the triangular
corner masses with the rectangular ones. Both estimates are open.
Credit: @Zihanbubu
-/
namespace OMA.R_OeisA227923_conjecture_1_R2
open Finset OeisA227923

def H1 : Prop := ∀ n : ℕ, 1 < n →
  let h := max 1 (n/16)
  let S := (Ico 1 n).filter fun x => (6*x-1).Prime ∧ (12*x-1).Prime
  let T := (Ico 1 n).filter fun y => (6*y-1).Prime ∧ (6*y+1).Prime
  let C := ((S ×ˢ T).filter fun z =>
    (z.1 < h ∧ z.2 < h) ∨ (n < z.1+h ∧ n < z.2+h)).card
  7*C + 7 < 8 * ∑ z ∈ S ×ˢ T,
    ((Icc (n-h) n).filter fun d => d ∣ (z.1+z.2-n)+(n-(z.1+z.2))).card

def H2 : Prop := ∀ n : ℕ, 1 < n →
  let h := max 1 (n/16)
  let S := (Ico 1 n).filter fun x => (6*x-1).Prime ∧ (12*x-1).Prime
  let T := (Ico 1 n).filter fun y => (6*y-1).Prime ∧ (6*y+1).Prime
  let C := ((S ×ˢ T).filter fun z =>
    (z.1 < h ∧ z.2 < h) ∨ (n < z.1+h ∧ n < z.2+h)).card
  8 * (∑ z ∈ S ×ˢ T, if z.1+z.2 ≤ h ∨ 2*n ≤ z.1+z.2+h then 1 else 0) ≤ 7*C + 7

lemma only_one {n h x y : ℕ} (hx : x ∈ Ico 1 n) (hy : y ∈ Ico 1 n)
    (hh : 2*h ≤ n) (hne : x+y ≠ n) :
    ((Icc (n-h) n).filter fun d => d ∣ (x+y-n)+(n-(x+y))).card ≤
    if x+y ≤ h ∨ 2*n ≤ x+y+h then 1 else 0 := by
  obtain ⟨_,_⟩ := mem_Ico.mp hx
  obtain ⟨_,_⟩ := mem_Ico.mp hy
  let D := (x+y-n)+(n-(x+y))
  let U := (Icc (n-h) n).filter fun d => d ∣ D
  have prop (d : ℕ) (hd : d ∈ U) : D = d ∧ n-h ≤ D := by
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hd
    have lo := (mem_Icc.mp hi).1
    obtain ⟨k,hk⟩ := hdiv
    have ht : k < 2 := by
      by_contra! he
      have hn := Nat.mul_le_mul_left d he
      unfold D at hk
      omega
    have hD : 0 < D := by unfold D; omega
    interval_cases k
    · simp at hk; omega
    · simp at hk; omega
  split
  · have sub : U ⊆ {D} := fun d hd => mem_singleton.mpr (prop d hd).1.symm
    exact (card_le_card sub).trans (by simp)
  · have em : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      have := (prop d hd).2
      unfold D at this
      omega
    change U.card ≤ 0
    simp [em]

theorem main : H1 → H2 → type_of% @OeisA227923.conjecture_1 := by
  intro h₁ h₂ n hn
  by_contra bad
  apply not_le_of_gt (h₁ n hn)
  refine le_trans (Nat.mul_le_mul_left 8 (sum_le_sum ?_)) (h₂ n hn)
  rintro ⟨x,y⟩ h
  obtain ⟨hs,ht⟩ := mem_product.mp h
  obtain ⟨hx,ha,hb⟩ := mem_filter.mp hs
  obtain ⟨hy,hc,hd⟩ := mem_filter.mp ht
  apply only_one hx hy (by omega)
  intro he
  have ey : n-x = y := by omega
  apply bad
  unfold a
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp only [ey]; exact ⟨ha,hb,hc,hd⟩⟩⟩

end OMA.R_OeisA227923_conjecture_1_R2
