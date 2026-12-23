import OMAStatements.S_oeis_a178545
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a178545_R1
open Finset OMA.S_oeis_a178545
open scoped Classical
noncomputable section

-- The target is the polynomial prime-value conjecture in the OEIS comment.
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ y : ℕ, n^2+n+1 ≠ y^2

-- Count prime powers without restricting the exponent to one.
def H2 : Prop := ∀ K : ℕ, ∃ k > K,
  2^(2*k+1) * (6*k+2) <
    ((Ico (2^(3*k)) (2^(3*k+1))).filter fun n =>
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+n+1 = p^e).card

theorem noSquare : H1 := by
  intro n pos y eq
  by_cases h : y ≤ n
  · nlinarith
  · have : n+1 ≤ y := by omega
    nlinarith

theorem box (hs : H1) {n p e k : ℕ} (lo : 2^(3*k) ≤ n) (hi : n < 2^(3*k+1))
    (pr : p.Prime) (pos : 0 < e) (eq : n^2+n+1 = p^e)
    (np : ¬ Nat.Prime (n^2+n+1)) : p < 2^(2*k+1) ∧ e < 6*k+2 := by
  have nn : 0 < n := lt_of_lt_of_le (by positivity) lo
  have h1 : e ≠ 1 := by
    intro he
    rw [he,pow_one] at eq
    exact np (eq.symm ▸ pr)
  have h2 : e ≠ 2 := fun h => hs n nn p (by rwa [h] at eq)
  have h3 : 3 ≤ e := by omega
  have top : p^e < 2^(6*k+2) := by
    rw [← eq, show 6*k+2=(3*k+1)*2 by omega, pow_mul]
    have u : n+1 ≤ 2^(3*k+1) := hi
    nlinarith
  have bound : 2^e ≤ p^e := Nat.pow_le_pow_left pr.two_le _
  constructor
  · by_contra! big
    have cube := (Nat.pow_le_pow_left big 3).trans (Nat.pow_le_pow_right pr.pos h3)
    rw [← pow_mul] at cube
    have up : (2:ℕ)^(6*k+2) ≤ 2^((2*k+1)*3) := Nat.pow_le_pow_right (by decide) (by omega)
    exact top.not_ge (up.trans cube)
  · by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) big).trans bound)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178545.main := by
  intro hs many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let I := (Ico (2^(3*k)) (2^(3*k+1))).filter fun n =>
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+n+1 = p^e
  let f (n : ℕ) := n^2+n+1
  let E := (range (2^(2*k+1)) ×ˢ range (6*k+2)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have sub : I.image f ⊆ E := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,p,e,pr,pos,eq⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : N < n := lt_of_lt_of_le
      (lt_trans (show N < 3*k by omega) (Nat.lt_two_pow_self)) lo
    have np : ¬ Nat.Prime (n^2+n+1) := by
      intro h
      exact gt.not_ge (none n h)
    obtain ⟨bp,be⟩ := box hs lo hi pr pos eq np
    exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,eq.symm⟩
  have sm : StrictMono f := by
    intro a b h
    unfold f
    nlinarith
  have le := card_le_card sub
  rw [card_image_of_injective _ sm.injective] at le
  have size : E.card ≤ 2^(2*k+1) * (6*k+2) := by
    unfold E
    apply le_trans card_image_le
    simp
  exact count.not_ge (le.trans size)

end
end OMA.R_oeis_a178545_R1
