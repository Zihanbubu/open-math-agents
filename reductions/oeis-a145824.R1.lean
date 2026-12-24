import OMAStatements.S_oeis_a145824
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a145824_R1
open Finset OMA.S_oeis_a145824
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n c y : ℕ, 2 ≤ n → 1 ≤ c → c ≤ 3 → n^2+c ≠ y^2

def H2 : Prop := ∀ K : ℕ, ∃ k > K, 2 * (2^(2*k+2) * (6*k+4)) <
  ((Ico (2^(3*k)) (2^(3*k+1))).filter fun n =>
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+1 = p^e) ∧
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+3 = p^e)).card

theorem gaps : H1 := by
  intro n c y hn hc hc' eq
  by_cases h : y ≤ n
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (by omega : n+1 ≤ y) 2
    nlinarith

theorem cover (hs : H1) {n c k : ℕ} (hn : 2 ≤ n) (hi : n < 2^(3*k+1))
    (hc : 1 ≤ c) (hc' : c ≤ 3) (hp : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+c = p^e)
    (np : ¬ Nat.Prime (n^2+c)) :
    n^2+c ∈ (range (2^(2*k+2)) ×ˢ range (6*k+4)).image (fun z : ℕ × ℕ => z.1 ^ z.2) := by
  obtain ⟨p,e,pr,pos,eq⟩ := hp
  have one : e ≠ 1 := by
    rintro rfl
    rw [pow_one] at eq
    exact np (eq.symm ▸ pr)
  have two : e ≠ 2 := fun he => hs n c p hn hc hc' (he ▸ eq)
  have top : p^e < 2^(6*k+4) := by
    rw [← eq, show 6*k+4=(3*k+1)*2+2 by omega, pow_add, pow_mul]
    have u := Nat.pow_le_pow_left (show n+1 ≤ 2^(3*k+1) from hi) 2
    nlinarith
  have bp : p < 2^(2*k+2) := by
    by_contra! big
    have q := (Nat.pow_le_pow_left big 3).trans (Nat.pow_le_pow_right pr.pos (by omega : 3 ≤ e))
    rw [← pow_mul] at q
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 6*k+4 ≤ (2*k+2)*3)).trans q)
  have be : e < 6*k+4 := by
    by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) big).trans (Nat.pow_le_pow_left pr.two_le _))
  exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,eq.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a145824.main := by
  intro hs many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let I := (Ico (2^(3*k)) (2^(3*k+1))).filter fun n =>
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+1 = p^e) ∧
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+3 = p^e)
  let f (n : ℕ) := n^2+1
  let E := (range (2^(2*k+2)) ×ˢ range (6*k+4)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have sub : I.image f ⊆ E ∪ E.image (fun x => x-2) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,h1,h3⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : 3*k < n := lt_of_lt_of_le Nat.lt_two_pow_self lo
    apply mem_union.mpr
    by_cases p : Nat.Prime (n^2+1)
    · have np : ¬ Nat.Prime (n^2+3) := by
        intro q
        have := none (n^2+1) ⟨p,by simpa [Nat.add_assoc] using q,n,rfl⟩
        nlinarith
      right
      exact mem_image.mpr ⟨_,cover hs (by omega) hi (by decide) (by decide) h3 np, rfl⟩
    · exact Or.inl (cover hs (by omega) hi (by decide) (by decide) h1 p)
  have sm : StrictMono f := fun _ _ h => Nat.add_lt_add_right (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) _
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ sm.injective] at le
  have size : E.card ≤ 2^(2*k+2) * (6*k+4) := by
    unfold E
    apply le_trans card_image_le
    simp
  have l : (E.image (fun x => x-2)).card ≤ E.card := card_image_le
  change 2 * _ < I.card at count
  omega

end
end OMA.R_oeis_a145824_R1
