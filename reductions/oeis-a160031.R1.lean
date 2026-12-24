import OMAStatements.S_oeis_a160031
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a160031_R1
open Finset OMA.S_oeis_a160031
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n : ℕ, n%2 = 1 → n%7 ≠ 0 → ∀ y e : ℕ,
    2 ≤ e → e < 5 → n^4+162 ≠ y^e

def H2 : Prop := ∀ K : ℕ, ∃ k > K, 2^(3*k+1)*(5*k+1) + 2^(4*k+3)*(20*k+12) <
  ((Ico (2^(5*k)) (2^(5*k+1))).filter fun n =>
    n%2 = 1 ∧ n%7 ≠ 0 ∧ (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∧
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^4+162 = p^e)).card

theorem avoid : H1 := by
  intro n hn h7 y e lo hi eq
  have sq : ∀ z : ℕ, n^4+162 ≠ z^2 := by
    intro z hz
    have h := congrArg (· % 4) hz
    rw [Nat.add_mod, Nat.pow_mod n, Nat.pow_mod z] at h
    have a : n%4 = 1 ∨ n%4 = 3 := by omega
    have := Nat.mod_lt z (by decide : 0 < 4)
    rcases a with a|a <;> rw [a] at h <;> interval_cases z%4 <;> norm_num at h
  interval_cases e
  · exact sq y eq
  · have h := congrArg (· % 7) eq
    rw [Nat.add_mod, Nat.pow_mod n, Nat.pow_mod y] at h
    have h1 : 1 ≤ n%7 := by omega
    have h2 := Nat.mod_lt n (by decide : 0 < 7)
    have h3 := Nat.mod_lt y (by decide : 0 < 7)
    interval_cases n%7 <;> interval_cases y%7 <;> norm_num at h
  · exact sq (y^2) (by rw [← pow_mul y]; exact eq)

theorem tailBound {a b d x : ℕ} (ha : a ≤ b*d) (lt : x < 2^a)
    (hp : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ x = p^e) (np : ¬ x.Prime)
    (small : ∀ y e : ℕ, 2 ≤ e → e < d → x ≠ y^e) :
    x ∈ (range (2^b) ×ˢ range a).image (fun z : ℕ × ℕ => z.1 ^ z.2) := by
  obtain ⟨p,e,pr,pos,rfl⟩ := hp
  have one : e ≠ 1 := by
    rintro rfl
    exact np (by simpa using pr)
  have ge : d ≤ e := by
    by_contra! h
    exact small p e (by omega) h rfl
  have bp : p < 2^b := by
    by_contra! big
    have q := (Nat.pow_le_pow_left big d).trans (Nat.pow_le_pow_right pr.pos ge)
    rw [← pow_mul] at q
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide) ha).trans q)
  have be : e < a := by
    by_contra! big
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide) big).trans (Nat.pow_le_pow_left pr.two_le _))
  exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160031.main := by
  intro exclude many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let I := (Ico (2^(5*k)) (2^(5*k+1))).filter fun n =>
    n%2 = 1 ∧ n%7 ≠ 0 ∧ (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∧
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^4+162 = p^e)
  let A := I.filter fun n => ¬ n.Prime
  let B := I.filter fun n => n.Prime
  let f (n : ℕ) := n^4+162
  by_contra! none
  have ca : A.card ≤ 2^(3*k+1)*(5*k+1) := by
    have sub : A ⊆ (range (2^(3*k+1)) ×ˢ range (5*k+1)).image (fun z : ℕ × ℕ => z.1 ^ z.2) := by
      intro n hn
      obtain ⟨hi,np⟩ := mem_filter.mp hn
      obtain ⟨hw,_,_,h,_⟩ := mem_filter.mp hi
      exact tailBound (d:=2) (by omega) (mem_Ico.mp hw).2 h np (by intros; omega)
    apply ((card_le_card sub).trans card_image_le).trans
    simp
  have cb : B.card ≤ 2^(4*k+3)*(20*k+12) := by
    have sub : B.image f ⊆ (range (2^(4*k+3)) ×ˢ range (20*k+12)).image (fun z : ℕ × ℕ => z.1 ^ z.2) := by
      intro y hy
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
      obtain ⟨hi,pr⟩ := mem_filter.mp hn
      obtain ⟨hw,h2,h7,_,hp⟩ := mem_filter.mp hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hw
      have gt : 5*k < n := lt_of_lt_of_le Nat.lt_two_pow_self lo
      have np : ¬ Nat.Prime (n^4+162) := by
        intro q
        have := none n ⟨pr,by simpa using q⟩
        omega
      have top : n^4+162 < 2^(20*k+12) := by
        rw [show 20*k+12=(5*k+1)*4+8 by omega, pow_add, pow_mul]
        have t := Nat.pow_le_pow_left up.le 4
        have l : 0 < n^4 := pow_pos pr.pos _
        linarith
      exact tailBound (d:=5) (by omega) top hp np (exclude n h2 h7)
    have sm : StrictMono f := fun _ _ h => Nat.add_lt_add_right (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)) _
    have le := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ sm.injective] at le
    apply le.trans
    simp
  have sub : I ⊆ A ∪ B := by
    intro n hn
    by_cases h : n.Prime
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn,h⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,h⟩))
  exact count.not_ge (((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add ca cb))

end
end OMA.R_oeis_a160031_R1
