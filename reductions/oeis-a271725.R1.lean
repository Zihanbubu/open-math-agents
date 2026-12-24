import OMAStatements.S_oeis_a271725
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a271725_R1
open Finset OMA.S_oeis_a271725
open scoped Classical
noncomputable section

def H1 : Prop := ∀ t : ℕ, ∀ i : Fin 4, ∀ y : ℕ, corners (t+2) i ≠ y^2

def H2 : Prop := ∀ t s : ℕ, t < s → ∀ i j : Fin 4, corners (t+2) i ≠ corners (s+2) j

def H3 : Prop := ∀ K : ℕ, ∃ k > K, 2^(2*k+3)*(6*k+8) < ((Ico (2^(3*k)) (2^(3*k+1))).filter fun t =>
    ∀ i : Fin 4, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ corners (t+2) i = p^e).card

theorem formulas (t : ℕ) :
    corners (t+2) 0 = 4*t^2+6*t+3 ∧ corners (t+2) 1 = 4*t^2+12*t+7 ∧
    corners (t+2) 2 = 4*t^2+16*t+17 ∧ corners (t+2) 3 = 4*t^2+18*t+19 := by
  simp only [corners, show 2*(t+2)-1 = 2*t+3 by omega]
  constructor
  · apply Nat.sub_eq_of_eq_add
    ring
  constructor
  · apply Nat.sub_eq_of_eq_add
    ring
  constructor
  · ring
  · apply Nat.sub_eq_of_eq_add
    ring

theorem gaps : H1 := by
  intro t i y
  obtain ⟨a,b,c,d⟩ := formulas t
  have gap (z x : ℕ) (l : z^2 < x) (u : x < (z+1)^2) : x ≠ y^2 := by
    intro h
    by_cases w : y ≤ z
    · exact l.not_ge (h.le.trans (Nat.pow_le_pow_left w 2))
    · have := Nat.pow_le_pow_left (by omega : z+1 ≤ y) 2
      omega
  fin_cases i
  · apply gap (2*t+1) <;> dsimp <;> nlinarith
  · apply gap (2*t+2) <;> dsimp <;> nlinarith
  · apply gap (2*t+4) <;> dsimp <;> nlinarith
  · apply gap (2*t+4) <;> dsimp <;> nlinarith

theorem spread (t : ℕ) (i : Fin 4) :
    4*t^2+6*t+3 ≤ corners (t+2) i ∧ corners (t+2) i ≤ 4*t^2+18*t+19 := by
  obtain ⟨a,b,c,d⟩ := formulas t
  fin_cases i <;> dsimp <;> omega

theorem disjointRings : H2 := by
  intro t s lt i j
  obtain ⟨l,u⟩ := spread t i
  obtain ⟨l',u'⟩ := spread s j
  by_cases near : s=t+1
  · subst s
    obtain ⟨a,b,c,d⟩ := formulas t
    obtain ⟨a',b',c',d'⟩ := formulas (t+1)
    fin_cases j
    · fin_cases i <;> dsimp <;> linarith
    · dsimp; linarith
    · dsimp; linarith
    · dsimp; linarith
  · have g := Nat.pow_le_pow_left (by omega : t+2 ≤ s) 2
    intro h
    nlinarith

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

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a271725.main := by
  intro gap sep many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let I := (Ico (2^(3*k)) (2^(3*k+1))).filter fun t =>
    ∀ i : Fin 4, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ corners (t+2) i = p^e
  let E := (range (2^(2*k+3)) ×ˢ range (6*k+8)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have pick (t : ℕ) (ht : t ∈ I) : ∃ i : Fin 4, corners (t+2) i ∈ E := by
    obtain ⟨hw,all⟩ := mem_filter.mp ht
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : 3*k < t := lt_of_lt_of_le Nat.lt_two_pow_self lo
    have bad : ¬ ∀ i : Fin 4, Nat.Prime (corners (t+2) i) :=
      fun h => (show N < t+2 by omega).not_ge (none _ ⟨by omega,h⟩)
    obtain ⟨i,np⟩ := not_forall.mp bad
    have top : corners (t+2) i < 2^(6*k+8) := by
      rw [show 6*k+8=(3*k+1)*2+6 by omega, pow_add, pow_mul]
      have s := Nat.pow_le_pow_left (show t+1 ≤ 2^(3*k+1) from hi) 2
      nlinarith [(spread t i).2]
    refine ⟨i,tailBound (d:=3) (by omega) top (all i) np ?_⟩
    intro y e l h
    rw [show e=2 by omega]
    exact gap t i y
  choose! g hg using pick
  let f := fun t => corners (t+2) (g t)
  have inj : Function.Injective f := by
    intro t s eq
    rcases lt_trichotomy t s with h|h|h
    · exact False.elim (sep t s h _ _ eq)
    · exact h
    · exact False.elim (sep s t h _ _ eq.symm)
  have sub : I.image f ⊆ E := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact hg t ht
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj,card_product,card_range,card_range] at le
  exact count.not_ge le

end
end OMA.R_oeis_a271725_R1
