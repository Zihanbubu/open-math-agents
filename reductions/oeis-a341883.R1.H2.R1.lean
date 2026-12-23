import OMAReductions.R_oeis_a341883_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a341883_R1_H2_R1
open Finset OMA.S_oeis_a341883
open scoped Classical
noncomputable section

/-- Cyclic lower bound on the ordered triple convolution. -/
def H1 : Prop :=
  ∀ m : ℕ, 50 ≤ m →
    let B := (range (m+1)).filter fun x => ∃ i ≤ 2*m, generation i i = 2*x+1
    let L := 7*m/4+1
    B.card^3 ≤ 7*m * ((B ×ˢ B ×ˢ B).filter fun p => (p.1+p.2.1+p.2.2) % L = m).card

/-- Uniform bound in the upper tail of the ordinary convolution. -/
def H2 : Prop :=
  ∀ m : ℕ, 50 ≤ m →
    let B := (range (m+1)).filter fun x => ∃ i ≤ 2*m, generation i i = 2*x+1
    let L := 7*m/4+1
    ∀ t ≥ m+L, 7*m * ((B ×ˢ B ×ˢ B).filter fun p => p.1+p.2.1+p.2.2 = t).card < B.card^3

theorem main : H1 → H2 → OMA.R_oeis_a341883_R1.H2 := by
  intro low high n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  let B := (range (m+1)).filter fun x => ∃ i ≤ 2*m, generation i i = 2*x+1
  let L := 7*m/4+1
  let T := B ×ˢ B ×ˢ B
  let c := T.filter fun p => (p.1+p.2.1+p.2.2) % L = m
  let d := T.filter fun p => p.1+p.2.1+p.2.2 = m+L
  have lo : B.card^3 ≤ 7*m*c.card := low m (by omega)
  have hi : 7*m*d.card < B.card^3 := high m (by omega) (m+L) le_rfl
  have large : ¬c ⊆ d := fun h => (hi.trans_le lo).not_ge
    (Nat.mul_le_mul_left (7*m) (Finset.card_le_card h))
  obtain ⟨⟨x,y,z⟩,hc,hd⟩ := Finset.not_subset.mp large
  obtain ⟨mem,hm⟩ := mem_filter.mp hc
  have missing : x+y+z ≠ m+L := fun e => hd (mem_filter.mpr ⟨mem,e⟩)
  change (x+y+z)%L = m at hm
  simp only [T,mem_product,B,mem_filter,mem_range] at mem
  obtain ⟨⟨hx,i,_,ei⟩,⟨hy,j,_,ej⟩,⟨hz,k,_,ek⟩⟩ := mem
  have split := Nat.mod_add_div (x+y+z) L
  rw [hm] at split
  have limit : 2*m < 2*L := by unfold L; omega
  have s : (x+y+z)/L < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left L h
    omega
  have e : x+y+z = m := by
    generalize (x+y+z)/L = q at split s
    rcases show q = 0 ∨ q = 1 by omega with h|h <;>
      rw [h] at split <;> simp at split <;> omega
  refine ⟨i,j,k,?_⟩
  rw [ei,ej,ek]
  omega

end
end OMA.R_oeis_a341883_R1_H2_R1
