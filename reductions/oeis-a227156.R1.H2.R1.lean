import OMAReductions.R_oeis_a227156_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a227156_R1_H2_R1
open Finset OMA.S_oeis_a227156
open scoped Classical
noncomputable section

/-- A finite obstruction one unit below a feasible width certifies minimality. -/
def H1 : Prop :=
  ∀ d k : ℕ, 2 ≤ k →
    (∃ A : Finset ℤ, A ⊆ Icc (0 : ℤ) (2*d) ∧ A.card = k ∧
      ∀ p : ℕ, p.Prime → p ≤ 2*d+1 →
        ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ ∀ a ∈ A, ¬ ((p : ℤ) ∣ a-r)) →
    (∀ B : Finset ℤ, B ⊆ Ico (0 : ℤ) (2*d) → B.card = k →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2*d+1 ∧
        ∀ r : ℤ, 0 ≤ r → r < p → ∃ a ∈ B, (p : ℤ) ∣ a-r) → s k = 2*d

/-- A short window of finite sieves along triangular shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ t d k : ℕ, 2 ≤ k ∧ t*(t+1)/2+d=n ∧ d^4 ≤ 400*n^3 ∧
    (∃ A : Finset ℤ, A ⊆ Icc (0 : ℤ) (2*d) ∧ A.card = k ∧
      ∀ p : ℕ, p.Prime → p ≤ 2*d+1 →
        ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ ∀ a ∈ A, ¬ ((p : ℤ) ∣ a-r)) ∧
    (∀ B : Finset ℤ, B ⊆ Ico (0 : ℤ) (2*d) → B.card = k →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2*d+1 ∧
        ∀ r : ℤ, 0 ≤ r → r < p → ∃ a ∈ B, (p : ℤ) ∣ a-r)

theorem certify : H1 := by
  rintro d k hk ⟨A,box,card,miss⟩ block
  have ad : Admissible A := by
    intro p hp
    by_cases h : p ≤ 2*d+1
    · obtain ⟨r,_,_,hr⟩ := miss p hp h
      exact ⟨r,hr⟩
    refine ⟨2*(d : ℤ)+1,?_⟩
    intro x hx hd
    obtain ⟨l,u⟩ := mem_Icc.mp (box hx)
    have t := Int.le_of_dvd (show 0 < -(x-(2*(d : ℤ)+1)) by omega) (dvd_neg.mpr hd)
    omega
  let S : Set ℕ := {w | ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧
    ∀ x ∈ H, ∀ y ∈ H, x-y ≤ w}
  have ok : 2*d ∈ S := by
    refine ⟨A,card,ad,?_⟩
    intro x hx y hy
    have l := (mem_Icc.mp (box hy)).1
    have u := (mem_Icc.mp (box hx)).2
    omega
  change sInf S = 2*d
  apply le_antisymm (Nat.sInf_le ok)
  obtain ⟨B,cB,hB,width⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,ok⟩)
  have ne : B.Nonempty := card_pos.mp (by omega)
  let m := B.min' ne
  let C := B.image (fun x => x-m)
  have cC : C.card = k := (card_image_of_injective _ (by
    intro x y h
    change x-m = y-m at h
    omega)).trans cB
  by_contra! h
  have sub : C ⊆ Ico (0 : ℤ) (2*d) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have l : m ≤ x := min'_le _ _ hx
    have u := width x hx m (min'_mem _ _)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨p,hp,_,full⟩ := block C sub cC
  obtain ⟨r,hr⟩ := hB p hp
  have pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨a,ha,hd⟩ := full ((r-m)%p) (Int.emod_nonneg _ pos.ne') (Int.emod_lt_of_pos _ pos)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  apply hr x hx
  rw [Int.emod_def] at hd
  have e : x-r = (x-m-((r-m) - (p : ℤ)*((r-m)/p))) - (p : ℤ)*((r-m)/p) := by ring
  rw [e]
  exact dvd_sub hd (dvd_mul_right (p : ℤ) ((r-m)/p))

theorem main : H1 → H2 → OMA.R_oeis_a227156_R1.H2 := by
  intro _ h n hn
  obtain ⟨t,d,k,hk,eq,_,a,b⟩ := h n hn
  refine ⟨t,k,hk,?_⟩
  rw [certify d k hk a b]
  omega

end
end OMA.R_oeis_a227156_R1_H2_R1
