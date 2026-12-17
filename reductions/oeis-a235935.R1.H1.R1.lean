import OMAReductions.R_oeis_a235935_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a235935_R1_H1_R1
open Finset OMA.S_oeis_a235935
open scoped Classical
noncomputable section

private theorem edge {p q : ℕ} (hq : q.Prime) (h : (p+q-1).Prime)
    (rank : Nat.count Nat.Prime (p+q-1) = p-1) : f p = q := by
  have := hq.two_le
  unfold f prime
  rw [← rank,Nat.nth_count h]
  omega

/-- Marginal prime-rank counts, without a joint condition. -/
def H1 : Prop :=
  let E := fun p q : ℕ => (p+q-1).Prime ∧ Nat.count Nat.Prime (p+q-1) = p-1
  let L := fun N : ℕ => (range N).filter fun q => q.Prime ∧
    ∃ p : ℕ, 13 ≤ p ∧ p.Prime ∧ E p q
  let R := fun N : ℕ => (range N).filter fun q => q.Prime ∧
    ∃ r : ℕ, r.Prime ∧ E q r
  ∀ K : ℕ, ∃ N : ℕ, K*N < (L N).card * (R N).card

/-- Overlap at least half the independent prediction, up to
a bounded additive loss in the size of the intersection. -/
def H2 : Prop :=
  let E := fun p q : ℕ => (p+q-1).Prime ∧ Nat.count Nat.Prime (p+q-1) = p-1
  let L := fun N : ℕ => (range N).filter fun q => q.Prime ∧
    ∃ p : ℕ, 13 ≤ p ∧ p.Prime ∧ E p q
  let R := fun N : ℕ => (range N).filter fun q => q.Prime ∧
    ∃ r : ℕ, r.Prime ∧ E q r
  ∃ C : ℕ, ∀ N : ℕ, (L N).card * (R N).card ≤
    (2 * (L N ∩ R N).card + C)*N

theorem main : H1 → H2 → OMA.R_oeis_a235935_R1.H1 := by
  intro many overlap
  by_contra h
  have fin : {p : ℕ | 13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime}.Finite :=
    Set.not_infinite.mp h
  obtain ⟨B,cap⟩ := (fin.image f).bddAbove
  obtain ⟨C,bound⟩ := overlap
  obtain ⟨N,large⟩ := many (2*(B+1)+C)
  let E := fun p q : ℕ => (p+q-1).Prime ∧ Nat.count Nat.Prime (p+q-1) = p-1
  let L := fun N : ℕ => (range N).filter fun q => q.Prime ∧
    ∃ p : ℕ, 13 ≤ p ∧ p.Prime ∧ E p q
  let R := fun N : ℕ => (range N).filter fun q => q.Prime ∧
    ∃ r : ℕ, r.Prime ∧ E q r
  have size : (L N ∩ R N).card ≤ B+1 := by
    rw [← card_range (B+1)]
    apply card_le_card
    intro q hq
    obtain ⟨hl,hr⟩ := mem_inter.mp hq
    obtain ⟨_,qp,p,lo,pp,lp,le⟩ := mem_filter.mp hl
    obtain ⟨_,_,r,rp,rq,re⟩ := mem_filter.mp hr
    have a1 := edge qp lp le
    have a2 := edge rp rq re
    have met : 13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime := by
      rw [a1,a2]
      exact ⟨lo,pp,qp,rp⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (cap ⟨p,met,a1⟩))
  exact large.not_ge ((bound N).trans
    (Nat.mul_le_mul_right N (show 2 * (L N ∩ R N).card + C ≤ 2*(B+1)+C by omega)))

end
end OMA.R_oeis_a235935_R1_H1_R1
