import OMAReductions.R_oeis_a361314_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a361314_R1_H2_R1
open Finset OMA.S_oeis_a361314
open scoped Classical
noncomputable section

/- H1 tests against one frozen list per block. H2 forgets the prime and
   counts collisions even with future sums in the same short block. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    (∀ N : ℕ, ∃ k, N ≤ k ∧ p ∣ (terms k).getD 0 0 + (terms k).getD 1 0) →
    ∀ m : ℕ, 1 ≤ m → p ∣ m → ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      n^2 ≤ C * ((Ico (n^4) (n^4+n^2)).filter fun k =>
        p ∣ (terms k).getD 0 0 + (terms k).getD 1 0 ∧
        m + (terms k).getD 0 0 ∉ pastSums (terms (n^4))).card

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
    C * ((Ico (n^4) (n^4+n^2)).filter fun k =>
        m + (terms k).getD 0 0 ∈ (Ico (n^4) (n^4+n^2)).image
          (fun j => (terms j).getD 0 0 + (terms j).getD 1 0)).card < n^2

lemma step_sums (j : ℕ) :
    pastSums (terms (j+1)) =
      ((terms (j+1)).getD 0 0 + (terms (j+1)).getD 1 0) :: pastSums (terms j) := by
  have len := OMA.R_oeis_a361314_R1.terms_length j
  rw [terms]
  cases ht : terms j with
  | nil => rw [ht] at len; simp at len
  | cons x l => rfl

lemma separate (b k z : ℕ) (le : b ≤ k) (hit : z ∈ pastSums (terms k))
    (old : z ∉ pastSums (terms b)) :
    ∃ j, b < j ∧ j ≤ k ∧ z = (terms j).getD 0 0 + (terms j).getD 1 0 := by
  induction k, le using Nat.le_induction with
  | base => exact (old hit).elim
  | succ k hk ih =>
    rw [step_sums, List.mem_cons] at hit
    rcases hit with h | h
    · exact ⟨k+1,by omega,le_rfl,h⟩
    obtain ⟨j,l,r,s⟩ := ih h
    exact ⟨j,l,by omega,s⟩

theorem main : H1 → H2 → OMA.R_oeis_a361314_R1.H2 := by
  intro plenty sparse p hp recurs m hm pm N
  obtain ⟨C,hC⟩ := plenty p hp recurs m hm pm
  obtain ⟨B,hB⟩ := sparse m hm C
  obtain ⟨n,hn,lo⟩ := hC (B+N+1)
  have hi := hB n (by omega)
  have n4 : N ≤ n^4 := (show N ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
  by_contra! none
  apply (not_le_of_gt hi)
  apply le_trans lo
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro k hk
  obtain ⟨win,div,old⟩ := mem_filter.mp hk
  obtain ⟨l,r⟩ := mem_Ico.mp win
  obtain ⟨j,a,b,c⟩ := separate _ _ _ l (none k (by omega) div) old
  exact mem_filter.mpr ⟨win, mem_image.mpr ⟨j,mem_Ico.mpr ⟨a.le,by omega⟩,c.symm⟩⟩

end
end OMA.R_oeis_a361314_R1_H2_R1
