import OMAReductions.R_oeis_a166040_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a166040_R1_H2_R1
open Finset OMA.S_oeis_a166040
open scoped Classical
noncomputable section

/-- Reflection for moduli congruent to three modulo four. -/
def H1 : Prop :=
  let S := fun n u : ℕ => ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (2*n+1)
  ∀ n : ℕ, Odd n → ∀ u ≤ n, S n (2*n-u) = S n u

/-- Realizing prescribed return counts on just the open first half. -/
def H2 : Prop :=
  let S := fun n u : ℕ => ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (2*n+1)
  ∀ k B : ℕ, ∃ n > B, Odd n ∧ S n n ≠ 0 ∧
    ((Ico 1 n).filter fun u => S n u = 0).card = k

theorem main : H1 → H2 → OMA.R_oeis_a166040_R1.H2 := by
  rintro reflect hits m ⟨k,rfl⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨n,big,odd,mid,num⟩ := hits k B
  let S := fun n u : ℕ => ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (2*n+1)
  let L := (Ico 1 n).filter fun u => S n u = 0
  let f := fun u : ℕ => 2*n-u
  have sym (u : ℕ) (h : u ≤ n) : S n (2*n-u) = S n u := reflect n odd u h
  have last : S n (2*n) = 0 := by simpa [S] using sym 0 (by omega)
  have low (u : ℕ) (hu : u ∈ L) : 1 ≤ u ∧ u < n ∧ S n u = 0 := by
    simpa [L,and_assoc] using hu
  have all : ((Icc 1 (2*n)).filter fun u => S n u = 0) =
      insert (2*n) (L ∪ L.image f) := by
    ext u
    constructor
    · intro hu
      obtain ⟨p,z⟩ := mem_filter.mp hu
      obtain ⟨l,r⟩ := mem_Icc.mp p
      by_cases endp : u = 2*n
      · exact mem_insert.mpr (.inl endp)
      apply mem_insert.mpr
      right
      apply mem_union.mpr
      rcases lt_trichotomy u n with lt|eq|gt
      · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,lt⟩,z⟩)
      · subst u; exact (mid z).elim
      · have h := sym (2*n-u) (by omega)
        rw [show 2*n-(2*n-u) = u by omega] at h
        exact .inr (mem_image.mpr ⟨2*n-u,mem_filter.mpr
          ⟨mem_Ico.mpr (by omega),h.symm.trans z⟩,by unfold f;omega⟩)
    · intro hu
      apply mem_filter.mpr
      rcases mem_insert.mp hu with eq|h
      · subst u; exact ⟨mem_Icc.mpr (by omega),last⟩
      rcases mem_union.mp h with h|h
      · obtain ⟨a,b,c⟩ := low _ h
        exact ⟨mem_Icc.mpr (by omega),c⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨a,b,c⟩ := low _ hv
      exact ⟨mem_Icc.mpr (by unfold f; omega),(sym v b.le).trans c⟩
  have high (u : ℕ) (hu : u ∈ L.image f) : n < u ∧ u < 2*n := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have := low v hv
    unfold f
    omega
  have dis : Disjoint L (L.image f) := by
    exact disjoint_left.mpr fun u a b => (low u a).2.1.not_ge (high u b).1.le
  have out : 2*n ∉ L ∪ L.image f := by
    intro h
    rcases mem_union.mp h with h|h
    · have := low _ h; omega
    · have := high _ h; omega
  have card : (L.image f).card = L.card := by
    apply card_image_iff.mpr
    intro u hu v hv eq
    have := low u hu
    have := low v hv
    unfold f at eq
    omega
  apply big.not_ge
  apply cap
  change ((Icc 1 (2*n)).filter fun u => S n u = 0).card = 2*k+1
  rw [all,card_insert_of_notMem out,card_union_of_disjoint dis,card]
  change L.card = k at num
  omega

end
end OMA.R_oeis_a166040_R1_H2_R1
