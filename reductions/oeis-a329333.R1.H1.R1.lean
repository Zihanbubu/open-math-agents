import OMAReductions.R_oeis_a329333_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a329333_R1_H1_R1
open Finset OMA.S_oeis_a329333
open scoped Classical
noncomputable section

open OMA.R_oeis_a329333_R1 (a_injective next_terms a_next)

/- Neither estimate mentions a test value or a shifted prime.
   It suffices to bound the spread along a subsequence. -/
def H1 : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ i < n, 10 * a i < 11 * n

def H2 : Prop := ∃ B : ℕ, ∀ n ≥ B,
  5 * ((range n).filter fun i => Odd (a i) ∧ Odd (a (i+1))).card ≤ n

lemma edges (x y z m : ℕ) (hx : Even x) (hz : Even z) (hm : Even m)
    (ok : oddPrimes x y z = 1) :
    oddPrimes x y m = 1 ∨ oddPrimes y z m = 1 := by
  have xz := Nat.not_odd_iff_even.mpr (hx.add hz)
  have xm := Nat.not_odd_iff_even.mpr (hx.add hm)
  have zm := Nat.not_odd_iff_even.mpr (hz.add hm)
  by_cases hxy : (x+y).Prime ∧ Odd (x+y) <;>
    by_cases hyz : (y+z).Prime ∧ Odd (y+z) <;>
    by_cases hym : (y+m).Prime ∧ Odd (y+m) <;>
    simp [oddPrimes, xz, xm, zm, hxy, hyz, hym] at *

lemma isolated (ha : H1) (hb : H2) (N : ℕ) :
    ∃ k ≥ N, Even (a k) ∧ Even (a (k+2)) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨n,hn,hs⟩ := ha (B + 20*(N+3))
  let E := (range n).filter fun i => Even (a i)
  let D := (range n).filter fun i => Odd (a i) ∧ Odd (a (i+1))
  have hd : 5 * D.card ≤ n := hB n (by omega)
  have he : E.card ≤ (11*n+19)/20 := by
    let g := fun i => a i / 2
    have hi : Set.InjOn g ↑E := by
      intro i hi j hj heq
      have pi := Nat.even_iff.mp (mem_filter.mp hi).2
      have pj := Nat.even_iff.mp (mem_filter.mp hj).2
      apply a_injective
      change a i / 2 = a j / 2 at heq
      omega
    have sub : E.image g ⊆ range ((11*n+19)/20) := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have := hs i (mem_range.mp (mem_filter.mp hi).1)
      rw [mem_range]
      dsimp [g]
      omega
    simpa only [card_image_of_injOn hi, card_range] using card_le_card sub
  by_contra! h
  have cover : range n ⊆ E ∪ D ∪ D.image Nat.succ ∪ range (N+1) ∪ {n-1} := by
    intro i hi
    have ilt := mem_range.mp hi
    simp only [mem_union, mem_singleton, mem_range]
    by_cases last : i = n-1
    · exact Or.inr last
    left
    by_cases small : i < N+1
    · exact Or.inr small
    left
    by_cases ei : Even (a i)
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hi,ei⟩))
    have oi := Nat.not_even_iff_odd.mp ei
    by_cases ep : Even (a (i-1))
    · have onext : Odd (a (i+1)) := by
        have q := h (i-1) (by omega) ep
        rw [show i-1+2 = i+1 by omega] at q
        exact Nat.not_even_iff_odd.mp q
      exact Or.inl (Or.inr (mem_filter.mpr ⟨hi,oi,onext⟩))
    right
    refine mem_image.mpr ⟨i-1, mem_filter.mpr ⟨mem_range.mpr (by omega),
      Nat.not_even_iff_odd.mp ep, ?_⟩, by omega⟩
    rwa [show i-1+1 = i by omega]
  have count := card_le_card cover
  rw [card_range] at count
  have upper : (E ∪ D ∪ D.image Nat.succ ∪ range (N+1) ∪ {n-1}).card ≤
      E.card + D.card + D.card + (N+1) + 1 := by
    apply (card_union_le _ _).trans
    rw [card_singleton]
    refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
    rw [card_range]
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_image_le)) _
  omega

theorem main : H1 → H2 → OMA.R_oeis_a329333_R1.H1 := by
  intro ha hb m hm N
  obtain ⟨k,hk,x,z⟩ := isolated ha hb N
  have ok := (next_terms k).2
  rw [← a_next] at ok
  rcases edges _ _ _ _ x z hm ok with h | h
  · exact ⟨k,hk,h⟩
  · exact ⟨k+1,by omega,h⟩

end
end OMA.R_oeis_a329333_R1_H1_R1
