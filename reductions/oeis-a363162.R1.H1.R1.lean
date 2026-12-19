import OMAReductions.R_oeis_a363162_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a363162_R1_H1_R1
open Finset OMA.S_oeis_a363162
open scoped Classical
noncomputable section

open OMA.R_oeis_a363162_R1 (a_next a_inj next_terms)

/- Low-factor values need only stay in a short enlargement of the prefix.
   Higher-factor values may go arbitrarily far, with an exceptional-count budget. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n ≥ B, ∀ i ∈ Icc 1 n, (a i).primeFactors.card ≤ 3 →
    a i ≤ n + Nat.primeCounting n / 2

def H2 : Prop :=
  ∃ B : ℕ, ∀ n ≥ B,
    4 * ((Icc 1 n).filter fun i =>
      4 ≤ (a i).primeFactors.card ∧ n < a i).card ≤ Nat.primeCounting n

lemma prime_near (ha : H1) (hb : H2) (N : ℕ) :
    ∃ i : ℕ, N+3 ≤ i ∧ (a i).Prime := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := Filter.eventually_atTop.1
    (Nat.tendsto_primeCounting.eventually (Filter.eventually_ge_atTop (4*(N+5))))
  obtain ⟨n,hn,hl⟩ := ha (B+C)
  have big : 4*(N+5) ≤ Nat.primeCounting n := hC n (by omega)
  let D := (Icc 1 n).filter fun i => 4 ≤ (a i).primeFactors.card ∧ n < a i
  have dh : 4 * D.card ≤ Nat.primeCounting n := hB n (by omega)
  let S := (Icc 1 n) \ (D ∪ range (N+3))
  have lower : n ≤ S.card + D.card + (N+3) := by
    have a1 := le_card_sdiff (D ∪ range (N+3)) (Icc 1 n)
    have a2 := card_union_le D (range (N+3))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at a1
    rw [card_range] at a2
    dsimp only [S]
    omega
  have inj : Set.InjOn a ↑S := by
    intro i hi j hj eq
    have hi' := (mem_Icc.mp (mem_sdiff.mp hi).1).1
    have hj' := (mem_Icc.mp (mem_sdiff.mp hj).1).1
    rcases lt_trichotomy i j with lt | eq' | gt
    · exact (a_inj hi' lt eq).elim
    · exact eq'
    · exact (a_inj hj' gt eq.symm).elim
  by_contra! none
  have disj : Disjoint (S.image a) (Nat.primesLE n) := by
    rw [disjoint_left]
    intro x hx px
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have lo := (mem_sdiff.mp hi).2
    have pi : (a i).Prime := (Nat.mem_primesLE.mp px).2
    exact none i (by
      by_contra! h
      exact lo (mem_union_right _ (mem_range.mpr h))) pi
  have inc : S.image a ∪ Nat.primesLE n ⊆ range (n + Nat.primeCounting n / 2 + 1) := by
    intro x hx
    rw [mem_range]
    rcases mem_union.mp hx with a1 | a2
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp a1
      have r := (mem_sdiff.mp hi).1
      by_cases h4 : (a i).primeFactors.card ≤ 3
      · exact Nat.lt_succ_of_le (hl i r h4)
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_union_left _
        (mem_filter.mpr ⟨r, by omega, by omega⟩))
    · have := (Nat.mem_primesLE.mp a2).1
      omega
  have count := card_le_card inc
  rw [card_union_of_disjoint disj, card_image_of_injOn inj,
    Nat.primesLE_card_eq_primeCounting, card_range] at count
  omega

theorem main : H1 → H2 → OMA.R_oeis_a363162_R1.H1 := by
  intro ha hb N
  obtain ⟨i,hi,prime⟩ := prime_near ha hb N
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+3 := ⟨i-3,by omega⟩
  rw [a_next] at prime
  refine ⟨k,by omega,?_⟩
  rw [← (next_terms k).2.2, prime.primeFactors, card_singleton]

end
end OMA.R_oeis_a363162_R1_H1_R1
