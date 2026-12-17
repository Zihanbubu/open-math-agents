import OMAReductions.R_oeis_a050472_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a050472_R1_H1_R1
open Finset OMA.S_oeis_a050472
open scoped Classical
noncomputable section

/- Take t=4n+3, p=2t-1, q=(3t+1)/2 and r=6t-1.
   Then tr=2pq+1 and t+r=2(p+q). First sieve the two
   smaller forms and then control the two losses independently. -/
private def rows (x : ℕ) := (Icc x (2*x)).filter fun n =>
  (4*n+3).Prime ∧ (6*n+5).Prime ∧
  (8*n+5)^2 < (8*n+5).minFac^5 ∧ (24*n+17)^2 < (24*n+17).minFac^5

private def loss (x a b : ℕ) :=
  (rows x).filter fun n => (a*n+b).minFac^2 ≤ a*n+b

private lemma make (n : ℕ) (hn : 0 < n)
    (ht : Nat.Prime (4*n+3)) (hq : Nat.Prime (6*n+5))
    (hp : Nat.Prime (8*n+5)) (hr : Nat.Prime (24*n+17)) :
    P ((8*n+5)*(6*n+5)*2) := by
  refine ⟨by nlinarith, ?_⟩
  have hc := Nat.coprime_of_lt_prime (by omega : 6*n+5 ≠ 0) (by omega) hp
  have hu := Nat.coprime_of_lt_prime (by omega : 4*n+3 ≠ 0) (by omega) hr
  have hv := (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).mul_left
    (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hq)
  rw [show (8*n+5)*(6*n+5)*2+1 = (24*n+17)*(4*n+3) by ring,
    Nat.totient_mul hv, Nat.totient_mul hc, Nat.totient_mul hu, Nat.totient_prime hp,
    Nat.totient_prime hq, Nat.totient_prime ht, Nat.totient_prime hr, Nat.totient_prime Nat.prime_two]
  rw [show 8*n+5-1=8*n+4 by omega,show 6*n+5-1=6*n+4 by omega,
    show 24*n+17-1=24*n+16 by omega,show 4*n+3-1=4*n+2 by omega]
  ring

def H1 : Prop := ∀ B : ℕ, ∃ x > B, (rows x).Nonempty

def H2 : Prop := ∃ B : ℕ, ∀ x > B, 5 * (loss x 8 5).card ≤ 2 * (rows x).card

def H3 : Prop := ∃ B : ℕ, ∀ x > B, 5 * (loss x 24 17).card ≤ 2 * (rows x).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a050472_R1.H1 := by
  rintro h1 ⟨A,ha⟩ ⟨B,hb⟩
  apply Set.infinite_of_forall_exists_gt
  intro t
  obtain ⟨x,hx,hs⟩ := h1 (t+A+B)
  have h := card_union_le (loss x 8 5) (loss x 24 17)
  have hl := ha x (by omega)
  have hr := hb x (by omega)
  have hp := card_pos.mpr hs
  have hn : ¬ rows x ⊆ loss x 8 5 ∪ loss x 24 17 := by
    intro hh
    have := card_le_card hh
    omega
  obtain ⟨n,hrow,hout⟩ := not_subset.mp hn
  obtain ⟨hi,ht,hq,_⟩ := mem_filter.mp hrow
  have hnx := (mem_Icc.mp hi).1
  have p : Nat.Prime (8*n+5) := by
    by_contra hc
    exact hout (mem_union_left _ (mem_filter.mpr ⟨hrow,Nat.minFac_sq_le_self (by omega) hc⟩))
  have r : Nat.Prime (24*n+17) := by
    by_contra hc
    exact hout (mem_union_right _ (mem_filter.mpr ⟨hrow,Nat.minFac_sq_le_self (by omega) hc⟩))
  exact ⟨_,make n (by omega) ht hq p r,by nlinarith⟩

end
end OMA.R_oeis_a050472_R1_H1_R1

