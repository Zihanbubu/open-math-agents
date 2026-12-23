import OMAStatements.S_oeis_a104163
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a104163_R1
open Finset OMA.S_oeis_a104163
open scoped Classical
noncomputable section

-- A two-dimensional sifted set and two one-sided divisor sums.
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let X := 2^(3*k)
  let W := (Ico X (2*X)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ 6*n+1 ∨ p ∣ 4*n+1 → 2^k < p
  3*X < k^2 * W.card

def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let X := 2^(3*k)
  let W := (Ico X (2*X)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ 6*n+1 ∨ p ∣ 4*n+1 → 2^k < p
  let T := (Ioc (2^k) (Nat.sqrt (12*X))).filter Nat.Prime
  2*k^2 * (∑ p ∈ T, (W.filter fun n => p^2 ≤ 6*n+1 ∧ p ∣ 6*n+1).card) ≤ 3*X

def H3 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let X := 2^(3*k)
  let W := (Ico X (2*X)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ 6*n+1 ∨ p ∣ 4*n+1 → 2^k < p
  let T := (Ioc (2^k) (Nat.sqrt (12*X))).filter Nat.Prime
  2*k^2 * (∑ p ∈ T, (W.filter fun n => p^2 ≤ 4*n+1 ∧ p ∣ 4*n+1).card) ≤ 3*X

private theorem med {k x X : ℕ} (hx : 1 < x) (hi : x ≤ 12*X)
    (hr : ∀ p : ℕ, p.Prime → p ∣ x → 2^k < p) (hn : ¬ x.Prime) :
    ∃ p ∈ (Ioc (2^k) (Nat.sqrt (12*X))).filter Nat.Prime, p^2 ≤ x ∧ p ∣ x := by
  have pr := Nat.minFac_prime (by omega : x ≠ 1)
  have dv := Nat.minFac_dvd x
  have sq := Nat.minFac_sq_le_self (by omega) hn
  have hs := Nat.le_sqrt.mpr (show x.minFac * x.minFac ≤ 12*X by
    rw [← pow_two]; exact sq.trans hi)
  exact ⟨_,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr _ pr dv,hs⟩,pr⟩,sq,dv⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a104163.main := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  let k := A+B+C+N+1
  let X := 2^(3*k)
  let W := (Ico X (2*X)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ 6*n+1 ∨ p ∣ 4*n+1 → 2^k < p
  let T := (Ioc (2^k) (Nat.sqrt (12*X))).filter Nat.Prime
  let U (p : ℕ) := W.filter fun n => p^2 ≤ 6*n+1 ∧ p ∣ 6*n+1
  let V (p : ℕ) := W.filter fun n => p^2 ≤ 4*n+1 ∧ p ∣ 4*n+1
  have a : 3*X < k^2 * W.card := hA k (by unfold k; omega)
  have b : 2*k^2 * (∑ p ∈ T, (U p).card) ≤ 3*X := hB k (by unfold k; omega)
  have c : 2*k^2 * (∑ p ∈ T, (V p).card) ≤ 3*X := hC k (by unfold k; omega)
  by_contra! none
  have cover : W ⊆ T.biUnion U ∪ T.biUnion V := by
    intro n hw
    obtain ⟨hi,hr⟩ := mem_filter.mp hw
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    have hn : N < n := lt_of_lt_of_le
      (lt_trans (show N < 3*k by unfold k; omega) (Nat.lt_two_pow_self)) lo
    by_cases hp : Nat.Prime (6*n+1)
    · have np : ¬ Nat.Prime (4*n+1) := by
        intro hh
        have := none (6*n+1) ⟨hp,by omega,by rwa [show (2*(6*n+1)+1)/3=4*n+1 by omega]⟩
        omega
      obtain ⟨p,hp',good⟩ := med (k:=k) (X:=X) (by omega) (by omega)
        (fun p h d => hr p h (Or.inr d)) np
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p,hp',mem_filter.mpr ⟨hw,good⟩⟩))
    · obtain ⟨p,hp',good⟩ := med (k:=k) (X:=X) (by omega) (by omega)
        (fun p h d => hr p h (Or.inl d)) hp
      exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨p,hp',mem_filter.mpr ⟨hw,good⟩⟩))
  have cnt : W.card ≤ (∑ p ∈ T, (U p).card) + (∑ p ∈ T, (V p).card) :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have d := Nat.mul_le_mul_left (2*k^2) cnt
  rw [Nat.mul_add] at d
  linarith only [a,b,c,d]

end
end OMA.R_oeis_a104163_R1
