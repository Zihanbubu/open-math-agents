import OMAStatements.S_oeis_a191458
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a191458_R1
open Finset OMA.S_oeis_a191458
open scoped Classical
noncomputable section

private theorem local_test (q : ℕ) (hq : q.Prime) :
    ∃ t : ℕ, ∀ x : ℕ, x < 12 → ¬ q ∣ x^2+x+t := by
  have first (x : ℕ) (hx : x < 12) : (x^2+x+17).Prime := by
    interval_cases x <;> norm_num
  have second (x : ℕ) (hx : x < 12) : (x^2+x+41).Prime := by
    interval_cases x <;> norm_num
  by_cases e : q = 47
  · subst q
    refine ⟨1, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  by_cases a : ∃ x : ℕ, x < 12 ∧ q ∣ x^2+x+17
  · obtain ⟨x,hx,d⟩ := a
    have e₁ := (Nat.prime_dvd_prime_iff_eq hq (first x hx)).mp d
    refine ⟨41, fun y hy b => ?_⟩
    have e₂ := (Nat.prime_dvd_prime_iff_eq hq (second y hy)).mp b
    have lx : x^2+x+17 ∈ ({17,19,23,29,37,47,59,73,89,107,127,149} : Finset ℕ) := by
      interval_cases x <;> decide
    rw [← e₁,e₂] at lx
    rw [e₂] at e
    interval_cases y <;> norm_num at lx
    norm_num at e
  · exact ⟨17, fun x hx d => a ⟨x,hx,d⟩⟩

def H1 : Prop := ∀ L : ℕ, ∃ B : ℕ, L < B ∧
  ((Icc (B^100) (2*B^100)).filter fun t =>
    ∀ x : ℕ, x < 12 → B^49 < (x^2+x+t).minFac).Nonempty

def H2 : Prop := ∃ L : ℕ, ∀ B : ℕ, L < B →
  let S := (Icc (B^100) (2*B^100)).filter fun t =>
    ∀ x : ℕ, x < 12 → B^49 < (x^2+x+t).minFac
  ∀ x : ℕ, x < 12 → 13 * (S.filter fun t =>
    ∃ q : ℕ, q.Prime ∧ B^49 < q ∧ q^2 ≤ 2*B^100+132 ∧ q ∣ x^2+x+t).card ≤ S.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191458.main := by
  intro survive thin
  obtain ⟨L,thin⟩ := thin
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨B,hB,non⟩ := survive (L+M+2)
  let S := (Icc (B^100) (2*B^100)).filter fun t =>
    ∀ x : ℕ, x < 12 → B^49 < (x^2+x+t).minFac
  let D := fun x : ℕ => S.filter fun t =>
    ∃ q : ℕ, q.Prime ∧ B^49 < q ∧ q^2 ≤ 2*B^100+132 ∧ q ∣ x^2+x+t
  have pos : 0 < S.card := card_pos.mpr non
  have sm : 13 * ((range 12).biUnion D).card ≤ 12 * S.card := by
    calc
      _ ≤ 13 * ∑ x ∈ range 12, (D x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _x ∈ range 12, S.card := by
        rw [mul_sum]
        exact sum_le_sum (fun x hx => thin B (by omega) x (mem_range.mp hx))
      _ = _ := by simp
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ((range 12).biUnion D).card < S.card by omega)
  obtain ⟨it,rough⟩ := mem_filter.mp ht
  obtain ⟨lo,hi⟩ := mem_Icc.mp it
  have bt : B ≤ t := le_trans (Nat.le_self_pow (by decide : 100 ≠ 0) B) lo
  have ok (x : ℕ) (hx : x < 12) : (x^2+x+t).Prime := by
    by_contra hc
    have lt : 1 < x^2+x+t := by omega
    have bound : x^2+x+t ≤ 2*B^100+132 := by nlinarith
    apply hn
    exact mem_biUnion.mpr ⟨x,mem_range.mpr hx,mem_filter.mpr ⟨ht,_,
      Nat.minFac_prime (by omega : x^2+x+t ≠ 1),rough x hx,
      le_trans (Nat.minFac_sq_le_self (by omega) hc) bound,Nat.minFac_dvd _⟩⟩
  exact ⟨t,⟨by simpa using ok 0 (by decide),fun x _ h => ok x (by omega)⟩,by omega⟩

end
end OMA.R_oeis_a191458_R1
