import OMAStatements.S_oeis_a186312
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a186312_R1
open Finset OMA.S_oeis_a186312
open scoped Classical
noncomputable section

-- T is one-based. The first inequality also rules out the zero fallback of Nat.nth.
def H1 : Prop := ∀ n : ℕ, 0 < n → 2*twinPrime (n+1) < twinPrime (2*n+1)
def H2 : Prop := ∀ j : ℕ, 3 ≤ j → twinPrime (j + j/3) ≤ 2*twinPrime j

theorem many (h : H1) : (Set.ofPred LowerTwinPrime).Infinite := by
  intro hf
  let n := hf.toFinset.card + 1
  have zero : twinPrime (2*n+1) = 0 := by
    unfold twinPrime
    exact Nat.nth_eq_zero.mpr (Or.inr ⟨hf,by unfold n; omega⟩)
  have := h n (by unfold n; omega)
  omega

theorem difference (x : ℕ) : halfIntervalCount x =
    Nat.count LowerTwinPrime (x+1) - Nat.count LowerTwinPrime (x/2+1) := by
  let F (b : ℕ) := (range b).filter LowerTwinPrime
  have e : {p : ℕ | LowerTwinPrime p ∧ x < 2*p ∧ p ≤ x} =
      ↑(F (x+1) \ F (x/2+1)) := by
    ext p
    simp only [Set.mem_ofPred_eq,mem_coe,mem_sdiff,F,mem_filter,mem_range]
    by_cases h : LowerTwinPrime p <;> simp [h]
    omega
  have sub : F (x/2+1) ⊆ F (x+1) := by
    intro y m
    obtain ⟨hy,pr⟩ := mem_filter.mp m
    have := mem_range.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  unfold halfIntervalCount
  rw [e,Set.ncard_coe_finset,card_sdiff_of_subset sub, Nat.count_eq_card_filter_range,
    Nat.count_eq_card_filter_range]

theorem reaches (inf : (Set.ofPred LowerTwinPrime).Infinite) (x j : ℕ) (pos : 0 < j) :
    twinPrime j ≤ x ↔ j ≤ Nat.count LowerTwinPrime (x+1) := by
  unfold twinPrime
  have h := Nat.count_le_iff_le_nth (a:=x+1) (b:=j-1) inf
  omega

theorem upper (inf : (Set.ofPred LowerTwinPrime).Infinite) (h : H2) (n : ℕ) (hn : 0<n)
    (x : ℕ) (hx : x ≥ twinPrime (4*n)-1) : n ≤ halfIntervalCount x := by
  let j := Nat.count LowerTwinPrime (x/2+1)
  rw [difference]
  change n ≤ Nat.count LowerTwinPrime (x+1) - j
  by_cases big : 3*n ≤ j
  · have lo := (reaches inf (x/2) j (by omega)).mpr le_rfl
    have hi := h j (by omega)
    have c := (reaches inf x (j+j/3) (by omega)).mp (by omega)
    omega
  · have lo := Nat.count_nth_of_infinite inf (4*n-1)
    unfold twinPrime at hx
    have c := Nat.count_monotone LowerTwinPrime
      (show Nat.nth LowerTwinPrime (4*n-1) ≤ x+1 by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186312.main := by
  intro low high n hn
  have inf := many low
  let S := {r : ℕ | ∀ x ≥ r, n ≤ halfIntervalCount x}
  have h : twinPrime (4*n)-1 ∈ S := upper inf high n hn
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨_,h⟩
  have ub : sInf S ≤ twinPrime (4*n)-1 := Nat.sInf_le h
  have big : 0 < twinPrime (4*n) := by
    have m := Nat.nth_strictMono inf (show 0 < 4*n-1 by omega)
    unfold twinPrime
    omega
  refine ⟨sInf S,⟨hs,fun _ ht => Nat.sInf_le ht⟩, ?_, by omega⟩
  by_contra! le
  let x := max (twinPrime (2*n)) (2*twinPrime (n+1))
  have hm : twinPrime (2*n) < twinPrime (2*n+1) := by
    unfold twinPrime
    exact Nat.nth_strictMono inf (by omega)
  have t := low n hn
  have lt : x < twinPrime (2*n+1) := max_lt hm t
  have y := hs x (le.trans (le_max_left ..))
  rw [difference] at y
  have c := (reaches inf (x/2) (n+1) (by omega)).mp (by unfold x; omega)
  have d := mt (reaches inf x (2*n+1) (by omega)).mpr (not_le_of_gt lt)
  omega

end
end OMA.R_oeis_a186312_R1
