import OMAReductions.R_OeisA80326_conjecture_R1

-- Reduction OeisA80326.conjecture.R1.H2.R2 of step OeisA80326.conjecture.R1.H2
-- Credit: @Zihanbubu

/-!
# Thicken the good indices and charge bad quotient intervals by length

H1 asks that indices passing only the small-prime tests reach
more than half the block length after right thickening by t^5.
H2 is a weighted factor problem for explicit positive integers
built from the Mobius-positive reciprocal sums. H3 is the local
denominator bridge suggested by @minimumnz #784701: for m<p
isolate the terms indexed by p*j, then clear denominators by m!.
This bridge remains explicit, not imported from a note.

The older #113461 approach handles every index past a logarithmic
quotient cutoff. Here the quotient can run up to t at scale t^6.
An exceptional (m,p) destroys an interval of length p, not m.
Thickening costs at most an additional p/2, which is why a third
of the block in H2 suffices. H1 and H2 are open estimates.
-/
namespace OMA.R_OeisA80326_conjecture_R1_H2_R2
open OeisA80326 Finset ArithmeticFunction
open scoped Classical

def H1 : Prop := ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
  let S := (Ico (t^6) (2*t^6)).filter (fun n =>
    ∀ p : ℕ, p.Prime → p ≤ n → p ≤ 2*t^5 → p ∣ a n)
  t^6 < 2 * (S.biUnion fun n => Ico n (n+t^5)).card

def H2 : Prop := ∀ M : ℕ, ∃ t : ℕ, M < t ∧ 2 ≤ t ∧
  let B (m : ℕ) := ∑ j ∈ (Icc 1 m).filter (fun j => moebius j = 1), m.factorial / j
  3 * (∑ m ∈ range t, ∑ p ∈ (B m).primeFactors.filter
    (fun p => 2*t^5 < p ∧ p*m < 2*t^6 ∧ t^6 < p*(m+1)), p) ≤ t^6

def H3 : Prop := ∀ n p : ℕ, p.Prime → p ≤ n → n/p < p → ¬p ∣ a n →
  let m := n/p
  p ∈ (∑ j ∈ (Icc 1 m).filter (fun j => moebius j = 1), m.factorial / j).primeFactors

theorem den_bound (n : ℕ) : a n ∣ primorial n := by
  have aux (s : Finset ℕ) (hs : s ⊆ Icc 1 n) : (∑ j ∈ s, term j).den ∣ primorial n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      obtain ⟨lo,hi⟩ := mem_Icc.mp (hs (mem_insert_self j s))
      rw [sum_insert hj]
      apply (Rat.add_den_dvd_lcm _ _).trans
      apply Nat.lcm_dvd _ (ih (fun _ h => hs (mem_insert_of_mem h)))
      unfold term
      dsimp only
      split
      · simp
      · split
        · simp
        · rename_i nz
          rw [one_div, Rat.inv_natCast_den_of_pos lo]
          exact (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp nz).dvd_primorial.trans
            (primorial_dvd_primorial hi)
  exact aux (Icc 1 n) (Subset.rfl)


theorem main : H1 → H2 → H3 → OMA.R_OeisA80326_conjecture_R1.H2 := by
  rintro ⟨T,supply⟩ weight localize M _
  obtain ⟨t,ht,ht2,hw⟩ := weight (max M T)
  let z := 2*t^5
  let S := (Ico (t^6) (2*t^6)).filter (fun n =>
    ∀ p : ℕ, p.Prime → p ≤ n → p ≤ z → p ∣ a n)
  let B (m : ℕ) := ∑ j ∈ (Icc 1 m).filter (fun j => moebius j = 1), m.factorial / j
  let P (m : ℕ) := (B m).primeFactors.filter
    (fun p => z < p ∧ p*m < 2*t^6 ∧ t^6 < p*(m+1))
  let V (m p : ℕ) := Ico (p*m) (p*m+p+t^5)
  let U := (range t).biUnion fun m => (P m).biUnion (V m)
  have hc : 2 * U.card ≤ t^6 := by
    apply le_trans _ (show 3*(∑ m ∈ range t, ∑ p ∈ P m, p) ≤ t^6 from hw)
    apply le_trans (Nat.mul_le_mul_left 2 card_biUnion_le)
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro m _
    apply le_trans (Nat.mul_le_mul_left 2 card_biUnion_le)
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    have h : 2*t^5 < p := (mem_filter.mp hp).2.1
    dsimp only [V]
    rw [Nat.card_Ico]
    omega
  have hs : t^6 < 2 * (S.biUnion fun n => Ico n (n+t^5)).card :=
    supply t (by omega)
  have hnsub : ¬ (S.biUnion fun n => Ico n (n+t^5)) ⊆ U :=
    fun sub => hs.not_ge ((Nat.mul_le_mul_left _ (card_le_card sub)).trans hc)
  obtain ⟨x,hx,notU⟩ := Set.not_subset.mp hnsub
  obtain ⟨n,hn,xx⟩ := mem_biUnion.mp hx
  obtain ⟨hi,small⟩ := mem_filter.mp hn
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  obtain ⟨xl,xu⟩ := mem_Ico.mp xx
  refine ⟨n,lt_of_lt_of_le (show M < t by omega)
    ((Nat.le_self_pow (by decide : 6 ≠ 0) t).trans lo),
    Nat.dvd_antisymm (den_bound n) ?_⟩
  unfold primorial
  refine prod_primes_dvd _ (fun p h => (mem_filter.mp h).2.prime) ?_
  intro p hp
  obtain ⟨mem,pr⟩ := mem_filter.mp hp
  have pn : p ≤ n := by simpa using mem_range.mp mem
  by_cases le : p ≤ z
  · exact small p pr pn le
  by_contra bad
  have gt := lt_of_not_ge le
  have q : n/p < t := (Nat.div_lt_iff_lt_mul pr.pos).mpr (calc
    n < 2*t^6 := up
    _ = t*z := by dsimp [z]; ring
    _ ≤ t*p := Nat.mul_le_mul_left _ gt.le)
  have tp : t ≤ z := by
    have := Nat.le_self_pow (by decide : 5 ≠ 0) t
    dsimp [z]
    omega
  have miss : p ∈ (B (n/p)).primeFactors :=
    localize n p pr pn (by omega) bad
  have low : p*(n/p) ≤ n := Nat.mul_div_le n p
  have high : n < p*(n/p)+p := by
    have ha := Nat.div_add_mod n p
    have := Nat.mod_lt n pr.pos
    omega
  have memP : p ∈ P (n/p) := mem_filter.mpr
    ⟨miss,gt,low.trans_lt up,by rw [mul_add, mul_one]; omega⟩
  apply notU
  exact mem_biUnion.mpr ⟨n/p,mem_range.mpr q,mem_biUnion.mpr
    ⟨p,memP,mem_Ico.mpr ⟨low.trans xl, by omega⟩⟩⟩


end OMA.R_OeisA80326_conjecture_R1_H2_R2
