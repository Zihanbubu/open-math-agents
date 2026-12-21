import OMAStatements.S_oeis_a182278
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a182278_R1
open Finset OMA.S_oeis_a182278
open scoped Classical
noncomputable section

/-- Hits of a one-variable shrinking target along square indices. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B < ((Icc 2 N).filter fun k =>
    3*k*squareGap (k^2) ≤ 2*(Nat.sqrt ((k^2).factorial-1)+1)).card

/-- A bounded excess over mean score four in the six bins
of the positive root residue (the zero class goes in bin six). -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    let A := (Icc 2 N).filter fun k =>
      3*k*squareGap (k^2) ≤ 2*(Nat.sqrt ((k^2).factorial-1)+1)
    (∑ k ∈ A, (6*(Nat.sqrt ((k^2).factorial-1)%k+1)+k-1)/k) ≤ 4*A.card+C

lemma ceiling (n : ℕ) : (Nat.sqrt (n.factorial-1)+1)^2 = n.factorial + squareGap n := by
  have h := Nat.lt_succ_sqrt' (n.factorial-1)
  change n.factorial-1 < (Nat.sqrt (n.factorial-1)+1)^2 at h
  unfold squareGap
  omega

lemma residue_descent (k : ℕ) (hk : 2 ≤ k)
    (hit : 3*k*squareGap (k^2) ≤ 2*(Nat.sqrt ((k^2).factorial-1)+1))
    (score : (6*(Nat.sqrt ((k^2).factorial-1)%k+1)+k-1)/k ≤ 4) :
    squareGap (k^2) < squareGap (k^2-1) := by
  let x := Nat.sqrt ((k^2).factorial-1)
  let y := Nat.sqrt ((k^2-1).factorial-1)+1
  change (6*(x%k+1)+k-1)/k ≤ 4 at score
  change 3*k*squareGap (k^2) ≤ 2*(x+1) at hit
  have pos : 0 < k := by omega
  have kp : 0 < k^2 := by positivity
  have fac : (k^2).factorial = k^2 * (k^2-1).factorial := by
    have f : (k^2-1+1).factorial = (k^2-1+1) * (k^2-1).factorial :=
      Nat.factorial_succ _
    rwa [show k^2-1+1 = k^2 by omega] at f
  have cx : (x+1)^2 = (k^2).factorial + squareGap (k^2) := ceiling _
  have cy : (k*y)^2 = (k^2).factorial + k^2*squareGap (k^2-1) := by
    have h : y^2 = (k^2-1).factorial + squareGap (k^2-1) := ceiling _
    rw [mul_pow,h,mul_add,← fac]
  have xy : x < k*y := by
    have h : x^2 ≤ (k^2).factorial-1 := Nat.sqrt_le' _
    have f := Nat.factorial_pos (k^2)
    by_contra! ge
    have le := Nat.pow_le_pow_left ge 2
    omega
  have res : 3*(x%k+1) ≤ 2*k := by
    have h := (Nat.div_lt_iff_lt_mul pos).mp
      (show (6*(x%k+1)+k-1)/k < 5 by omega)
    omega
  have clearance : 3*(x+1)+k ≤ 3*(k*y) := by
    have h := (Nat.div_lt_iff_lt_mul pos).mpr (show x < y*k by rwa [mul_comm])
    have h' := Nat.mul_le_mul_left k (show x/k+1 ≤ y by omega)
    rw [mul_add,mul_one] at h'
    have := Nat.mod_add_div x k
    omega
  have lhs := Nat.pow_le_pow_left clearance 2
  have step : k^2*squareGap (k^2) < k^2*squareGap (k^2-1) := by
    linarith only [lhs,Nat.mul_le_mul_left k hit,cx,cy,kp]
  exact lt_of_mul_lt_mul_left step (Nat.zero_le _ )

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182278.main := by
  rintro hits ⟨C,cost⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N,hN⟩ := hits (5*(b+1)+C)
  let A := (Icc 2 N).filter fun k =>
    3*k*squareGap (k^2) ≤ 2*(Nat.sqrt ((k^2).factorial-1)+1)
  let w := fun k : ℕ => (6*(Nat.sqrt ((k^2).factorial-1)%k+1)+k-1)/k
  change 5*(b+1)+C < A.card at hN
  have cap : ∑ k ∈ A, w k ≤ 4*A.card+C := cost N
  have find : ∃ k ∈ A, b < k ∧ w k ≤ 4 := by
    by_contra! miss
    let T := A \ range (b+1)
    have lo : T.card*5 ≤ ∑ k ∈ A, w k := by
      calc
        _ = ∑ _ ∈ T, 5 := by simp
        _ ≤ ∑ k ∈ T, w k := by
          apply sum_le_sum
          intro k h
          obtain ⟨ha,hb⟩ := mem_sdiff.mp h
          exact miss k ha (by simp at hb; omega)
        _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
    have num : A.card ≤ T.card + (b+1) := by
      have inc : A ⊆ T ∪ range (b+1) := by
        intro k hk
        by_cases h : k ∈ range (b+1)
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,h⟩)
      simpa only [card_range] using (card_le_card inc).trans (card_union_le _ _)
    omega
  obtain ⟨k,hk,bk,cheap⟩ := find
  obtain ⟨h,hit⟩ := mem_filter.mp hk
  have k2 := (mem_Icc.mp h).1
  have large : k ≤ k^2 := by nlinarith
  exact ⟨k^2,⟨by omega,residue_descent k k2 hit cheap⟩,by omega⟩

end
end OMA.R_oeis_a182278_R1
