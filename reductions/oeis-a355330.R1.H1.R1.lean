import OMAReductions.R_oeis_a355330_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a355330_R1_H1_R1
open Finset OMA.S_oeis_a355330
open scoped Classical
noncomputable section

/- A tie in divisor counts suffices at odd prime exponents if the
   nonunit reciprocal mass on the minus side is at most 1/4.
   Compare Sándor's Mersenne prime case (OEIS A355330) and the
   divisor-count heuristic in note 545254 by perturbedmuffin. -/
private lemma paired (n : ℕ) :
    (∏ d ∈ n.divisors, d)^2 = n^n.divisors.card := by
  rw [sq]
  conv_lhs => rhs; rw [← Nat.prod_div_divisors n (fun d => d)]
  rw [← prod_mul_distrib, ← prod_const]
  exact prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1

private lemma estimate (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    (1 - ∑ i ∈ s, 1/(i:ℚ)) * (∏ i ∈ s, ((i:ℚ)+1)) ≤ ∏ i ∈ s, (i:ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : (0:ℚ) < i := by exact_mod_cast h i (mem_insert_self _ _)
    have e := ih fun j hj => h j (mem_insert_of_mem hj)
    have u : 0 ≤ ∑ j ∈ s, 1/(j:ℚ) := by positivity
    have a : (1 - (1/(i:ℚ) + ∑ j ∈ s, 1/(j:ℚ))) * (i+1:ℚ) ≤
        i * (1 - ∑ j ∈ s, 1/(j:ℚ)) := by
      field_simp
      nlinarith [mul_nonneg hp.le u]
    rw [sum_insert hi,prod_insert hi,prod_insert hi,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right a (by positivity)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left e hp.le)

private lemma splitOne (n : ℕ) (hn : 0 < n) :
    vandiver n = 2 * ∏ i ∈ n.divisors.erase 1, (i+1) ∧
    (∏ i ∈ n.divisors, i) = ∏ i ∈ n.divisors.erase 1, i := by
  have h := Nat.one_mem_divisors.mpr hn.ne'
  exact ⟨(mul_prod_erase _ (fun i => i+1) h).symm,
    by simpa using (mul_prod_erase _ (fun i => i) h).symm⟩

def H1 : Prop := ∀ B : ℕ, ∃ k > B, k.Prime ∧ Odd k ∧
  (2^k-1 : ℕ).divisors.card ≤ (2^k+1 : ℕ).divisors.card

def H2 : Prop := ∃ M : ℕ, ∀ k ≥ M, k.Prime →
  (∑ d ∈ (2^k-1 : ℕ).divisors.erase 1, 1/(d:ℚ)) ≤ 1/4

theorem main : H1 → H2 → OMA.R_oeis_a355330_R1.H1 := by
  rintro h1 ⟨M,hm⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k,hk,hp,ho,hc⟩ := h1 (B+M+1)
  let x := 2^k-1
  let y := 2^k+1
  have h : k < 2^k := Nat.lt_two_pow_self
  have hx : 0 < x := by unfold x;omega
  have hy : 0 < y := by unfold y;omega
  refine ⟨k,⟨by omega,?_⟩,by omega⟩
  change vandiver x < vandiver y
  have hd : (∏ i ∈ x.divisors, i) < ∏ i ∈ y.divisors, i := by
    have hc' : 0 < x.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hx.ne'⟩
    have e : (∏ i ∈ x.divisors, i)^2 < (∏ i ∈ y.divisors, i)^2 := by
      rw [paired,paired]
      exact (Nat.pow_lt_pow_left (by unfold x y;omega : x < y) hc'.ne').trans_le
        (Nat.pow_le_pow_right hy hc)
    exact lt_of_not_ge fun u => e.not_ge (Nat.pow_le_pow_left u _)
  obtain ⟨ax,bx⟩ := splitOne x hx
  obtain ⟨ay,by'⟩ := splitOne y hy
  rw [bx,by'] at hd
  have low : 3 * (∏ i ∈ x.divisors.erase 1, (i+1)) ≤ 4 * ∏ i ∈ x.divisors.erase 1, i := by
    have e := estimate (x.divisors.erase 1) fun i hi => Nat.pos_of_mem_divisors (mem_erase.mp hi).2
    have hq : (∑ d ∈ x.divisors.erase 1, 1/(d:ℚ)) ≤ 1/4 := hm k (by omega) hp
    have ht : (3:ℚ) * (∏ i ∈ x.divisors.erase 1, ((i:ℚ)+1)) ≤
        4 * ∏ i ∈ x.divisors.erase 1, (i:ℚ) := by
      nlinarith only [e,mul_le_mul_of_nonneg_right hq
        (show 0 ≤ ∏ i ∈ x.divisors.erase 1, ((i:ℚ)+1) by positivity)]
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    exact ht
  have he : 3 ∣ y := by
    unfold y
    obtain ⟨j,rfl⟩ := ho
    rw [pow_succ,pow_mul]
    have hj : (2^2:ℕ)^j % 3 = 1 := by rw [Nat.pow_mod];norm_num
    omega
  have mem : 3 ∈ y.divisors.erase 1 := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr ⟨he,hy.ne'⟩⟩
  have high : 4 * (∏ i ∈ y.divisors.erase 1, i) ≤ 3 * ∏ i ∈ y.divisors.erase 1, (i+1) := by
    rw [← mul_prod_erase _ (fun i => i) mem, ← mul_prod_erase _ (fun i => i+1) mem]
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_left 12 (prod_le_prod' fun i _ => Nat.le_succ i)
  rw [ax,ay]
  omega

end
end OMA.R_oeis_a355330_R1_H1_R1

