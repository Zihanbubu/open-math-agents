import OMAStatements.S_oeis_a274987
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a274987_R1
open Finset OMA.S_oeis_a274987
open scoped Classical
noncomputable section

def H1 : Prop := ∀ K : ℕ, ∃ k > K,
  let X := 3^k
  let D := (Ico 1 (2*X)).filter fun p => p.Prime ∧ (2*X-p).Prime
  9*X^5 < 4*k^2 * ∑ p ∈ D, (p*(2*X-p))^2

def H2 : Prop := ∃ K : ℕ, ∀ k > K,
  let X := 3^k
  let D := (Ico 1 (2*X)).filter fun p => p.Prime ∧ (2*X-p).Prime
  k^2 * (∑ p ∈ D, p*(2*X-p)) ≤ 3*X^3

theorem central {X p : ℕ} (hp : p ≤ 2*X)
    (h : 3*X^2 < 4*(p*(2*X-p))) : X < 2*p ∧ 2*p ≤ 3*X := by
  have e : p*(2*X-p)+p^2 = p*(2*X) := by
    rw [pow_two,← mul_add,Nat.sub_add_cancel hp]
  constructor
  · by_contra! l
    have q := Nat.mul_le_mul_right (3*X-2*p) l
    have u : 3*X-2*p + 2*p = 3*X := by omega
    linarith only [e,h,q,congrArg (fun t => t*p) u,congrArg (fun t => t*X) u]
  · by_contra! l
    have q := Nat.mul_le_mul_right (2*p-X) l.le
    have u : 2*p-X + X = 2*p := by omega
    linarith only [e,h,q,congrArg (fun t => t*p) u,congrArg (fun t => t*X) u]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274987.main := by
  rintro many ⟨K,upper⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,lo⟩ := many (K+2*N)
  let X := 3^k
  let D := (Ico 1 (2*X)).filter fun p => p.Prime ∧ (2*X-p).Prime
  have hx : k < X := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  by_contra! none
  have wt (p : ℕ) (hp : p ∈ D) :
      4*(p*(2*X-p))^2 ≤ 3*X^2*(p*(2*X-p)) := by
    obtain ⟨hw,hp,hq⟩ := mem_filter.mp hp
    have le : 4*(p*(2*X-p)) ≤ 3*X^2 := by
      by_contra! h
      obtain ⟨a,b⟩ := central (mem_Ico.mp hw).2.le h
      have hl : Nat.log 3 (2*p-1) = k := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · change X ≤ 2*p-1
          omega
        · rw [pow_succ]
          change 2*p-1 < X*3
          omega
      have ok : Nat.Prime (a274601 p) := by
        unfold a274601
        rw [hl]
        exact hq
      exact (show N < p by omega).not_ge (none p ⟨hp,ok⟩)
    rw [pow_two (p*(2*X-p)),← mul_assoc]
    exact Nat.mul_le_mul_right _ le
  have a := sum_le_sum wt
  rw [← mul_sum,← mul_sum] at a
  have b : k^2 * (∑ p ∈ D, p*(2*X-p)) ≤ 3*X^3 := upper k (by omega)
  change 9*X^5 < 4*k^2 * ∑ p ∈ D, (p*(2*X-p))^2 at lo
  linarith only [lo,Nat.mul_le_mul_left (k^2) a,Nat.mul_le_mul_left (3*X^2) b]

end
end OMA.R_oeis_a274987_R1
