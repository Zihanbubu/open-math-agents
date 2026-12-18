import OMAReductions.R_oeis_a118072_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a118072_R1_H1_R1
open Finset OMA.S_oeis_a118072
open scoped Classical
noncomputable section

/-- Positive short-divisor main term on arbitrarily late blocks. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ k > B,
    c * (2:ℝ)^(4*k) < -(k:ℝ) *
      (∑ p ∈ ((Ioc (2^(4*k)) (2^(4*(k+1)))).filter fun p : ℕ => p.Prime ∧ Squarefree (p+2)),
        ∑ d ∈ (p+2).divisors.filter (fun d => d ≤ 2^k), (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d)

/-- Only an upper bound is needed for the complementary signed sum. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ k > B,
    (k:ℝ) * (∑ p ∈ ((Ioc (2^(4*k)) (2^(4*(k+1)))).filter fun p : ℕ => p.Prime ∧ Squarefree (p+2)),
        ∑ d ∈ (p+2).divisors.filter (fun d => ¬ d ≤ 2^k), (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) ≤
    ε * (2:ℝ)^(4*k)

theorem main : H1 → H2 → OMA.R_oeis_a118072_R1.H1 := by
  rintro ⟨c,hc,lower⟩ upper
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M,cap⟩
  obtain ⟨B,h⟩ := upper c hc
  obtain ⟨k,hk,small⟩ := lower (max B M)
  specialize h k (by omega)
  let S := ((Ioc (2^(4*k)) (2^(4*(k+1)))).filter fun p : ℕ => p.Prime ∧ Squarefree (p+2))
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d
  have cancel :
      (∑ p ∈ S, ∑ d ∈ (p+2).divisors.filter (fun d => d ≤ 2^k), w d) +
      (∑ p ∈ S, ∑ d ∈ (p+2).divisors.filter (fun d => ¬ d ≤ 2^k), w d) = 0 := by
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro p hp
    obtain ⟨block,hp',sf⟩ := mem_filter.mp hp
    have large : M < p := by
      have lo := (mem_Ioc.mp block).1
      have lt : 4*k < 2^(4*k) := Nat.lt_two_pow_self
      omega
    have no : ¬ IsPrimePow (p+2) := by
      intro pp
      have pr := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sf,pp⟩
      exact large.not_ge (cap (show p ∈ {p : ℕ | p.Prime ∧ (p+2).Prime} from ⟨hp',pr⟩))
    rw [sum_filter_add_sum_filter_not]
    exact (ArithmeticFunction.sum_moebius_mul_log_eq (n := p+2)).trans
      (by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr no,neg_zero])
  unfold S w at cancel
  linarith only [small,h,congrArg (fun v : ℝ => (k:ℝ)*v) cancel]

end
end OMA.R_oeis_a118072_R1_H1_R1
