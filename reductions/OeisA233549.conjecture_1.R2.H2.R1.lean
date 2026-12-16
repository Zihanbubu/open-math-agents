import OMAReductions.R_OeisA233549_conjecture_1_R2
import Mathlib

/-! A logarithmic divisor switch for the band in @perturbedmuffin's R2.
The small-prime sum uses multiplicities. Above b² each prime occurs
only once and can be indexed instead by the complementary divisor.
Both estimates use the same elementary benchmark, motivated by the
four roots of X⁴+1 at primes congruent to 1 modulo 8. No asymptotic
for this benchmark or assumption on root counts is used in the proof. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA233549_conjecture_1_R2_H2_R1
open Finset
open scoped Classical
noncomputable section

open Real

private def bases (n : ℕ) :=
  (Icc (n/2) (n^2/4)).filter fun b => 4 ∣ b

private def valQ (b : ℕ) := b^4+1

private def model (b : ℕ) : ℝ :=
  ∑ p ∈ (Icc 2 (b^2)).filter (fun p => p.Prime ∧ p%8=1),
    4 * Real.log (p : ℝ) / ((p : ℝ)-1)

private def weight (b p : ℕ) : ℝ :=
  ((valQ b).factorization p : ℝ) * Real.log (p : ℝ)

private def small (b : ℕ) : ℝ :=
  ∑ p ∈ (valQ b).primeFactors.filter (fun p => p ≤ b^2), weight b p

private def cofs (b : ℕ) :=
  (Icc 2 (b^2)).filter fun q => q ∣ valQ b ∧ (valQ b / q).Prime

private def large (b : ℕ) : ℝ :=
  ∑ q ∈ cofs b, Real.log ((valQ b / q : ℕ) : ℝ)

private def prize (b : ℕ) : ℝ :=
  if (valQ b).Prime then Real.log (valQ b : ℝ) else 0

private theorem switch {b p : ℕ} (hb : 1 ≤ b) (bad : ¬(valQ b).Prime)
    (hp : p ∈ (valQ b).primeFactors) (gt : b^2 < p) :
    valQ b / p ∈ cofs b ∧ valQ b / (valQ b / p) = p ∧
      (valQ b).factorization p = 1 := by
  obtain ⟨prime,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  let q := valQ b / p
  have prod : q*p = valQ b := Nat.div_mul_cancel dv
  have lo : 2 ≤ q := by
    by_contra! hq
    interval_cases q
    · simp at prod; omega
    · simp at prod; exact bad (prod ▸ prime)
  have wide : valQ b < (b^2+1)^2 := by
    unfold valQ
    have h : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
    nlinarith
  have hi : q ≤ b^2 := by
    by_contra! h
    have e := Nat.mul_le_mul (show b^2+1 ≤ q by omega) gt
    rw [← sq,prod] at e
    omega
  have inv : valQ b / q = p := by
    rw [← prod,Nat.mul_div_cancel_left _ (by omega : 0 < q)]
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,⟨p,prod.symm⟩,inv.symm ▸ prime⟩,inv,?_⟩
  have low : 1 ≤ (valQ b).factorization p := by
    rw [← prime.pow_dvd_iff_le_factorization nz,pow_one]
    exact dv
  by_contra ne
  have two : 2 ≤ (valQ b).factorization p := by omega
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    ((prime.pow_dvd_iff_le_factorization nz).mpr two)
  exact (not_le.mpr wide) ((Nat.pow_le_pow_left gt 2).trans bound)

private theorem balance {b : ℕ} (hb : 1 ≤ b) :
    Real.log (valQ b : ℝ) ≤ small b + large b + prize b := by
  have nn (q : ℕ) (hq : q ∈ cofs b) :
      0 ≤ Real.log ((valQ b / q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.2.one_le)
  by_cases prime : (valQ b).Prime
  · have ls : 0 ≤ small b := by
      apply sum_nonneg
      intro p hp
      have t := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast t.one_le))
    have ll : 0 ≤ large b := sum_nonneg nn
    rw [prize,if_pos prime]
    linarith
  let big := (valQ b).primeFactors.filter (fun p => ¬ p ≤ b^2)
  let f := fun p => valQ b / p
  have aux (p : ℕ) (hp : p ∈ big) :
      f p ∈ cofs b ∧ valQ b / f p = p ∧ (valQ b).factorization p = 1 :=
    switch hb prime (mem_filter.mp hp).1 (lt_of_not_ge (mem_filter.mp hp).2)
  have inj : Set.InjOn f big := by
    intro p hp r hr e
    exact (aux p hp).2.1.symm.trans ((congrArg (valQ b / ·) e).trans (aux r hr).2.1)
  have sub : big.image f ⊆ cofs b := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (aux p hp).1
  have le : ∑ p ∈ big, weight b p ≤ large b := by
    calc
      _ = ∑ q ∈ big.image f, Real.log ((valQ b / q : ℕ) : ℝ) := by
        rw [sum_image inj]
        refine sum_congr rfl fun p hp => ?_
        simp only [weight,(aux p hp).2.1,(aux p hp).2.2,Nat.cast_one,one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => nn q hq)
  have split : Real.log (valQ b : ℝ) = small b + ∑ p ∈ big, weight b p := by
    rw [Real.log_nat_eq_sum_factorization]
    exact (sum_filter_add_sum_filter_not (valQ b).primeFactors
      (fun p => p ≤ b^2) (weight b)).symm
  rw [prize,if_neg prime]
  linarith

/-- Upper bound on the aggregate excess of small-prime valuations
over the local root model. -/
def H1 : Prop := ∀ n : ℕ, 10000000 < n →
  (∑ b ∈ bases n, (small b - model b)) ≤ ((bases n).card : ℝ)

/-- Upper bound on the prime-quotient sum over short proper divisors,
leaving two units per base beyond the local model. -/
def H2 : Prop := ∀ n : ℕ, 10000000 < n →
  2 * ((bases n).card : ℝ) ≤
    ∑ b ∈ bases n, (Real.log (valQ b : ℝ) - model b - large b)

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_1_R2.H2 := by
  intro upper lower n hn
  have mem : 4*n ∈ bases n := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,dvd_mul_right _ _⟩
    have : 16*n ≤ n^2 := by nlinarith
    omega
  have positive : 0 < ((bases n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (bases n).Nonempty from ⟨_,mem⟩)
  have mass : ((bases n).card : ℝ) ≤ ∑ b ∈ bases n, prize b := by
    have le : (∑ b ∈ bases n, (Real.log (valQ b : ℝ) - model b - large b)) ≤
        ∑ b ∈ bases n, ((small b - model b) + prize b) := by
      apply sum_le_sum
      intro b hb
      have bl := (mem_Icc.mp (mem_filter.mp hb).1).1
      linarith [balance (show 1 ≤ b by omega)]
    rw [sum_add_distrib] at le
    linarith [upper n hn,lower n hn]
  by_contra no
  have z : ∑ b ∈ bases n, prize b = 0 := by
    refine sum_eq_zero fun b hb => ?_
    exact if_neg (fun h => no ⟨b,mem_filter.mpr ⟨hb,h⟩⟩)
  linarith

end
end OMA.R_OeisA233549_conjecture_1_R2_H2_R1

