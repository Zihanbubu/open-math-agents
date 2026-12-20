import OMAReductions.R_oeis_a250201_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a250201_R1_H2_R1
open OMA.S_oeis_a250201

open Finset Filter ArithmeticFunction

/-- Signed bias from divisors of size at most the cube root of the sample length. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    let F := fun b : ℕ => (homCyclotomic n b (b-1 : ℕ)).natAbs
    (∑ b ∈ Icc 2 X, ∑ d ∈ (F b).divisors.filter (fun d => d^3 ≤ X),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) ≤ -c*X

/-- One-sided cancellation of the remaining divisor sum along arbitrarily long samples. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
    let F := fun b : ℕ => (homCyclotomic n b (b-1 : ℕ)).natAbs
    (∑ b ∈ Icc 2 X, ∑ d ∈ (F b).divisors.filter (fun d => ¬ d^3 ≤ X),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) ≤ ε*X

/-- A separate Diophantine finiteness assertion, including squares. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ B : ℕ, ∀ b : ℕ, B ≤ b → ∀ y k : ℕ, 2 ≤ y → 2 ≤ k →
    (homCyclotomic n b (b-1 : ℕ)).natAbs ≠ y^k

theorem splitSum (F : ℕ → ℕ) (X : ℕ) :
    (∑ b ∈ Icc 2 X, ∑ d ∈ (F b).divisors.filter (fun d => d^3 ≤ X),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) +
    (∑ b ∈ Icc 2 X, ∑ d ∈ (F b).divisors.filter (fun d => ¬ d^3 ≤ X),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) =
    -(∑ b ∈ Icc 2 X, Λ (F b)) := by
  rw [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  rw [sum_filter_add_sum_filter_not]
  exact ArithmeticFunction.sum_moebius_mul_log_eq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a250201_R1.H2 := by
  intro h1 h2 h3 n hn
  let F := fun b : ℕ => (homCyclotomic n b (b-1 : ℕ)).natAbs
  obtain ⟨B,hB⟩ := h3 n hn
  obtain ⟨c,hc,hs⟩ := h1 n hn
  by_contra h
  have zero : ∀ b, 2 ≤ b → B ≤ b → Λ (F b) = 0 := by
    intro b hb hbB
    by_contra hnz
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hnz)
    by_cases hke : k=1
    · subst k
      rw [pow_one] at he
      apply h
      refine ⟨b,hb,Int.prime_iff_natAbs_prime.mpr ?_⟩
      change (F b).Prime
      rwa [← he]
    · exact hB b hbB p k hp.two_le (by omega) he.symm
  let C := ∑ b ∈ Icc 2 B, Λ (F b)
  obtain ⟨M,hM⟩ := exists_nat_gt (C/(c/2))
  have ht := h2 n hn (c/2) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hs
  obtain ⟨X,hX,hL⟩ := frequently_atTop.1 ht (max (max B M) T)
  have hS := hT X (by omega)
  have hEq : C = ∑ b ∈ Icc 2 X, Λ (F b) := by
    apply sum_subset
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro b hb hb'
      simp only [mem_Icc] at hb hb'
      exact zero b (by omega) (by omega)
  have hlt : C < (X:ℝ)*(c/2) := by
    apply (div_lt_iff₀ (by positivity : 0 < c/2)).mp
    exact hM.trans_le (by exact_mod_cast (show M ≤ X by omega))
  have eq := splitSum F X
  rw [← hEq] at eq
  dsimp only [F] at eq hS hL
  linarith

end OMA.R_oeis_a250201_R1_H2_R1

