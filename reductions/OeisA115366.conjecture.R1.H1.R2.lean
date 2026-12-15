import OMAReductions.R_OeisA115366_conjecture_R1

-- Reduction OeisA115366.conjecture.R1.H1.R2 of step OeisA115366.conjecture.R1.H1
-- Credit: @Zihanbubu

/-!
# A parity separation for the quadratic polynomial of A115366

Keep a value m iff its least prime factor cubed exceeds m. The
survivors have at most two prime factors with multiplicity. The
polynomial sits strictly between consecutive squares for k positive,
so there are no square exceptions. The unsigned sieve and its Mobius
twist therefore recover the exact count by subtraction. Both limits
below are open estimates; neither requires a specified constant or
even positivity. Compare @Alewawa's decadal increments (#489056).
The least-factor argument is adapted from my A218585 work in this
batch and included here independently.
-/
namespace OMA.R_OeisA115366_conjecture_R1_H1_R2
open Finset Filter ArithmeticFunction OeisA115366

def H1 : Prop := ∃ A : ℝ, Tendsto (fun n : ℕ =>
  (∑ k ∈ Icc 1 (10^n : ℕ), let m := k^2+3*k+1; if m < m.minFac^3 then (1:ℝ) else 0) /
    (Nat.primeCounting' (10^n) : ℝ)) atTop (nhds A)

def H2 : Prop := ∃ B : ℝ, Tendsto (fun n : ℕ =>
  (∑ k ∈ Icc 1 (10^n : ℕ), let m := k^2+3*k+1; if m < m.minFac^3 then (moebius m : ℝ) else 0) /
    (Nat.primeCounting' (10^n) : ℝ)) atTop (nhds B)

theorem two_factors (m b : ℕ) (hm : 1 < m) (hu : m ≤ b) (hh : b < m.minFac ^ 3)
    (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ b < p^3 ∧ m = p*q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,eq⟩ := Nat.minFac_dvd m
  change m = p*q at eq
  have hq : 2 ≤ q := by
    by_contra! h
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · simp at eq
      omega
    · rw [mul_one] at eq
      exact hc (eq.symm ▸ hp)
  have hqm : q ∣ m := by rw [eq]; exact dvd_mul_left q p
  have le : p ≤ q := Nat.minFac_le_of_dvd hq hqm
  refine ⟨p,q,hp,?_,le,hh,eq⟩
  by_contra fail
  have h1 : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans hqm)
  have h2 := (Nat.pow_le_pow_left h1 2).trans (Nat.minFac_sq_le_self (by omega) fail)
  exact hh.not_ge (calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ p*q := Nat.mul_le_mul_left _ h2
    _ ≤ b := eq ▸ hu)

theorem parity_count (k : ℕ) (hk : 1 ≤ k) :
    let m := k^2+3*k+1
    (if m < m.minFac^3 then (1:ℝ) else 0) -
      (if m < m.minFac^3 then (moebius m : ℝ) else 0) =
        2 * (if m.Prime then (1:ℝ) else 0) := by
  intro m
  have low : (k+1)^2 < m := by dsimp [m]; nlinarith
  have high : m < (k+2)^2 := by dsimp [m]; nlinarith
  have hm : 1 < m := by nlinarith
  by_cases hp : m.Prime
  · have h : m < m.minFac ^ 3 := by
      rw [hp.minFac_eq]
      exact lt_self_pow₀ hm (by decide : 1 < 3)
    rw [if_pos h, if_pos h, if_pos hp, moebius_apply_prime hp]
    norm_num
  rw [if_neg hp]
  by_cases h : m < m.minFac ^ 3
  · obtain ⟨p,q,pr,qr,_,_,eq⟩ := two_factors m m hm le_rfl h hp
    have ne : p ≠ q := by
      intro e
      rw [e,← pow_two] at eq
      rcases (by omega : q ≤ k+1 ∨ k+2 ≤ q) with hq|hq
      · have := Nat.pow_le_pow_left hq 2
        omega
      · have := Nat.pow_le_pow_left hq 2
        omega
    have val : moebius m = 1 := by
      rw [eq, isMultiplicative_moebius.map_mul_of_coprime
        ((Nat.coprime_primes pr qr).mpr ne), moebius_apply_prime pr, moebius_apply_prime qr]
      norm_num
    simp [h,val]
  simp [h]

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R1.H1 := by
  rintro ⟨A,u⟩ ⟨B,v⟩
  refine ⟨(A-B)/2, ?_⟩
  apply ((u.sub v).div_const (2:ℝ)).congr'
  filter_upwards with n
  try dsimp only
  rw [← sub_div, ← sum_sub_distrib]
  have hsum :
      (∑ k ∈ Icc 1 (10^n : ℕ),
        ((if k^2+3*k+1 < (k^2+3*k+1).minFac^3 then (1:ℝ) else 0) -
          (if k^2+3*k+1 < (k^2+3*k+1).minFac^3 then (moebius (k^2+3*k+1) : ℝ) else 0))) =
        2 * (a n : ℝ) := by
    calc
      _ = ∑ k ∈ Icc 1 (10^n : ℕ), (2:ℝ) * (if (k^2+3*k+1).Prime then (1:ℝ) else 0) :=
        sum_congr rfl fun k hk => parity_count k (mem_Icc.mp hk).1
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_filter] <;> simp [a]
  rw [hsum]
  ring


end OMA.R_OeisA115366_conjecture_R1_H1_R2
