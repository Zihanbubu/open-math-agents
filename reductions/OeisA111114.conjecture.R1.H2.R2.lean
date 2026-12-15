import OMAReductions.R_OeisA111114_conjecture_R1

-- Reduction OeisA111114.conjecture.R1.H2.R2 of step OeisA111114.conjecture.R1.H2
-- Credit: @Zihanbubu

/-!
Inverse crossings on two consecutive prime-index intervals.
The observations below are conditional. The first estimate detects entries
into thin two-gap windows, the second concerns prime counts at a different
scale, over intervals of length twice the current quotient. We do not
assume a descent at the next integer or a bound on its numerator gap.
-/
namespace OMA.R_OeisA111114_conjecture_R1_H2_R2
open Finset OeisA111114
open scoped Classical

def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let k (j : ℕ) := a (p j)
  ∀ N : ℕ, ∃ K : ℕ, N ≤ K ∧
    ((Icc K (K^2)).filter fun j =>
      p (j-1) ≤ Nat.primeCounting' (k j * j) ∧
      2 * (p (j+1) - p (j-1)) ≤ 3 * Nat.sqrt (k j)).Nonempty

def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let k (j : ℕ) := a (p j)
  ∃ M : ℕ, ∀ K : ℕ, M ≤ K →
    let S := (Icc K (K^2)).filter fun j =>
      p (j-1) ≤ Nat.primeCounting' (k j * j) ∧
      2 * (p (j+1) - p (j-1)) ≤ 3 * Nat.sqrt (k j)
    (∑ j ∈ S, (p (j+1) - p (j-1))) ≤
      ∑ j ∈ S, (Nat.primeCounting' (k j * (j+2)) - Nat.primeCounting' (k j * j))

theorem threshold (j k : ℕ) (h : Nat.nth Nat.Prime (j+1) ≤ Nat.primeCounting' (k*(j+2))) :
    a (Nat.nth Nat.Prime (j+1)) < k := by
  let w := Nat.nth Nat.Prime (j+1)
  have hw : Nat.primeCounting w = j+2 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    unfold Nat.primeCounting'
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime (j+1))]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq (j+1))
  change Nat.nth Nat.Prime (w-1) / Nat.primeCounting w < k
  rw [hw, Nat.div_lt_iff_lt_mul (by omega)]
  by_contra! hn
  have t := Nat.monotone_primeCounting' hn
  rw [Nat.primeCounting'_nth_eq] at t
  change w ≤ _ at h
  have : j+1+2 ≤ w := Nat.add_two_le_nth_prime _
  omega

theorem main : H1 → H2 → OMA.R_OeisA111114_conjecture_R1.H2 := by
  intro freq mass N hn
  obtain ⟨M,hm⟩ := mass
  obtain ⟨K,hk,hs⟩ := freq (max M N)
  obtain ⟨j,hj,hc⟩ := Finset.exists_le_of_sum_le hs (hm K (le_of_max_le_left hk))
  obtain ⟨hh,hi,_⟩ := mem_filter.mp hj
  have hjn : N ≤ j := le_trans (le_of_max_le_right hk) (mem_Icc.mp hh).1
  let p := Nat.nth Nat.Prime
  let k := a (p j)
  change p (j-1) ≤ Nat.primeCounting' (k*j) at hi
  change p (j+1) - p (j-1) ≤ Nat.primeCounting' (k*(j+2)) - Nat.primeCounting' (k*j) at hc
  have hm' : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt := hm' (show j-1 < j+1 by omega)
  have hdec : a (p (j+1)) < a (p j) := threshold j k (by change p (j+1) ≤ _; omega)
  have hstart : N ≤ p j := hjn.trans ((by omega : j ≤ j+2).trans (Nat.add_two_le_nth_prime _))
  by_contra! h
  have asc : ∀ t : ℕ, p j ≤ t → a (p j) ≤ a t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (h t (hstart.trans ht))
  exact hdec.not_ge (asc _ (hm'.monotone (Nat.le_succ j)))


end OMA.R_OeisA111114_conjecture_R1_H2_R2
