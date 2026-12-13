import FormalConjectures.OEIS.«242174»

-- Reduction OeisA242174.conjecture_2.R2 of Least primitive prime divisor of the Franel numbers of order $4$ — conjecture 2
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A mass criterion for primitive divisors of Franel numbers.

Separate multiplicities within one row from overlap across rows.
An individual shared prime can be much larger than a polynomial
cutoff. The filter interface follows UCHAkerman's R1.
-/
namespace OMA.R_OeisA242174_conjecture_2_R2
open Finset OeisA242174

private lemma poly (n : ℕ) (h : 16 ≤ n) : (n+1)^3 < 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h2 : 16*n ≤ n^2 := by nlinarith
    change (n+1+1)^3 < _
    have h3 : 16*n^2 ≤ n^3 := by rw [mul_comm 16, pow_succ n 2]; exact Nat.mul_le_mul_left _ hn
    nlinarith

private lemma large (r n : ℕ) (hr : 2 < r) (hn : 16 ≤ n) :
    2^n * 2^n < franel r n := by
  obtain ⟨k,hk,best⟩ := exists_max_image (range (n+1)) (Nat.choose n)
    ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have pos : 0 < n.choose k := Nat.choose_pos (by have := mem_range.mp hk;omega)
  have bound : 2^n ≤ (n+1) * n.choose k := calc
    2^n = ∑ j ∈ range (n+1), n.choose j := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _j ∈ range (n+1), n.choose k := sum_le_sum best
    _ = _ := by simp
  have step : (n.choose k)^3 ≤ franel r n := calc
    _ ≤ (n.choose k)^r := Nat.pow_le_pow_right pos hr
    _ ≤ _ := single_le_sum (f := fun a => (n.choose a)^r) (fun _ _ => Nat.zero_le _) hk
  apply lt_of_lt_of_le _ step
  have e := Nat.pow_le_pow_left bound 3
  rw [mul_pow] at e
  by_contra! fail
  have hh := e.trans (Nat.mul_le_mul_left _ fail)
  have zz := Nat.mul_lt_mul_of_pos_right (poly n hn) (by positivity : 0 < 2^n * 2^n)
  exact (not_le_of_gt zz) (by rw [show 2^n*(2^n*2^n)=(2^n)^3 by ring];exact hh)

def H1 : Prop := ∀ r : ℕ, 2 < r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  franel r n ≤ 2^n * ∏ p ∈ (franel r n).primeFactors, p

def H2 : Prop := ∀ r : ℕ, 2 < r → ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
  Nat.gcd (franel r n) (∏ k ∈ Ico 1 n, franel r k) ≤ 2^n

theorem main : H1 → H2 → type_of% @OeisA242174.conjecture_2 := by
  intro h1 h2 r hr
  obtain ⟨N,A⟩ := h1 r hr
  obtain ⟨M,B⟩ := h2 r hr
  refine ⟨N+M+16, fun n hn => ?_⟩
  have g := large r n hr (by omega)
  have fp : 0 < franel r n := lt_trans (by positivity) g
  let P := ∏ k ∈ Ico 1 n, franel r k
  have gc : 0 < Nat.gcd (franel r n) P := Nat.gcd_pos_of_pos_left _ fp
  have fresh : ∃ p ∈ (franel r n).primeFactors, ¬p ∣ P := by
    by_contra! bad
    have sub : (franel r n).primeFactors ⊆ (Nat.gcd (franel r n) P).primeFactors := by
      intro p hp
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_gcd dv (bad p hp),gc.ne'⟩
    have le := Nat.le_of_dvd gc ((Nat.prod_primeFactors_dvd_iff gc.ne').mpr sub)
    exact (not_le_of_gt g) ((A n (by omega)).trans (Nat.mul_le_mul_left _ (le.trans (B n (by omega)))))
  obtain ⟨p,hp,never⟩ := fresh
  let li := (franel r n).primeFactorsList.filter fun q =>
    (List.range' 1 (n-1)).all fun k => !(q ∣ franel r k)
  have here : p ∈ li := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    refine List.mem_filter.mpr ⟨(Nat.mem_primeFactorsList fp.ne').mpr ⟨pr,dv⟩,List.all_eq_true.mpr ?_⟩
    intro k hk
    simp only [List.mem_range'_1] at hk
    have no : ¬p ∣ franel r k := fun h => never
      (h.trans (dvd_prod_of_mem (fun j => franel r j) (mem_Ico.mpr (by omega))))
    simpa using no
  change li.head?.getD 1 ≠ 1
  cases e : li with
  | nil => simp [e] at here
  | cons q qs =>
    have hq : q ∈ li := by simp [e]
    exact ((Nat.mem_primeFactorsList fp.ne').mp (List.mem_filter.mp hq).1).1.ne_one



end OMA.R_OeisA242174_conjecture_2_R2
