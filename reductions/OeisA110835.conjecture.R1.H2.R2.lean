import OMAReductions.R_OeisA110835_conjecture_R1

-- Reduction OeisA110835.conjecture.R1.H2.R2 of step OeisA110835.conjecture.R1.H2
-- Credit: @Zihanbubu

/-!
# Two disjoint prime budgets for aligned intervals

Rather than comparing gaps (cf. #573070 and @Alewawa's R1), put
B = n(m+1), C = choose B n. Small prime powers in C and the medium
primes with B mod p < n have separate upper-bound problems. Neither
budget samples primes above B/2. The small part can be studied by
base-p carries; the medium part has only first powers and can be
grouped by floor(B/p). The missing factors above B/2 must themselves
occur among the last n integers. Compare the factorization strategy
in Mathlib.NumberTheory.Bertrand, here with a noncentral binomial.

H1 is finite. H2 and H3 are open estimates, not asymptotics assumed
to hold at an arbitrary cutoff. Integer checks for all 6 <= m < n <= 380
found last failures of the extrapolated budgets at n=61 and n=146,
respectively. The cutoff leaves a margin but these checks do not
establish either infinite estimate.
-/
namespace OMA.R_OeisA110835_conjecture_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ n m : ℕ, 6 ≤ m → m < n → n < 200 →
    ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1)

def H2 : Prop :=
  ∀ n m : ℕ, 6 ≤ m → m < n → 200 ≤ n →
    let C := (n*(m+1)).choose n
    2^n * (∏ p ∈ C.primeFactors.filter (· ≤ n), p ^ C.factorization p) ≤ 5^n

def H3 : Prop :=
  ∀ n m : ℕ, 6 ≤ m → m < n → 200 ≤ n →
    let B := n*(m+1)
    (∏ p ∈ (Ioc n (B/2)).filter (fun p => p.Prime ∧ B % p < n), p) ≤ m^n

theorem ratio (n : ℕ) (hn : 100 ≤ n) :
    5*(n+1)*(n-1)^n < 2*n^(n+1) := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have h : ((n:ℝ)-1)^n * Real.exp 1 ≤ (n:ℝ)^n := by
    have hr : (n:ℝ)-1 ≤ n * Real.exp (-1/(n:ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1/(n:ℝ))) pos.le
      have he : (n:ℝ) * (-1/(n:ℝ)+1) = (n:ℝ)-1 := by field_simp; ring
      exact he.symm.le.trans hmul
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ (n:ℝ)-1) hr n
    rw [mul_pow, ← Real.exp_nat_mul, show (n:ℝ)*(-1/(n:ℝ)) = -1 by field_simp,
      Real.exp_neg, ← div_eq_mul_inv] at hh
    exact (le_div_iff₀ (Real.exp_pos 1)).mp hh
  have hs : 5*((n:ℝ)+1) < 2*n*Real.exp 1 := by
    nlinarith [Real.exp_one_gt_d9]
  have goal : 5*((n:ℝ)+1)*((n:ℝ)-1)^n < 2*(n:ℝ)^(n+1) := by
    rw [pow_succ]
    calc
      _ < (2*n*Real.exp 1)*((n:ℝ)-1)^n :=
        mul_lt_mul_of_pos_right hs (pow_pos (by linarith) _)
      _ = 2*(n:ℝ)*(((n:ℝ)-1)^n * Real.exp 1) := by ring
      _ ≤ 2*(n:ℝ)*n^n := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have h1 : 1 ≤ n := by omega
  rw [show (n : ℝ)-1 = ((n-1:ℕ):ℝ) by rw [Nat.cast_sub h1]; norm_num] at goal
  exact_mod_cast goal

theorem factorial_bound (n : ℕ) (hn : 100 ≤ n) :
    5^n * n.factorial < 2^n * (n-1)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    calc
      _ = 5*(n+1)*(5^n*n.factorial) := by rw [pow_succ]; ring
      _ < 5*(n+1)*(2^n*(n-1)^n) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = 2^n*(5*(n+1)*(n-1)^n) := by ring
      _ < 2^n*(2*n^(n+1)) := Nat.mul_lt_mul_of_pos_left (ratio n hn) (by positivity)
      _ = _ := by rw [pow_succ 2]; ring

theorem binomial_lower (n m : ℕ) (hn : 200 ≤ n) (hm : 6 ≤ m) :
    5^n * m^n < 2^n * (n*(m+1)).choose n := by
  have le : (n-1)*m ≤ n*(m+1)+1-n := by
    rw [Nat.mul_add, mul_one]
    have := Nat.mul_le_mul_right m (Nat.sub_le n 1)
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n.factorial)
  calc
    _ = 5^n * n.factorial * m^n := by ring
    _ < 2^n * (n-1)^n * m^n :=
      Nat.mul_lt_mul_of_pos_right (factorial_bound n (by omega)) (pow_pos (by omega) _)
    _ = 2^n * ((n-1)*m)^n := by rw [mul_pow]; ring
    _ ≤ 2^n * (n*(m+1)).descFactorial n :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left le n).trans (Nat.pow_sub_le_descFactorial _ _))
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

theorem locate (B n p : ℕ) (hn : n ≤ B) (hp : p.Prime)
    (hpn : n < p) (dvd : p ∣ B.choose n) :
    B % p < n ∧ (B < 2*p → B-n < p ∧ p ≤ B) := by
  have hd : p ∣ B.descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right dvd _
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨i,hi,div⟩ := hd
  have hi' := mem_range.mp hi
  have mod : B % p = i := by
    conv_lhs => rw [← Nat.sub_add_cancel (show i ≤ B by omega)]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd div, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨mod.le.trans_lt hi', fun hb => ?_⟩
  have ge := Nat.le_of_dvd (by omega : 0 < B-i) div
  obtain ⟨j,hj⟩ := div
  have h1 : j = 1 := by
    by_contra! bad
    rcases (by omega : j = 0 ∨ 2 ≤ j) with rfl | hj2
    · simp at hj
      omega
    · have := Nat.mul_le_mul_left p hj2
      omega
  rw [h1,mul_one] at hj
  omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA110835_conjecture_R1.H2 := by
  intro finite small medium n m hm hmn
  by_cases hn : n < 200
  · exact finite n m hm hmn hn
  have hl := le_of_not_gt hn
  let B := n*(m+1)
  let C := B.choose n
  have hb : B = n*m+n := by dsimp [B]; ring
  have hnb : n ≤ B := by omega
  have hc : C ≠ 0 := (Nat.choose_pos hnb).ne'
  let S := C.primeFactors.filter (· ≤ n)
  let T := C.primeFactors.filter (fun p => ¬ p ≤ n)
  let M := (Ioc n (B/2)).filter (fun p => p.Prime ∧ B % p < n)
  let f := fun p => p ^ C.factorization p
  have split : (∏ p ∈ S, f p) * (∏ p ∈ T, f p) = C := by
    dsimp only [S,T]
    rw [prod_filter_mul_prod_filter_not]
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hc
  by_contra bad
  have sub : T ⊆ M := by
    intro p hp
    obtain ⟨mem,gt⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    have big := lt_of_not_ge gt
    obtain ⟨mod,top⟩ := locate B n p hnb pr big (Nat.dvd_of_mem_primeFactors mem)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨big,?_⟩,pr,mod⟩
    by_contra! high
    have h := top (by omega)
    exact bad ⟨p,pr,by omega,h.2⟩
  have tail : (∏ p ∈ T, f p) ≤ m^n := by
    calc
      _ ≤ ∏ p ∈ T, p := by
        apply prod_le_prod'
        intro p hp
        have gt := lt_of_not_ge (mem_filter.mp hp).2
        have bound : B < p^2 := by
          have := Nat.mul_le_mul_left n (show m+1 ≤ n by omega)
          dsimp [B]
          nlinarith
        exact (pow_right_mono₀ (by omega : 1 ≤ p)
          (Nat.factorization_choose_le_one (k := n) bound)).trans (pow_one p).le
      _ ≤ ∏ p ∈ M, p := prod_le_prod_of_subset_of_one_le' sub (fun p hp _ =>
        (mem_filter.mp hp).2.1.one_lt.le)
      _ ≤ _ := medium n m hm hmn hl
  have lo := binomial_lower n m hl hm
  have hi : 2^n * C ≤ 5^n*m^n := by
    rw [← split, ← mul_assoc]
    exact Nat.mul_le_mul (small n m hm hmn hl) tail
  exact (not_lt_of_ge hi) lo


end OMA.R_OeisA110835_conjecture_R1_H2_R2
