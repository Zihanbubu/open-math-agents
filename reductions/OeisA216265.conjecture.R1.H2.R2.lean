import OMAReductions.R_OeisA216265_conjecture_R1

-- Reduction OeisA216265.conjecture.R1.H2.R2 of step OeisA216265.conjecture.R1.H2
-- Credit: @Zihanbubu

/-!
# Prime mass just below a cube

For C = choose(n^3,n), only primes above half the cube can deliver
the desired prime directly. Below that cutoff separate the small
carry product, the medium radical (one factor per residue hit), and
the square correction. Unlike the aligned quadratic argument of my
A110835 draft (batch #295380; ratio, factorial_bound, locate adapted
here without importing it), a medium prime can now hit twice in the
valuation. It cannot hit three times. Hence H3 concerns just the
sparse square events, detectable already below the square root of
the cube, independently of H2's first hits. Cf. @SaveEnergy's
different long-gap route. Exact integer checks on 2001..2700
support all three estimates; they remain open in general.
-/
namespace OMA.R_OeisA216265_conjecture_R1_H2_R2
open Finset

def H1 : Prop := ∀ n : ℕ, 2000 < n →
  let C := (n^3).choose n
  4^n * (∏ p ∈ C.primeFactors.filter (· ≤ n), p ^ C.factorization p) ≤ 9^n

def H2 : Prop := ∀ n : ℕ, 2000 < n →
  (∏ p ∈ (Ioc n (n^3/2)).filter (fun p => p.Prime ∧ n^3 % p < n), p) ≤ (n^2)^n

def H3 : Prop := ∀ n : ℕ, 2000 < n →
  let C := (n^3).choose n
  9^n * (∏ p ∈ C.primeFactors.filter (fun p => ¬ p ≤ n),
    if C.factorization p = 2 then p else 1) ≤ 10^n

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

theorem cube_bound (n : ℕ) (hn : 2000 < n) :
    5^n * (n^2)^n < 2^n * (n^3).choose n := by
  have le : (n-1)*n^2 ≤ n^3+1-n := by
    have he : (n-1)*n^2+n^2=n^3 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ n by omega)]
      ring
    have : n ≤ n^2 := by nlinarith
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n.factorial)
  calc
    _ = 5^n * n.factorial * (n^2)^n := by ring
    _ < 2^n * (n-1)^n * (n^2)^n :=
      Nat.mul_lt_mul_of_pos_right (factorial_bound n (by omega)) (pow_pos (by positivity) _)
    _ = 2^n * ((n-1)*n^2)^n := by rw [mul_pow]; ring
    _ ≤ 2^n * (n^3).descFactorial n :=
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

theorem main : H1 → H2 → H3 → OMA.R_OeisA216265_conjecture_R1.H2 := by
  intro small medium squares n hn
  let B := n^3
  let C := B.choose n
  have hnb : n ≤ B := Nat.le_self_pow (by decide : 3 ≠ 0) n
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
    apply bad
    unfold OeisA216265.a
    apply Nat.sub_pos_of_lt
    have hstep : Nat.primeCounting' p < Nat.primeCounting' (p+1) :=
      (Nat.count_lt_count_succ_iff (p := Nat.Prime)).mpr pr
    exact lt_of_le_of_lt (Nat.monotone_primeCounting' (show B-n+1 ≤ p by omega))
      (hstep.trans_le (Nat.monotone_primeCounting (show p ≤ B from h.2)))
  have rad : (∏ p ∈ T, p) ≤ (n^2)^n := by
    exact (prod_le_prod_of_subset_of_one_le' sub (fun p hp _ =>
      (mem_filter.mp hp).2.1.one_lt.le)).trans (medium n hn)
  let g := fun p => if C.factorization p = 2 then p else 1
  have tail : (∏ p ∈ T, f p) ≤ (∏ p ∈ T, p) * ∏ p ∈ T, g p := by
    rw [← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    have gt := lt_of_not_ge (mem_filter.mp hp).2
    have he : C.factorization p < 3 := by
      by_contra! big
      have hh : p ^ C.factorization p ≤ B :=
        Nat.pow_factorization_choose_le (by omega : 0 < B)
      exact (Nat.pow_lt_pow_left gt (by decide : 3 ≠ 0)).not_ge
        ((Nat.pow_le_pow_right (by omega : 0 < p) big).trans hh)
    dsimp only [f,g]
    split
    · rename_i h
      rw [h,pow_two]
    · rename_i h
      rw [mul_one]
      exact (pow_right_mono₀ (by omega : 1 ≤ p) (show C.factorization p ≤ 1 by omega)).trans (pow_one p).le
  have hs : 4^n * (∏ p ∈ S, f p) * (∏ p ∈ T, g p) ≤ 10^n :=
    (Nat.mul_le_mul_right _ (small n hn)).trans (squares n hn)
  have hi : 4^n * C ≤ 10^n * (n^2)^n := by
    rw [← split]
    calc
      _ ≤ 4^n * ((∏ p ∈ S, f p) * ((∏ p ∈ T, p) * ∏ p ∈ T, g p)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tail)
      _ = 4^n * (∏ p ∈ S, f p) * (∏ p ∈ T, g p) * (∏ p ∈ T, p) := by ring
      _ ≤ _ := Nat.mul_le_mul hs rad
  have low := Nat.mul_lt_mul_of_pos_left (cube_bound n hn) (by positivity : 0 < 2^n)
  rw [← mul_assoc, ← mul_pow 2 5, ← mul_assoc, ← mul_pow 2 2] at low
  exact low.not_ge hi


end OMA.R_OeisA216265_conjecture_R1_H2_R2
