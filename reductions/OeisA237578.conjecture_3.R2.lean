import FormalConjectures.OEIS.«237578»

-- Reduction OeisA237578.conjecture_3.R2 of Number of $0 < k < n$ such that $\pi(kn)$ is prime — conjecture 3
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A moment criterion for sampled prime ranks.
The first moment sees all prime powers, while the normalized
defect of a rank p^a is (1 - 1/a) log p. This second quantity
is supported only on proper powers and counts multiplicities
of the sampled ranks. No prime gap model is assumed.
K = floor(sqrt(9n-1)) + 3 retains the last admissible multiplier
(e.g. n = 38, k = 21). Small witnesses are checked below. -/
namespace OMA.R_OeisA237578_conjecture_3_R2
open Finset ArithmeticFunction
private def witness (n : ℕ) : ℕ :=
  ([0, 3, 2, 1, 1, 1, 1, 5, 4, 2, 6, 1, 1, 10, 3, 4, 2, 1, 1, 13, 3, 2, 4, 3, 8, 10, 5, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 3, 21, 19, 4, 1, 1, 2, 2, 4, 8, 11, 4, 5, 5, 7, 10, 3, 3, 2, 2, 5, 5, 1, 1, 4, 4, 9, 2, 2, 7, 1, 1, 1, 1, 3, 3, 3, 3, 8, 14, 6, 10, 2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 4, 2, 19, 4, 3, 6, 3] : List ℕ)[n]?.getD 0

private def testP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 40).all fun i => decide (n % (i+2) ≠ 0 ∨ n = i+2)

private lemma test_eq (n : ℕ) (hn : n < 1764) :
    testP n = decide n.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [testP, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨ha,h⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨ha, fun m hm hu hd => ?_⟩
    have hlt : m < 42 := lt_of_le_of_lt hu (Nat.sqrt_lt.mpr (by omega))
    have hs := lt_of_le_of_lt hu (Nat.sqrt_lt_self ha)
    have hh := h (m-2) (by omega)
    rw [Nat.sub_add_cancel hm] at hh
    exact (hh.resolve_right (by omega)) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    refine ⟨hp.two_le, fun i hi => ?_⟩
    by_cases e : n % (i+2) = 0
    · have d := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e)
      omega
    · exact Or.inl e

private def rank (n : ℕ) := (List.range (n+1)).countP testP

private lemma rank_eq (n : ℕ) (hn : n < 1764) :
    rank n = Nat.primeCounting n := by
  unfold rank Nat.primeCounting Nat.primeCounting' Nat.count
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro x hx
  have := List.mem_range.mp hx
  exact test_eq x (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma seeds (n : ℕ) (hn : 1 ≤ n) (h : n ≤ 95) :
    0 < witness n ∧ witness n ≤ (9*n-1).sqrt + 3 ∧
      (Nat.primeCounting (witness n*n)).Prime := by
  have ok : (List.range 96).all (fun x => decide (x = 0 ∨
      (0 < witness x ∧ witness x ≤ (9*x-1).sqrt + 3 ∧
       witness x*x < 1764 ∧ (rank (witness x*x)).Prime))) = true := by
    decide +kernel
  obtain ⟨a,b,c,d⟩ := (of_decide_eq_true (List.all_eq_true.mp ok n (List.mem_range.mpr (by omega)))).resolve_left (by omega)
  rw [rank_eq _ c] at d
  exact ⟨a,b,d⟩


private lemma nonprime {m : ℕ} (h : ¬ m.Prime) :
    Λ m ≤ 2 * (Λ m * (Real.log m - Λ m) / Real.log m) := by
  by_cases hz : Λ m = 0
  · simp [hz]
  have hm := vonMangoldt_ne_zero_iff.mp hz
  have a := Nat.minFac_prime hm.ne_one
  have hpos : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast hm.one_lt)
  have aux : 2 * Λ m ≤ Real.log m := by
    have t : ((m.minFac : ℝ) ^ 2) ≤ (m:ℝ) := by
      exact_mod_cast Nat.minFac_sq_le_self hm.one_lt.le h
    have b := Real.log_le_log (pow_pos (by exact_mod_cast a.pos : (0:ℝ) < m.minFac) 2) t
    rw [Real.log_pow] at b
    rw [vonMangoldt_apply, if_pos hm]
    norm_num at b
    exact b
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  nlinarith [mul_nonneg (vonMangoldt_nonneg (n:=m)) (sub_nonneg.mpr aux)]

def H1 : Prop :=
  ∀ n : ℕ, 95 < n →
    let K := (9*n-1).sqrt + 3
    (K:ℝ) < 4 * ∑ k ∈ Icc 1 K, Λ (Nat.primeCounting (k*n))

def H2 : Prop :=
  ∀ n : ℕ, 95 < n →
    let K := (9*n-1).sqrt + 3
    8 * (∑ k ∈ Icc 1 K,
      let m := Nat.primeCounting (k*n)
      Λ m * (Real.log m - Λ m) / Real.log m) ≤ (K:ℝ)

theorem main : H1 → H2 → type_of% @OeisA237578.conjecture_3 := by
  intro low high n hn
  let K := (9*n-1).sqrt + 3
  have bound : (K:ℝ) < 3 * Real.sqrt n + 3 := by
    have a : ((9*n-1).sqrt : ℝ)^2 < 9 * (n:ℝ) := by
      exact_mod_cast (show (9*n-1).sqrt^2 < 9*n from
        lt_of_le_of_lt (Nat.sqrt_le' (9*n-1)) (by omega))
    have b : ((9*n-1).sqrt : ℝ) < 3 * Real.sqrt n := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n), Real.sqrt_nonneg (n:ℝ)]
    dsimp [K]
    push_cast
    linarith
  by_cases small : n ≤ 95
  · obtain ⟨a,b,c⟩ := seeds n hn small
    exact ⟨_,a,lt_of_le_of_lt (by exact_mod_cast b) bound,c⟩
  by_contra fail
  let f (k : ℕ) := Nat.primeCounting (k*n)
  have t : (∑ k ∈ Icc 1 K, Λ (f k)) ≤ 2 * ∑ k ∈ Icc 1 K,
      Λ (f k) * (Real.log (f k) - Λ (f k)) / Real.log (f k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    exact nonprime fun hp => fail ⟨k,a,lt_of_le_of_lt (by exact_mod_cast b) bound,hp⟩
  refine (not_le_of_gt (low n (by omega))) (le_trans ?_ (high n (by omega)))
  rw [show (8:ℝ) = 4*2 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left t (by norm_num)



end OMA.R_OeisA237578_conjecture_3_R2
