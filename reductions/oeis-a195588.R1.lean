import OMAStatements.S_oeis_a195588

-- Reduction oeis-a195588.R1 of A195588: a(n) = Sum_{k=0..2*n} (-1)^k * moebius(2*n-k+1) * moebius(k+1).
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
From two parity-sensitive statistics to recurrence of each integer.

Reflect about the middle of the convolution. The singleton middle
summand accounts for parity bias. Work on the two lattices separately:
a coarse mass lower bound on a growing window, and a bound on the
excess of equal-value pairs over distance-two pairs. The latter controls
the sum of squared differences of counts. If the window had a hole,
telescoping would give too little mass. Both estimates remain open.
-/

open OMA.S_oeis_a195588 ArithmeticFunction Finset
private theorem reflect23 (n : ℕ) :
    a n = 2 * (∑ k ∈ Finset.range n,
      (-1:ℤ)^k * moebius (2*n-k+1) * moebius (k+1)) +
      (-1:ℤ)^n * moebius (n+1)^2 := by
  let f := fun k => (-1:ℤ)^k * moebius (2*n-k+1) * moebius (k+1)
  have eq (j : ℕ) (hj : j ∈ range n) : f (n+1+(n-1-j)) = f j := by
    have lt := mem_range.mp hj
    have neg : (-1:ℤ)^(n+1+(n-1-j)) = (-1:ℤ)^j := by
      rw [show n+1+(n-1-j) = j + 2*(n-j) by omega,pow_add,pow_mul]
      norm_num
    unfold f
    rw [neg,show 2*n-(n+1+(n-1-j))+1 = j+1 by omega,
      show n+1+(n-1-j)+1 = 2*n-j+1 by omega]
    ring
  have endsum : (∑ k ∈ range n, f (n+1+k)) = ∑ k ∈ range n, f k := by
    rw [← sum_range_reflect (fun k => f (n+1+k)) n]
    exact sum_congr rfl eq
  have mid : f n = (-1:ℤ)^n * moebius (n+1)^2 := by
    unfold f
    rw [show 2*n-n+1=n+1 by omega]
    ring
  change (∑ k ∈ range (2*n+1), f k) = 2 * (∑ k ∈ range n, f k) + _
  rw [show 2*n+1=n+1+n by omega,sum_range_add,endsum,sum_range_succ,mid]
  ring

private theorem occupied23 (M : ℕ) (hM : 1200 < M) (c : ℕ → ℤ)
    (mass : (M:ℤ)^7 ≤ 100 * (∑ i ∈ range (2*M+1), c i))
    (pair : (∑ i ∈ range (2*M+1), ((c i)^2 + (c (i+1))^2)) ≤
      (M:ℤ)^8 + 2 * (∑ i ∈ range (2*M+1), c i * c (i+1)))
    (j : ℕ) (hj : j ≤ 2*M) : c j ≠ 0 := by
  have energy : (∑ i ∈ range (2*M+1), (c i-c (i+1))^2) ≤ (M:ℤ)^8 := by
    simp_rw [show ∀ i, (c i-c (i+1))^2 = (c i)^2 + (c (i+1))^2 -
      2*(c i*c (i+1)) from fun i => by ring]
    rw [sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have walk (i : ℕ) (hi : i ≤ 2*M) : |c 0 - c i| ≤ (i:ℤ)*M^4 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a : (c i - c (i+1))^2 ≤ (M:ℤ)^8 :=
        le_trans (single_le_sum (f := fun k => (c k - c (k+1))^2)
          (fun _ _ => sq_nonneg _) (mem_range.mpr (show i < 2*M+1 by omega))) energy
      have step : |c i - c (i+1)| ≤ (M:ℤ)^4 := by
        rw [show (M:ℤ)^8 = ((M:ℤ)^4)^2 by ring] at a
        nlinarith [sq_abs (c i - c (i+1)),show (0:ℤ) ≤ M^4 by positivity]
      have z := abs_sub_le (c 0) (c i) (c (i+1))
      push_cast
      linarith [ih (by omega)]
  intro zero
  have up (i : ℕ) (hi : i ∈ range (2*M+1)) : c i ≤ 4*(M:ℤ)^5 := by
    have h := walk j hj
    rw [zero,sub_zero] at h
    have il : i ≤ 2*M := Nat.le_of_lt_succ (mem_range.mp hi)
    have mul (k : ℕ) (hk : k ≤ 2*M) : (k:ℤ)*M^4 ≤ 2*(M:ℤ)^5 := by
      have q : (k:ℤ) ≤ 2*(M:ℤ) := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_right q (show (0:ℤ) ≤ M^4 by positivity)]
    linarith [(abs_le.mp (walk i il)).1,(abs_le.mp h).2,mul i il,mul j hj]
  have tot := Finset.sum_le_sum up
  rw [sum_const,card_range,nsmul_eq_mul] at tot
  push_cast at tot
  have h : (1200:ℤ) < M := by exact_mod_cast hM
  have big := mul_lt_mul_of_pos_right h (show (0:ℤ) < M^6 by positivity)
  have small := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ M by omega)
    (show (0:ℤ) ≤ M^5 by positivity)
  linarith


namespace OMA.R_oeis_a195588_R1

def H1 : Prop :=
  let C := fun (M : ℕ) (r : ℤ) (i : ℕ) =>
    (∑ n ∈ Finset.Ico (M^12) (2*M^12),
      if 2 * (∑ k ∈ Finset.range n, (-1:ℤ)^k * moebius (2*n-k+1) * moebius (k+1)) + (-1:ℤ)^n * moebius (n+1)^2 = 2*((i:ℤ)-M) + r then (1:ℤ) else 0)
  ∀ r : ℤ, 0 ≤ r → r ≤ 1 → ∀ B : ℕ, ∃ M > B,
    (M:ℤ)^7 ≤ 100 * (∑ i ∈ Finset.range (2*M+1), C M r i)

def H2 : Prop :=
  let C := fun (M : ℕ) (r : ℤ) (i : ℕ) =>
    (∑ n ∈ Finset.Ico (M^12) (2*M^12),
      if a n = 2*((i:ℤ)-M) + r then (1:ℤ) else 0)
  ∀ r : ℤ, 0 ≤ r → r ≤ 1 → ∃ B : ℕ, ∀ M > B,
    (∑ i ∈ Finset.range (2*M+1), ((C M r i)^2 + (C M r (i+1))^2)) ≤
    (M:ℤ)^8 + 2 * (∑ i ∈ Finset.range (2*M+1), C M r i * C M r (i+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195588.main := by
  intro low smooth m hfin
  obtain ⟨K,hK⟩ := Set.Finite.bddAbove hfin
  let r : ℤ := m % 2
  have hr : 0 ≤ r := by unfold r;omega
  have hr' : r ≤ 1 := by unfold r;omega
  obtain ⟨B,hB⟩ := smooth r hr hr'
  obtain ⟨M,hM,hm⟩ := low r hr hr' (1200+B+K+m.natAbs)
  let c := fun i : ℕ => ∑ n ∈ Ico (M^12) (2*M^12),
    if a n = 2*((i:ℤ)-M) + r then (1:ℤ) else 0
  have mass : (M:ℤ)^7 ≤ 100 * ∑ i ∈ range (2*M+1), c i := by
    unfold c
    simp_rw [reflect23]
    exact hm
  let j := ((M:ℤ) + m/2).toNat
  have hj : j ≤ 2*M := by unfold j;omega
  have value : 2*((j:ℤ)-M)+r = m := by unfold j r;omega
  apply occupied23 M (by omega) c mass (hB M (by omega)) j hj
  apply Finset.sum_eq_zero
  intro n hn
  refine if_neg ?_
  rw [value]
  intro he
  have u : n ≤ K := hK (show n ∈ {k | a k = m} from he)
  have l := (mem_Ico.mp hn).1
  have p : M ≤ M^12 := Nat.le_self_pow (by decide) M
  omega

end OMA.R_oeis_a195588_R1
