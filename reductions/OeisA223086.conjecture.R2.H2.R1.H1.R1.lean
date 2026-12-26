import OMAReductions.R_OeisA223086_conjecture_R2_H2_R1

-- Reduction OeisA223086.conjecture.R2.H2.R1.H1.R1 of step OeisA223086.conjecture.R2.H2.R1.H1
-- Credit: @Zihanbubu
-- Parent: #347731. Inverse branches from @kyka776 (desk note #59936), via #267701.
-- Related discussion of ratios and small cycles: @SudoMichel (desk note #1930305).
/-
Look two steps apart, at (xᵢ, xᵢ₊₂) modulo three. The four lines through
zero cover a nonzero pair once and the origin four times. In this orbit
the diagonal is the centered interval [-4,4] modulo 27 and the origin
corresponds to 0 and ±3 modulo 27.

Two upper bounds on lines and a lower bound on the origin give enough
contractions along a subsequence. If all sufficiently late heights were
above the proposed envelope, rounding would be small on that whole tail.
An upper estimate on the compensated height then gives a contradiction.
-/
namespace OMA.R_OeisA223086_conjecture_R2_H2_R1_H1_R1

open Function Finset

/-- Upper bound for a centered interval of residues modulo 27. -/
def H1 : Prop :=
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let x := fun i : ℕ => g^[i] 64
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    500 * ∑ i ∈ range n, (if x i % 27 ≤ 4 ∨ 23 ≤ x i % 27 then 1 else 0 : ℕ) ≤ 167*n

/-- Upper bound on the anti-diagonal two steps apart. -/
def H2 : Prop :=
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let x := fun i : ℕ => g^[i] 64
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    500 * ∑ i ∈ range n, (if (x i + x (i+2)) % 3 = 0 then 1 else 0 : ℕ) ≤ 167*n

/-- Only a subsequence is needed for the three central multiples of three. -/
def H3 : Prop :=
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let x := fun i : ℕ => g^[i] 64
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    111*n ≤ 1000 * ∑ i ∈ range n,
      (if x i % 27 = 0 ∨ x i % 27 = 3 ∨ x i % 27 = 24 then 1 else 0 : ℕ)

lemma lines (a b : ℕ) :
    (if a % 3 = 0 then 1 else 0 : ℕ) + (if b % 3 = 0 then 1 else 0) +
    (if a % 3 = b % 3 then 1 else 0) + (if (a+b) % 3 = 0 then 1 else 0) =
    1 + 3 * (if a % 3 = 0 ∧ b % 3 = 0 then 1 else 0) := by
  rw [Nat.add_mod]
  split_ifs <;> omega

lemma two_steps (a b c : ℕ)
    (h : b = if a % 3 = 0 then 2*a/3 else if a % 3 = 1 then (4*a-1)/3 else (4*a+1)/3)
    (j : c = if b % 3 = 0 then 2*b/3 else if b % 3 = 1 then (4*b-1)/3 else (4*b+1)/3) :
    (a % 3 = c % 3 ↔ a % 27 ≤ 4 ∨ 23 ≤ a % 27) ∧
    (a % 3 = 0 ∧ c % 3 = 0 ↔ a % 27 = 0 ∨ a % 27 = 3 ∨ a % 27 = 24) := by
  split_ifs at h j <;> constructor <;> omega

lemma incidence (x : ℕ → ℕ)
    (nextx : ∀ i, x (i+1) = if x i % 3 = 0 then 2*x i/3
      else if x i % 3 = 1 then (4*x i-1)/3 else (4*x i+1)/3)
    (n : ℕ) (hn : 2000 ≤ n)
    (ha : 500 * ∑ i ∈ range n, (if x i % 27 ≤ 4 ∨ 23 ≤ x i % 27 then 1 else 0 : ℕ) ≤ 167*n)
    (hb : 500 * ∑ i ∈ range n, (if (x i + x (i+2)) % 3 = 0 then 1 else 0 : ℕ) ≤ 167*n)
    (hc : 111*n ≤ 1000 * ∑ i ∈ range n,
      (if x i % 27 = 0 ∨ x i % 27 = 3 ∨ x i % 27 = 24 then 1 else 0 : ℕ)) :
    83*n ≤ 250 * ∑ i ∈ range n, (if x i % 3 = 0 then 1 else 0 : ℕ) := by
  let u := fun i => (if x i % 3 = 0 then 1 else 0 : ℕ)
  have row (i : ℕ) : u i + u (i+2) +
      (if x i % 27 ≤ 4 ∨ 23 ≤ x i % 27 then 1 else 0) +
      (if (x i + x (i+2)) % 3 = 0 then 1 else 0) =
      1 + 3 * (if x i % 27 = 0 ∨ x i % 27 = 3 ∨ x i % 27 = 24 then 1 else 0) := by
    obtain ⟨d,o⟩ := two_steps (x i) (x (i+1)) (x (i+2)) (nextx i) (nextx (i+1))
    simp only [← d, ← o]
    exact lines _ _
  have eq := congrArg (fun f : ℕ → ℕ => ∑ i ∈ range n, f i) (funext row)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, mul_one] at eq
  have ends : (∑ i ∈ range n, u (i+2)) + u 0 + u 1 =
      (∑ i ∈ range n, u i) + u n + u (n+1) := by
    clear hn ha hb hc eq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, show n+1+1 = n+2 by rfl]
      omega
  have ub (i : ℕ) : u i ≤ 1 := by unfold u; split <;> decide
  change 83*n ≤ 250 * ∑ i ∈ range n, u i
  have h0 := ub n
  have h1 := ub (n+1)
  omega

lemma height (x z : ℕ → ℕ)
    (step : ∀ i, 3 * ((x (i+1) : ℚ) * 2^(z (i+1))) ≤
      (4 * (x i : ℚ) + 1) * 2^(z i))
    (many : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 83*n ≤ 250*z n) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (x n : ℚ) ≤ (53/50 : ℚ)^n := by
  intro L
  by_contra! high
  let r : ℚ := 683/512
  let s : ℚ := 53/50
  let w := fun i => (x i : ℚ) * 2^(z i)
  have hr : 0 < r := by unfold r; norm_num
  have hs : 1 < s := by unfold s; norm_num
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt 512 hs
  let M := max L m
  have large (i : ℕ) (hi : M ≤ i) : 512 < (x i : ℚ) :=
    (hm.trans_le (pow_le_pow_right₀ hs.le ((le_max_right L m).trans hi))).trans
      (high i ((le_max_left L m).trans hi))
  let c := w M / r^M
  have upper (n : ℕ) (hn : M ≤ n) : w n ≤ c * r^n := by
    induction n, hn using Nat.le_induction with
    | base => unfold c; rw [div_mul_cancel₀ _ (by positivity)]
    | succ i hi ih =>
      have roundoff : 4 * (x i : ℚ) + 1 ≤ 3 * (x i : ℚ) * r := by
        unfold r
        linarith only [large i hi]
      have a := (step i).trans (mul_le_mul_of_nonneg_right roundoff (by positivity))
      have one : w (i+1) ≤ w i * r := by unfold w; linarith only [a]
      rw [pow_succ, ← mul_assoc]
      exact one.trans (mul_le_mul_of_nonneg_right ih hr.le)
  let B := s^250 * 2^83
  have gap : 1 < B / r^250 := by unfold B s r; norm_num
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (c^250) gap
  obtain ⟨n,hn,hz⟩ := many (max M k)
  have hn' := (le_max_left M k).trans hn
  have big := hk.trans_le (pow_le_pow_right₀ gap.le ((le_max_right M k).trans hn))
  rw [div_pow B, lt_div_iff₀ (by positivity)] at big
  have low : s^n ≤ (x n : ℚ) := (high n ((le_max_left L m).trans hn')).le
  have hs' : 0 < s := by linarith only [hs]
  apply big.not_ge
  calc
    B^n = (s^n)^250 * (2 : ℚ)^(83*n) := by
      unfold B
      rw [mul_pow, pow_right_comm s, pow_mul]
    _ ≤ (x n : ℚ)^250 * (2 : ℚ)^(250*z n) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) low 250)
        (pow_le_pow_right₀ (by norm_num) hz) (by positivity) (by positivity)
    _ = (w n)^250 := by unfold w; rw [mul_pow, ← pow_mul, Nat.mul_comm]
    _ ≤ (c * r^n)^250 := pow_le_pow_left₀ (by unfold w; positivity) (upper n hn') 250
    _ = _ := by rw [mul_pow, pow_right_comm r]

theorem main : H1 → H2 → H3 → OMA.R_OeisA223086_conjecture_R2_H2_R1.H1 := by
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let x := fun i : ℕ => g^[i] 64
  let z := fun n => ∑ i ∈ range n, (if x i % 3 = 0 then 1 else 0 : ℕ)
  intro a b c
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  have nextx (i : ℕ) : x (i+1) = g (x i) := iterate_succ_apply' g i 64
  apply height x z
  · intro i
    let d := (if x i % 3 = 0 then 1 else 0 : ℕ)
    have e : 3 * (x (i+1) * 2^d) ≤ 4 * x i + 1 := by
      rw [nextx]; unfold g d
      split_ifs <;> norm_num <;> omega
    have q : 3 * ((x (i+1) : ℚ) * 2^d) ≤ 4 * (x i : ℚ) + 1 := by exact_mod_cast e
    have zz : z (i+1) = z i + d := sum_range_succ _ _
    rw [zz, pow_add, mul_comm ((2 : ℚ)^(z i)), ← mul_assoc (x (i+1) : ℚ),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right q (by positivity)
  · intro L
    obtain ⟨n,hn,hc⟩ := c (max (max L 2000) (max A B))
    exact ⟨n, by omega, incidence x nextx n (by omega) (ha n (by omega)) (hb n (by omega)) hc⟩

end OMA.R_OeisA223086_conjecture_R2_H2_R1_H1_R1
