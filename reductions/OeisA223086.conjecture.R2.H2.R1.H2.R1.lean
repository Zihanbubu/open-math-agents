import OMAReductions.R_OeisA223086_conjecture_R2_H2_R1

-- Reduction OeisA223086.conjecture.R2.H2.R1.H2.R1 of step OeisA223086.conjecture.R2.H2.R1.H2
-- Credit: @Zihanbubu
-- Parent: #347731. Inverse branches from @kyka776 (desk note #59936), via #267701.
-- Related discussion of ratios and small cycles: @SudoMichel (desk note #1930305).
/-
Accelerate through each run of contractions and the following expansion.
Starting from y with k = v₃(y), a block takes k+1 steps. Its first (k-1)₊
inputs, and only those, are multiples of nine. On the accelerated orbit
we separate the incidence of nonempty runs from their mean excess length.
No bound on the maximum length of a run is required. A prefix ending in
a block can omit at most two non-hits from the end of that block.
-/
namespace OMA.R_OeisA223086_conjecture_R2_H2_R1_H2_R1

open Function Finset

/-- At most 27/80 of the blocks start with a contraction, eventually. -/
def H1 : Prop :=
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let jump := fun y : ℕ => g^[y.factorization 3 + 1] y
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    80 * ∑ i ∈ range m, (if (jump^[i] 64) % 3 = 0 then 1 else 0 : ℕ) ≤ 27 * m

/-- On nonempty runs the mean number of contractions after the first
is eventually at most 101/200, expressed without a denominator. -/
def H2 : Prop :=
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let jump := fun y : ℕ => g^[y.factorization 3 + 1] y
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    200 * ∑ i ∈ range m, ((jump^[i] 64).factorization 3 - 1) ≤
    101 * ∑ i ∈ range m, (if (jump^[i] 64) % 3 = 0 then 1 else 0 : ℕ)

lemma starts (y : ℕ) (hy : 0 < y) : y % 3 = 0 ↔ y.factorization 3 ≠ 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => (Nat.prime_three.factorization_pos_of_dvd hy.ne' h).ne',
    Nat.dvd_of_factorization_pos⟩

lemma drop (y k : ℕ) (hy : 0 < y) (hk : y.factorization 3 = k + 1) :
    (2*y/3).factorization 3 = k ∧ (y % 9 = 0 ↔ k ≠ 0) := by
  obtain ⟨a, rfl⟩ := Nat.dvd_of_factorization_pos (show y.factorization 3 ≠ 0 by omega)
  have ha : 0 < a := by omega
  rw [Nat.factorization_mul (by decide : 3 ≠ 0) ha.ne', Finsupp.add_apply,
    Nat.prime_three.factorization_self] at hk
  have he : a.factorization 3 = k := by omega
  rw [show 2*(3*a)/3 = 2*a by omega, Nat.factorization_mul (by decide : 2 ≠ 0) ha.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), he]
  have := starts a ha
  omega

lemma inside (x S : ℕ → ℕ) (pos : ∀ i, 0 < x i)
    (contract : ∀ i, x i % 3 = 0 → x (i+1) = 2*x i/3)
    (count : ∀ i, S (i+1) = S i + (if x i % 9 = 0 then 1 else 0))
    (k t h : ℕ) (hk : (x t).factorization 3 = k) (hh : h ≤ k+1) :
    S (t+h) = S t + min h (k-1) := by
  induction k generalizing t h with
  | zero =>
    have := starts (x t) (pos t)
    have hn : x t % 9 ≠ 0 := by omega
    interval_cases h <;> simp [count, hn]
  | succ k ih =>
    cases h with
    | zero => simp
    | succ h =>
      have hm : x t % 3 = 0 := (starts (x t) (pos t)).mpr (by omega)
      obtain ⟨hv, hr⟩ := drop (x t) k (pos t) hk
      rw [← contract t hm] at hv
      rw [show t+h.succ = t+1+h by omega, ih (t+1) h hv (by omega), count t]
      split <;> omega

lemma budget (m c e : ℕ) (hm : 200 ≤ m) (hc : 80*c ≤ 27*m) (he : 200*e ≤ 101*c) :
    360*e + 82 ≤ 41*(m+c+e) := by omega

theorem main : H1 → H2 → OMA.R_OeisA223086_conjecture_R2_H2_R1.H2 := by
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let x := fun i : ℕ => g^[i] 64
  let S := fun n => ∑ i ∈ range n, (if x i % 9 = 0 then 1 else 0 : ℕ)
  let jump := fun y : ℕ => g^[y.factorization 3 + 1] y
  let y := fun i : ℕ => jump^[i] 64
  let k := fun i => (y i).factorization 3
  let C := fun m => ∑ i ∈ range m, (if y i % 3 = 0 then 1 else 0 : ℕ)
  let E := fun m => ∑ i ∈ range m, (k i - 1)
  let T := fun m => ∑ i ∈ range m, (k i + 1)
  change (∃ M, ∀ m, M ≤ m → 80*C m ≤ 27*m) →
    (∃ M, ∀ m, M ≤ m → 200*E m ≤ 101*C m) →
    ∃ N, ∀ n, N ≤ n → 360*S n ≤ 41*n
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  have nextx (i : ℕ) : x (i+1) = g (x i) := iterate_succ_apply' g i 64
  have pos (i : ℕ) : 0 < x i := by
    induction i with
    | zero => exact (by decide : 0 < 64)
    | succ i ih => rw [nextx]; unfold g; split_ifs <;> omega
  have contract (i : ℕ) (hi : x i % 3 = 0) : x (i+1) = 2*x i/3 := by
    rw [nextx]; exact if_pos hi
  have count (i : ℕ) : S (i+1) = S i + (if x i % 9 = 0 then 1 else 0) :=
    sum_range_succ _ _
  have time (m : ℕ) : T (m+1) = T m + (k m + 1) := sum_range_succ _ _
  have sync (m : ℕ) : x (T m) = y m := by
    induction m with
    | zero => simp [T,x,y]
    | succ m ih =>
      rw [time, Nat.add_comm (T m)]
      change g^[k m + 1 + T m] 64 = jump^[m+1] 64
      rw [iterate_add_apply, iterate_succ_apply' jump]
      change g^[k m + 1] (x (T m)) = jump (y m)
      rw [ih]
  have segment (m h : ℕ) (hh : h ≤ k m + 1) :
      S (T m + h) = S (T m) + min h (k m - 1) :=
    inside x S pos contract count (k m) (T m) h (by rw [sync]) hh
  have totals (m : ℕ) : S (T m) = E m ∧ T m = m + C m + E m := by
    induction m with
    | zero => simp [S,T,C,E]
    | succ m ih =>
      have hp : 0 < y m := sync m ▸ pos (T m)
      have iff_k : y m % 3 = 0 ↔ k m ≠ 0 := starts _ hp
      have ec : C (m+1) = C m + (if y m % 3 = 0 then 1 else 0) := sum_range_succ _ _
      have ee : E (m+1) = E m + (k m - 1) := sum_range_succ _ _
      rw [time, segment m (k m + 1) le_rfl, ec, ee]
      split <;> omega
  let M := max 200 (max A B)
  have bound (m : ℕ) (hm : M ≤ m) : 360*S (T m) + 82 ≤ 41*T m := by
    rw [(totals m).1, (totals m).2]
    unfold M at hm
    exact budget m (C m) (E m) (by omega) (ha m (by omega)) (hb m (by omega))
  refine ⟨T M, ?_⟩
  intro n hn
  have extend (m : ℕ) (hm : M ≤ m) (last : n ≤ T m) : 360*S n ≤ 41*n := by
    induction m, hm using Nat.le_induction with
    | base =>
      have he : n = T M := by omega
      rw [he]
      have := bound M le_rfl
      omega
    | succ m hm ih =>
      by_cases h : n ≤ T m
      · exact ih h
      have hb' := bound (m+1) (by omega)
      rw [time] at last hb'
      have part := segment m (n - T m) (by omega)
      rw [Nat.add_sub_of_le (by omega : T m ≤ n)] at part
      rw [segment m (k m + 1) le_rfl] at hb'
      omega
  exact extend (max M n) (le_max_left _ _) (by have := totals (max M n); omega)

end OMA.R_OeisA223086_conjecture_R2_H2_R1_H2_R1
