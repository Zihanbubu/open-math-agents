import FormalConjectures.OEIS.«130911»

/-!
# Propagation of a reserve for a signed prime walk
Use one initial block [4,64), then fourfold blocks. The hypotheses
concern only complete block sums and local excursions, respectively.
Credit: @Zihanbubu
-/
namespace OMA.R_OeisA130911_conjecture_R2
open Finset OeisA130911

def H1 : Prop :=
  let L := fun t : ℕ => if t = 0 then 4 else 16*4^t
  let D := fun t => ∑ i ∈ Ico (L t) (L (t+1)), signWeight (Nat.nth Nat.Prime i)
  ∀ t, D (t+1) ≤ (if t = 0 then 4 else 5) * D t

def H2 : Prop :=
  let L := fun t : ℕ => if t = 0 then 4 else 16*4^t
  let D := fun t => ∑ i ∈ Ico (L t) (L (t+1)), signWeight (Nat.nth Nat.Prime i)
  ∀ t n : ℕ, L t ≤ n → n ≤ L (t+1) →
    0 ≤ 4 * (∑ i ∈ Ico (L t) n, signWeight (Nat.nth Nat.Prime i)) +
      (if t = 0 then 0 else D t)

lemma inc (m n : ℕ) (h : m ≤ n) :
    a n = a m + ∑ i ∈ Ico m n, signWeight (Nat.nth Nat.Prime i) := by
  unfold a
  exact (sum_range_add_sum_Ico _ h).symm

theorem main : H1 → H2 → type_of% @OeisA130911.conjecture := by
  intro h₁ h₂ n hn
  let L := fun t : ℕ => if t = 0 then 4 else 16*4^t
  let D := fun t => ∑ i ∈ Ico (L t) (L (t+1)), signWeight (Nat.nth Nat.Prime i)
  have step : ∀ t, D (t+1) ≤ (if t = 0 then 4 else 5) * D t := h₁
  have rise (t : ℕ) : L t < L (t+1) := by
    cases t with
    | zero => norm_num [L]
    | succ t =>
      simp only [L, Nat.succ_ne_zero, if_false, pow_succ]
      have ht : 0 < 4^t := by positivity
      omega
  have reserve (t : ℕ) : (if t = 0 then 0 else D t) ≤ 4*a (L t) := by
    induction t with
    | zero => simp [L, a_4]
    | succ t ih =>
      have e : a (L (t+1)) = a (L t) + D t := inc _ _ (rise t).le
      have w := step t
      simp only [Nat.succ_ne_zero, if_false]
      by_cases ht : t = 0
      · rw [if_pos ht] at w ih
        linarith
      · rw [if_neg ht] at w ih
        linarith
  have cover (t : ℕ) : n ≤ L (t+1) → 0 ≤ a n := by
    induction t with
    | zero =>
      intro h
      have b : L 0 ≤ n := by simpa [L] using (show 4 ≤ n by omega)
      have w : 0 ≤ 4 * (∑ i ∈ Ico (L 0) n, signWeight (Nat.nth Nat.Prime i)) + (if (0:ℕ) = 0 then 0 else D 0) := h₂ 0 n b h
      rw [inc _ _ b]
      exact le_of_mul_le_mul_left (by
        rw [mul_zero, mul_add]
        exact add_nonneg (by simp [L,a_4]) (by simpa using w)) (by norm_num : (0:ℤ)<4)
    | succ t ih =>
      intro h
      by_cases b : n ≤ L (t+1)
      · exact ih b
      have c : L (t+1) ≤ n := by omega
      have w : 0 ≤ 4 * (∑ i ∈ Ico (L (t+1)) n, signWeight (Nat.nth Nat.Prime i)) +
          (if t+1 = 0 then 0 else D (t+1)) := h₂ (t+1) n c h
      rw [inc _ _ c]
      linarith [reserve (t+1)]
  have gr (t : ℕ) : t ≤ L t := by
    induction t with
    | zero => omega
    | succ t ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (rise t))
  exact cover n (le_trans (Nat.le_succ n) (gr _))

end OMA.R_OeisA130911_conjecture_R2
