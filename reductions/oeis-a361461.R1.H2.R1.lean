import OMAReductions.R_oeis_a361461_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a361461_R1_H2_R1
open Finset OMA.S_oeis_a361461
open scoped Classical
noncomputable section

-- After S. Ruiz-Cabello, arXiv:1504.05041, Conjecture 3 and Propositions 4-5.
-- At higher levels a single shifted prime may supply several factors.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ p ∣ q + 1

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → 2 ≤ e →
    p ^ e ∣ ∏ q ∈ range (p ^ (e+1)), if q.Prime ∧ q ≠ 3 then q+1 else 1

lemma stepX (k : ℕ) (hk : 1 ≤ k) :
    x (k+1) = x k * ((k+1) / Nat.gcd (x k) (k+1) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [x, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),
    Nat.mul_succ, add_comm]

lemma posX (k : ℕ) : 0 < x k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; decide
    rw [stepX k (by omega)]
    exact Nat.mul_pos ih (Nat.succ_pos _)

lemma persists {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : x i ∣ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j hj ih => rw [stepX j (by omega)]; exact dvd_mul_of_dvd_left ih _

lemma before {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (n : ℕ) (hn : n < q) :
    ¬ q ∣ x n := by
  induction n with
  | zero => exact hq.not_dvd_one
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n; exact hq.not_dvd_one
    rw [stepX n (by omega)]
    intro h
    have hd := (hq.dvd_mul.mp h).resolve_left (ih (by omega))
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
    have := Nat.div_le_self (n+1) (Nat.gcd (x n) (n+1))
    have hh := hq.eq_two_or_odd
    have he : 2 ∣ x n := dvd_trans (show 2 ∣ x 3 by decide) (persists (by decide) (by omega))
    have hd2 : 2 ∣ Nat.gcd (x n) (n+1) := Nat.dvd_gcd he (by omega)
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (n+1) (posX n)) hd2
    have := Nat.div_lt_self (show 0 < n+1 by omega) hg
    omega

lemma primeX {n : ℕ} (h : (n+1).Prime) (hn : n+1 ≠ 3) :
    x (n+1) = x n * (n+1+1) := by
  have hn1 := h.two_le
  by_cases h2 : n+1 = 2
  · have : n = 1 := by omega
    subst n; decide
  have h5 : 5 ≤ n+1 := by have := h.eq_two_or_odd; omega
  have co := (h.coprime_iff_not_dvd.mpr (before h h5 n (by omega))).symm
  rw [stepX _ (by omega), co.gcd_eq_one, Nat.div_one]

lemma accumulate (k : ℕ) :
    (∏ q ∈ range (k+1), if q.Prime ∧ q ≠ 3 then q+1 else 1) ∣ x k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [prod_range_succ]
    split
    next h => rw [primeX h.1 h.2]; exact Nat.mul_dvd_mul ih dvd_rfl
    next =>
      rw [mul_one]
      by_cases he : k = 0
      · subst k; decide
      exact dvd_trans ih (persists (by omega) (by omega))

lemma supply (h₁ : H1) (h₂ : H2) {p : ℕ} (hp : p.Prime)
    (e k : ℕ) (he : 1 ≤ e) (hk : p^(e+1) ≤ k+1) : p^e ∣ x k := by
  have h2 := hp.two_le
  rcases he.eq_or_lt with h | h
  · subst e
    norm_num at hk ⊢
    by_cases hl : p < 5
    · have : p = 2 ∨ p = 3 := by have := hp.eq_two_or_odd; omega
      rcases this with rfl | rfl
      · norm_num at hk
        exact dvd_trans (show 2 ∣ x 3 by decide) (persists (by decide) (by omega))
      · norm_num at hk
        exact dvd_trans (show 3 ∣ x 2 by decide) (persists (by decide) (by omega))
    obtain ⟨q, hq, hlt, hd⟩ := h₁ p hp (by omega)
    have hq2 := hq.two_le
    have hq3 : q ≠ 3 := by have := Nat.le_of_dvd (Nat.succ_pos q) hd; omega
    apply dvd_trans _ (persists (i := q) (by omega) (by omega : q ≤ k))
    cases q with
    | zero => omega
    | succ q => rw [primeX hq hq3]; exact dvd_mul_of_dvd_right hd _
  · have hn : 1 ≤ p^(e+1) := pow_pos hp.pos _
    have hs := accumulate (p^(e+1)-1)
    rw [Nat.sub_add_cancel hn] at hs
    have hp2 : 2 ≤ p^(e+1) := by rw [pow_succ]; exact le_trans h2 (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
    exact dvd_trans (h₂ _ _ hp h) (dvd_trans hs (persists (by omega) (by omega)))

theorem main : H1 → H2 → OMA.R_oeis_a361461_R1.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨hk, hnot⟩ := hk
  let g := Nat.gcd (x k) (k+1)
  let m := (k+1) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (posX k)
  have hd : g ∣ k+1 := Nat.gcd_dvd_right _ _
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hg
  have eq : g * m = k+1 := Nat.mul_div_cancel' hd
  have hx : x (k+1) = x k * (m+1) := stepX k hk
  have hb : b k = m := by rw [b, hx, Nat.mul_div_cancel_left _ (posX k), Nat.add_sub_cancel]
  rw [hb] at hnot
  refine ⟨hk, ?_⟩
  by_cases he : m = 1
  · rw [hx, he, mul_comm]
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime he
  have hp2 : p^2 ≤ m := Nat.minFac_sq_le_self hm hnot
  have powers : ∀ j : ℕ, p^j ∣ g := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have big : p^(j+1+1) ≤ k+1 := by
        rw [show j+1+1 = j+2 by omega, pow_add, ← eq]
        exact Nat.mul_le_mul (Nat.le_of_dvd hg ih) hp2
      have sub : p^(j+1) ∣ k+1 := by
        rw [pow_succ, ← eq]
        exact Nat.mul_dvd_mul ih (Nat.minFac_dvd m)
      exact Nat.dvd_gcd (supply h₁ h₂ hp (j+1) k (by omega) big) sub
  have low : 2^g ≤ p^g := Nat.pow_le_pow_left hp.two_le _
  have := Nat.le_of_dvd hg (powers g)
  have : g < 2^g := Nat.lt_two_pow_self
  omega

end
end OMA.R_oeis_a361461_R1_H2_R1
