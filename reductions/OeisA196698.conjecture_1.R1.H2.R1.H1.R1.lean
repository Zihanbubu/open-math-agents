import OMAReductions.R_OeisA196698_conjecture_1_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu

namespace OMA.R_OeisA196698_conjecture_1_R1_H2_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

/-! Starting from the candidate set in @Alewawa's reduction, shorten the
trial division and switch the loss to two product regions. The cofactor
window is p² ≤ q < p³. There is no primality test of the candidate in
either input, and neither product region uses the least-factor function. -/

private def pool (n : ℕ) : Finset ℕ :=
  (range n).biUnion fun k =>
    {3^n + 3^k + 1, 3^n + 3^k - 1, 3^n - 3^k + 1, 3^n - 3^k - 1}

private def shortList (n : ℕ) :=
  (pool n).filter fun m => 2 ≤ m ∧ m < m.minFac^4

private def two (n : ℕ) :=
  (pool n).filter fun m => ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ p^2 ≤ q ∧ q < p^3 ∧ m = p*q

private def three (n : ℕ) :=
  (pool n).filter fun m => ∃ p a b : ℕ,
    p.Prime ∧ a.Prime ∧ b.Prime ∧ p ≤ a ∧ a ≤ b ∧ a*b < p^3 ∧ m = p*(a*b)

private theorem peel {m : ℕ} (hm : 2 ≤ m) (hc : ¬m.Prime) :
    ∃ q : ℕ, 2 ≤ q ∧ m = m.minFac*q ∧ m.minFac ≤ q.minFac := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have h0 : q ≠ 0 := by intro h; rw [h,mul_zero] at hq; omega
  have h1 : q ≠ 1 := by
    intro h
    rw [h,mul_one] at hq
    exact hc (hq.symm ▸ hp)
  exact ⟨q,by omega,hq,Nat.minFac_le_of_dvd (Nat.minFac_prime h1).two_le
    ((Nat.minFac_dvd q).trans (show q ∣ m from ⟨m.minFac,hq.trans (mul_comm _ _)⟩))⟩

private theorem classify {n m : ℕ} (hm : m ∈ shortList n) (h : m.minFac^3 ≤ m) :
    m ∈ two n ∪ three n := by
  obtain ⟨hpool,hm2,h4⟩ := mem_filter.mp hm
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hc : ¬m.Prime := by
    intro prime
    rw [prime.minFac_eq] at h
    have lt : m < m^2 := by nlinarith
    exact (not_le.mpr lt) ((Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 3)).trans h)
  obtain ⟨q,hq,e,hmin⟩ := peel hm2 hc
  have lo : m.minFac^2 ≤ q := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [← e,← pow_succ']
    exact h
  have hi : q < m.minFac^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m.minFac)
    rw [← e,← pow_succ']
    exact h4
  by_cases pq : q.Prime
  · exact mem_union_left _ (mem_filter.mpr ⟨hpool,m.minFac,q,hp,pq,lo,hi,e⟩)
  obtain ⟨b,hb,eb,hh⟩ := peel hq pq
  have pb : b.Prime := by
    by_contra nb
    have low : m.minFac^2 ≤ b :=
      (Nat.pow_le_pow_left (hmin.trans hh) 2).trans (Nat.minFac_sq_le_self (by omega) nb)
    apply (not_le.mpr hi)
    rw [pow_succ',eb]
    exact Nat.mul_le_mul hmin low
  exact mem_union_right _ (mem_filter.mpr ⟨hpool,m.minFac,q.minFac,b,hp,
    Nat.minFac_prime (by omega),pb,hmin,hh.trans (Nat.minFac_le (by omega)),
    by rwa [← eb],by rwa [← eb]⟩)

/-- Nonvanishing at the shorter, fourth-root cutoff. -/
def H1 : Prop := ∀ n : ℕ, 14 < n → 0 < (shortList n).card

/-- The two product regions cost at most three quarters of the short count. -/
def H2 : Prop := ∀ n : ℕ, 14 < n →
  4 * ((two n).card + (three n).card) ≤ 3 * (shortList n).card

theorem main : H1 → H2 → OMA.R_OeisA196698_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  have hs := h1 n hn
  have hl := h2 n hn
  have hu := card_union_le (two n) (three n)
  obtain ⟨m,hm,hnm⟩ := exists_mem_notMem_of_card_lt_card
    (show (two n ∪ three n).card < (shortList n).card by omega)
  change ((pool n).filter fun x => 2 ≤ x ∧ x < x.minFac^3).Nonempty
  obtain ⟨ha,hb,_⟩ := mem_filter.mp hm
  exact ⟨m,mem_filter.mpr ⟨ha,hb,lt_of_not_ge fun h => hnm (classify hm h)⟩⟩

end
end OMA.R_OeisA196698_conjecture_1_R1_H2_R1_H1_R1

