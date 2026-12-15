import OMAReductions.R_OeisA109909_conjecture_R1

-- Credit: @Zihanbubu
/-! A relative sieve. Both estimates are normalized by the fourth-root sifted set,
rather than an absolute Hardy-Littlewood prediction depending on n. -/
namespace OMA.R_OeisA109909_conjecture_R1_H2_R2
open Finset OeisA109909
open scoped Classical

theorem balanced (v : ℕ) (hv : 2 ≤ v) (h : v < v.minFac ^ 3) (hc : ¬ v.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ v = p*q := by
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  obtain ⟨q,eq⟩ := Nat.minFac_dvd v
  have hq : 2 ≤ q := by
    have := (Nat.not_prime_iff_minFac_lt hv).mp hc
    by_contra! h'
    have := Nat.mul_le_mul_left v.minFac (show q ≤ 1 by omega)
    rw [mul_one,← eq] at this
    omega
  have lo := Nat.minFac_le_of_dvd hq (show q ∣ v from ⟨v.minFac,by rw [mul_comm]; exact eq⟩)
  have hi : q < v.minFac^2 := by
    have e : v.minFac*q < v.minFac*(v.minFac^2) := by
      rw [← eq,← pow_succ']
      exact h
    exact Nat.lt_of_mul_lt_mul_left e
  refine ⟨v.minFac,q,hp,?_,lo,hi,eq⟩
  by_contra hn
  have dv : q ∣ v := ⟨v.minFac,by rw [mul_comm]; exact eq⟩
  have l := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) dv)
  exact (not_le_of_gt hi) ((Nat.pow_le_pow_left l 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n →
    let s := Icc 1 (n/2)
    let f := fun k : ℕ => k*(n-k)-1
    (s.filter fun k => f k < (f k).minFac^4).card ≤
      2 * (s.filter fun k => f k < (f k).minFac^3).card

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n →
    let s := Icc 1 (n/2)
    let f := fun k : ℕ => k*(n-k)-1
    2 * (s.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ f k = p*q).card <
      (s.filter fun k => f k < (f k).minFac^4).card

theorem main : H1 → H2 → OMA.R_OeisA109909_conjecture_R1.H2 := by
  intro h₁ h₂ n hn
  obtain ⟨k,hk,hb⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left ((h₂ n hn).trans_le (h₁ n hn)))
  obtain ⟨hk,hg⟩ := mem_filter.mp hk
  have bounds := mem_Icc.mp hk
  have low := Nat.mul_le_mul_right (n-k) bounds.1
  rw [one_mul] at low
  have hp : (k*(n-k)-1).Prime := by
    by_contra hc
    exact hb (mem_filter.mpr ⟨hk,balanced (k*(n-k)-1) (by omega) hg hc⟩)
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_Ico.mpr
    ⟨bounds.1,by omega⟩,rfl⟩,hp⟩⟩

end OMA.R_OeisA109909_conjecture_R1_H2_R2
