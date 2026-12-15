import OMAReductions.R_OeisA214497_conjecture_R1

/-! On multipliers 3j below a quarter of the dyadic modulus, even the prime
power indicators suffice. The univariate counts and a one-sided covariance
bound have separate roles, with no pointwise lower bound on pairs assumed. -/
-- Reduction OeisA214497.conjecture.R1.H2.R2 of step OeisA214497.conjecture.R1.H2
-- Credit: @Zihanbubu
namespace OMA.R_OeisA214497_conjecture_R1_H2_R2
open Finset
open scoped Classical

theorem root_bound (x n : ℕ) (hx : 1 < x) (hd : 2^n ∣ x^2-1) :
    2^n ≤ 2*(x+1) := by
  rw [show x^2-1 = (x-1)*(x+1) by
    have h : x-1+1=x := by omega
    have h2 : x^2-1+1=x^2 := Nat.sub_add_cancel (one_le_pow₀ (by omega))
    nlinarith [congrArg (· * x) h]] at hd
  by_cases e : Even x
  · have c : Nat.Coprime (2^n) ((x-1)*(x+1)) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left, Nat.odd_iff]
      rw [Nat.even_iff] at e
      rw [Nat.mul_mod, show (x-1)%2=1 by omega, show (x+1)%2=1 by omega]
    have : 2^n = 1 := Nat.eq_one_of_dvd_coprimes c dvd_rfl hd
    omega
  rw [Nat.even_iff] at e
  by_cases t : x%4=1
  · have c : Nat.Coprime (2^n) ((x+1)/2) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    have hh : 2^n ∣ (2*(x-1))*((x+1)/2) := by
      rw [show 2*(x-1)*((x+1)/2)=(x-1)*(x+1) by
        rw [mul_comm 2, mul_assoc, show 2*((x+1)/2)=x+1 by omega]]
      exact hd
    exact (Nat.le_of_dvd (by omega : 0 < 2*(x-1)) (c.dvd_of_dvd_mul_right hh)).trans (by omega)
  · have c : Nat.Coprime (2^n) ((x-1)/2) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    apply Nat.le_of_dvd (by omega)
    apply c.dvd_of_dvd_mul_right
    rw [mul_comm 2, mul_assoc, show 2*((x-1)/2)=x-1 by omega, mul_comm]
    exact hd

theorem twin_power (n m z : ℕ) (hn : 11 < n) (hm : 0 < m) (hs : 4*(m+1) < 2^n)
    (hz : z=m*2^n-1 ∨ z=m*2^n+1) (hw : IsPrimePow z) : Nat.Prime z := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hw
  by_cases h : k=1
  · simpa [h] using hp
  have big : 4 ∣ 2^n := pow_dvd_pow 2 (by omega : 2≤n)
  have d : 4 ∣ m*2^n := dvd_mul_of_dvd_right big _
  have b : 4*p^k < (2^n-2)^2 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hs (by positivity : 0 < (2:ℕ)^n)
    have h2 : 2^n-2+2=2^n := by omega
    nlinarith [show p^k ≤ m*2^n+1 by omega, congrArg (·^2) h2, congrArg (· * 2^n) h2]
  have impossible (x : ℕ) (hx : 1 < x) (hx2 : x^2≤p^k) (hd : 2^n ∣ x^2-1) : False := by
    have := root_bound x n hx hd
    have lt : 2*x < 2^n-2 := by nlinarith
    omega
  have pm : 0 < m*2^n := by positivity
  have ho : Odd p := by
    rw [Nat.odd_iff]
    by_contra h'
    have hh : 2 ∣ p^k := dvd_pow (by omega : 2 ∣ p) (by omega)
    omega
  rcases Nat.even_or_odd k with ⟨j,hj⟩ | odd
  · have eq : (p^j)^2=p^k := by rw [hj, pow_add, sq]
    have mod4 : (p^j)^2%4 ≠ 3 := by
      rw [Nat.pow_mod]; have := Nat.mod_lt (p^j) (by decide : 0 < 4)
      interval_cases (p^j)%4 <;> decide
    rw [eq] at mod4
    exfalso
    apply impossible (p^j) (one_lt_pow₀ hp.one_lt (by omega)) eq.le
    rw [eq, show p^k-1=m*2^n by omega]; exact dvd_mul_left _ _
  · have hpow : p^2 ≤ p^k := Nat.pow_le_pow_right hp.pos (by omega)
    exfalso
    apply impossible p hp.one_lt hpow
    have dd : 2^n ∣ (p^2)^k-1 := by
      rw [← pow_mul, mul_comm 2, pow_mul, show (p^k)^2-1=(p^k-1)*(p^k+1) by
        have : p^k-1+1=p^k := by omega
        have he : (p^k)^2-1+1=(p^k)^2 := Nat.sub_add_cancel (one_le_pow₀ (by omega))
        nlinarith [congrArg (· * p^k) this]]
      rcases hz with t|t
      · rw [show p^k+1=m*2^n by omega];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · rw [show p^k-1=m*2^n by omega];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [← geom_sum_mul_of_one_le (by nlinarith [hp.one_lt] : 1 ≤ p^2)] at dd
    have c : Nat.Coprime (2^n) (∑ a ∈ range k, (p^2)^a) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left, Nat.odd_iff, Finset.sum_nat_mod]
      have hh (j : ℕ) : (p^2)^j % 2 = 1 := Nat.odd_iff.mp ho.pow.pow
      simp_rw [hh]
      simp [Nat.odd_iff.mp odd]
    exact c.dvd_of_dvd_mul_left dd

def H1 : Prop := ∀ n : ℕ, 11 < n →
  let J := 2^n / 12 - 1
  let P := (Icc 1 J).filter fun j => IsPrimePow (3*j*2^n+1)
  let Q := (Icc 1 J).filter fun j => IsPrimePow (3*j*2^n-1)
  2*J ≤ n*P.card ∧ 2*J ≤ n*Q.card

def H2 : Prop := ∀ n : ℕ, 11 < n →
  let J := 2^n / 12 - 1
  let P := (Icc 1 J).filter fun j => IsPrimePow (3*j*2^n+1)
  let Q := (Icc 1 J).filter fun j => IsPrimePow (3*j*2^n-1)
  n^2*(P.card*Q.card) ≤ n^2*(J*(P ∩ Q).card) + 2*J^2

theorem main : H1 → H2 → OMA.R_OeisA214497_conjecture_R1.H2 := by
  intro A B n hn
  let J := 2^n / 12 - 1
  let P := (Icc 1 J).filter fun j => IsPrimePow (3*j*2^n+1)
  let Q := (Icc 1 J).filter fun j => IsPrimePow (3*j*2^n-1)
  have h : 2*J ≤ n*P.card ∧ 2*J ≤ n*Q.card := A n hn
  have d : n^2*(P.card*Q.card) ≤ n^2*(J*(P ∩ Q).card) + 2*J^2 := B n hn
  have jpos : 0 < J := by
    have : 2^5 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
    unfold J; omega
  have ne : (P ∩ Q).Nonempty := by
    by_contra hn'
    rw [not_nonempty_iff_eq_empty.mp hn', card_empty, mul_zero, mul_zero] at d
    nlinarith [Nat.mul_le_mul h.1 h.2]
  obtain ⟨j,hj⟩ := ne
  obtain ⟨a,b⟩ := mem_inter.mp hj
  obtain ⟨hij,hp⟩ := mem_filter.mp a
  obtain ⟨_,hq⟩ := mem_filter.mp b
  have := mem_Icc.mp hij
  unfold J at this
  have u : 4*(3*j+1) < 2^n := by omega
  have w : 3*j ≤ 3^n := by
    have : (2:ℕ)^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
    omega
  unfold OeisA214497.a
  rw [List.isSome_find?, List.any_eq_true]
  refine ⟨3^n - 3*j, List.mem_range.mpr (by omega), ?_⟩
  have hq' := twin_power n (3*j) _ hn (by omega) u (Or.inl rfl) hq
  have hp' := twin_power n (3*j) _ hn (by omega) u (Or.inr rfl) hp
  simp [Nat.sub_sub_self w,hq',hp']

end OMA.R_OeisA214497_conjecture_R1_H2_R2
