import OMAReductions.R_oeis_a396066_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a396066_R1_H1_R1
open Finset OMA.S_oeis_a396066
open scoped Classical
noncomputable section

/- In the block [t²,2t²) we sieve out prime factors at most t³.
   The first input only asks for rough values, possibly composite.
   The second is an upper bound for balanced two-factor representations
   and allows the sifted set to be empty. Neither involves the walk. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → ∀ B : ℕ, ∃ t k : ℕ,
    B < t ∧ t^2 ≤ k ∧ k < 2*t^2 ∧ t^3 < (x^4+k^4).minFac

def H2 : Prop :=
  ∀ x : ℕ, 0 < x → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let I := Ico (t^2) (2*t^2)
    2 * (I.filter (fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      t^3 < p ∧ t^3 < q ∧ x^4+k^4 = p*q)).card ≤
      (I.filter (fun k => t^3 < (x^4+k^4).minFac)).card

lemma two_factors (N z : ℕ) (large : 2 ≤ N) (small : N < z^3)
    (rough : z < N.minFac) (composite : ¬ N.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ z < q ∧ N = p*q := by
  have hp := Nat.minFac_prime (show N ≠ 1 by omega)
  have hlt := (Nat.not_prime_iff_minFac_lt large).mp composite
  obtain ⟨q,hq⟩ := Nat.minFac_dvd N
  have q2 : 2 ≤ q := by
    by_contra! bad
    have h : N.minFac * q ≤ N.minFac * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [mul_one, ← hq] at h
    omega
  have dq : q ∣ N := by
    exact ⟨N.minFac,hq.trans (Nat.mul_comm _ _)⟩
  have minle := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) dq)
  refine ⟨N.minFac,q,hp,?_,rough,lt_of_lt_of_le rough (Nat.minFac_le_of_dvd q2 dq),hq⟩
  by_contra bad
  apply (not_le_of_gt small)
  calc
    z^3 = z*z^2 := by ring
    _ ≤ N.minFac * q.minFac^2 := Nat.mul_le_mul rough.le
      (Nat.pow_le_pow_left (rough.le.trans minle) 2)
    _ ≤ N.minFac * q := Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self (by omega) bad)
    _ = N := hq.symm

lemma fresh (h1 : H1) (h2 : H2) (x B : ℕ) (hx : 0 < x) :
    ∃ k : ℕ, B < k ∧ (x^4+k^4).Prime := by
  obtain ⟨T,hT⟩ := h2 x hx
  obtain ⟨t,j,ht,hj,hj',hj''⟩ := h1 x hx (B+x+T+17)
  let I := Ico (t^2) (2*t^2)
  let R := I.filter (fun k => t^3 < (x^4+k^4).minFac)
  let S := I.filter (fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    t^3 < p ∧ t^3 < q ∧ x^4+k^4 = p*q)
  have hR : 0 < R.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hj'⟩,hj''⟩⟩
  have hs : 2*S.card ≤ R.card := hT t (by omega)
  obtain ⟨k,hk,ns⟩ := exists_mem_notMem_of_card_lt_card (show S.card < R.card by omega)
  obtain ⟨hi,rough⟩ := mem_filter.mp hk
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  have ht' : 17 < t := by omega
  have pos : 0 < t := by omega
  have tt : t ≤ t^2 := by nlinarith
  refine ⟨k,by omega,?_⟩
  by_contra bad
  have big : 2 ≤ x^4+k^4 := by
    have : 2^4 ≤ k^4 := Nat.pow_le_pow_left (by omega) _
    omega
  have bound : x^4+k^4 < (t^3)^3 := by
    calc
      x^4+k^4 ≤ (t^2)^4 + (2*t^2)^4 :=
        Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left up.le _)
      _ = 17*t^8 := by ring
      _ < t*t^8 := Nat.mul_lt_mul_of_pos_right ht' (by positivity)
      _ = (t^3)^3 := by ring
  exact ns (mem_filter.mpr ⟨hi,two_factors _ _ big bound rough bad⟩)

theorem main : H1 → H2 → OMA.R_oeis_a396066_R1.H1 := by
  intro h1 h2
  have pos (n : ℕ) : 0 < (terms n).headD 0 := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      obtain ⟨k,hk,pr⟩ := fresh h1 h2 _ (terms n).sum ih
      have newk : k ∉ terms n := fun h => (not_le_of_gt hk) (List.le_sum_of_mem h)
      let A := {j : ℕ | 0 < j ∧ j ∉ terms n ∧ ((terms n).headD 0 ^ 4 + j ^ 4).Prime}
      have hA : k ∈ A := ⟨by omega,newk,pr⟩
      have h : sInf A ∈ A := Nat.sInf_mem ⟨k,hA⟩
      exact h.1
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ a n
  rw [a, if_neg (by omega)]
  exact pos _

end
end OMA.R_oeis_a396066_R1_H1_R1
