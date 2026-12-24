import OMAStatements.S_oeis_a144127
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a144127_R1
open Finset OMA.S_oeis_a144127
open scoped Classical
noncomputable section

-- The odd-argument polynomial is Greathouse's formula at OEIS A144127.

def H1 : Prop := ∀ a z : ℕ, 1 < a → a < z^3 → z ≤ a.minFac → ¬ a.Prime →
  ∃ p q : ℕ, z ≤ p ∧ z ≤ q ∧ p.Prime ∧ q.Prime ∧ a = p*q

theorem twoLarge : H1 := by
  intro a z ha hsize hmin hn
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd a
  have qq : q ≠ 1 := by
    intro e
    have he : a = a.minFac := by simpa [e] using hq
    exact hn (show a.Prime from he.symm ▸ hp : Nat.Prime a)
  refine ⟨a.minFac,q,hmin,?_,hp,?_,hq⟩
  · have dvd : q ∣ a := ⟨a.minFac,by rw [mul_comm q]; exact hq⟩
    have n : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hq; omega)
    exact hmin.trans ((Nat.minFac_le_of_dvd (Nat.minFac_prime qq).two_le
      ((Nat.minFac_dvd q).trans dvd)).trans (Nat.minFac_le n))
  by_contra h
  have hpos : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hq; omega)
  have dvd : q ∣ a := ⟨a.minFac,by rw [mul_comm q]; exact hq⟩
  have low : z ≤ q.minFac :=
    hmin.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime qq).two_le
      ((Nat.minFac_dvd q).trans dvd))
  have t := (Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self hpos h)
  exact hsize.not_ge (calc
    z^3 = z * z^2 := by ring
    _ ≤ a.minFac*q := Nat.mul_le_mul hmin t
    _ = a := hq.symm)

def H2 : Prop := ∀ K : ℕ, ∃ k > K, let X := 2^k
  X < k * ((Ico X (2*X)).filter fun m => 100*X^2 ≤ ((924*m^6+2772*m^5+3150*m^4+1680*m^3+420*m^2+42*m+1)).minFac).card

def H3 : Prop := ∃ K : ℕ, ∀ k > K, let X := 2^k
  k * ((Ico X (2*X)).filter fun m =>
    ∃ p q : ℕ, 100*X^2 ≤ p ∧ 100*X^2 ≤ q ∧ p.Prime ∧ q.Prime ∧ (924*m^6+2772*m^5+3150*m^4+1680*m^3+420*m^2+42*m+1) = p*q).card ≤ X

theorem bound {X m : ℕ} (hx : 1 ≤ X) (hm : m < 2*X) :
    (924*m^6+2772*m^5+3150*m^4+1680*m^3+420*m^2+42*m+1) < (100*X^2)^3 := by
  have aux (d : ℕ) (hd : d ≤ 6) : m^d ≤ 2^d*X^6 := by
    have h := Nat.pow_le_pow_left hm.le d
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx hd))
  have hh := Nat.pow_le_pow_right hx (show 0 ≤ 6 by decide)
  norm_num at hh
  have h1 := aux 1 (by decide)
  norm_num at h1
  linarith only [hh,h1,aux 2 (by decide),aux 3 (by decide),aux 4 (by decide),
    aux 5 (by decide),aux 6 le_rfl]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a144127.main := by
  intro splitCase lower upper
  obtain ⟨K,hK⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,hs⟩ := lower (K+N)
  have hu := hK k (by omega)
  dsimp only at hs hu
  by_contra! no
  refine hs.not_ge ((Nat.mul_le_mul_left k (card_le_card ?_)).trans hu)
  intro m hm
  obtain ⟨hm,hr⟩ := mem_filter.mp hm
  obtain ⟨hl,hh⟩ := mem_Ico.mp hm
  have big : N < m := by have := Nat.lt_two_pow_self (n:=k); omega
  have gt : m < (924*m^6+2772*m^5+3150*m^4+1680*m^3+420*m^2+42*m+1) := by omega
  refine mem_filter.mpr ⟨hm,splitCase _ _ (by omega) (bound (show 1 ≤ 2^k by have := Nat.lt_two_pow_self (n:=k); omega) hh) hr ?_⟩
  intro pr
  have eq : 16 * ((924*m^6+2772*m^5+3150*m^4+1680*m^3+420*m^2+42*m+1 : ℕ) : ℤ) = 231 * ((↑(2*m+1 : ℕ) : ℤ))^6 - 315 * ((↑(2*m+1 : ℕ) : ℤ))^4 +
      105 * ((↑(2*m+1 : ℕ) : ℤ))^2 - 5 := by
    push_cast
    ring
  exact (big.trans gt).not_ge (no ((924*m^6+2772*m^5+3150*m^4+1680*m^3+420*m^2+42*m+1)) ⟨pr,2*m+1,eq⟩)

end
end OMA.R_oeis_a144127_R1
