import OMAStatements.S_oeis_a179076
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a179076_R1
open Finset OMA.S_oeis_a179076
open scoped Classical
noncomputable section

open Filter Topology

private theorem balanced {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q) :
    (p*q).minFac = p := by
  have hn := Nat.mul_le_mul hp.two_le hq.two_le
  have hr := Nat.minFac_prime (by omega : p*q ≠ 1)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd _) with a|a
  · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp a
  · have e := (Nat.prime_dvd_prime_iff_eq hr hq).mp a
    have := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
    omega

private theorem window (m : ℕ) (hm : 1 < m) (cut : m < m.minFac^3)
    (com : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ m = p*q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,eq⟩ : p ∣ m := Nat.minFac_dvd m
  have pq : p ≤ q := by
    have h : p*p ≤ m := by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < m) com
    exact Nat.le_of_mul_le_mul_left (h.trans_eq eq) hp.pos
  have qq : q < p^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    calc
      p*q = m := eq.symm
      _ < p^3 := cut
      _ = p*p^2 := by ring
  refine ⟨p,q,hp,?_,pq,qq,eq⟩
  have two := hp.two_le
  by_contra no
  have hq := Nat.minFac_prime (by omega : q ≠ 1)
  have le : p ≤ q.minFac := Nat.minFac_le_of_dvd hq.two_le
    (dvd_trans (Nat.minFac_dvd q) (by rw [eq]; exact dvd_mul_left q p))
  exact qq.not_ge ((Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) no))

def H1 : Prop := Tendsto (fun n : ℕ =>
  (((range n).filter fun m => 1 < m ∧ m < m.minFac^3 ∧
    ∃ k ∈ range m, m = k^2+1).card : ℝ) / (Real.sqrt n / Real.log n)) atTop
    (𝓝 ((1 + Real.log 2) * hardyLittlewoodConst))

def H2 : Prop := Tendsto (fun n : ℕ =>
  (((range n).filter fun m => (∃ k ∈ range m, m = k^2+1) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ m = p*q).card : ℝ) /
      (Real.sqrt n / Real.log n)) atTop (𝓝 (Real.log 2 * hardyLittlewoodConst))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179076.main := by
  intro sift pairs
  have conv := sift.sub pairs
  rw [show (1 + Real.log 2) * hardyLittlewoodConst - Real.log 2 * hardyLittlewoodConst =
    hardyLittlewoodConst by ring] at conv
  refine conv.congr' (Eventually.of_forall fun n => ?_)
  let S := (range n).filter fun m => 1 < m ∧ m < m.minFac^3 ∧ ∃ k ∈ range m, m = k^2+1
  have prime : S.filter Nat.Prime = (range n).filter IsLandauPrime := by
    ext m
    simp only [S,mem_filter,IsLandauPrime]
    constructor
    · exact fun ⟨⟨r,_,_,k⟩,p⟩ => ⟨r,p,k⟩
    · rintro ⟨r,p,k⟩
      have c : m < m.minFac^3 := by
        rw [p.minFac_eq]
        exact lt_self_pow₀ p.one_lt (by decide)
      exact ⟨⟨r,p.one_lt,c,k⟩,p⟩
  have other : (S.filter fun m => ¬ m.Prime) = (range n).filter fun m =>
      (∃ k ∈ range m, m = k^2+1) ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ m = p*q := by
    ext m
    simp only [S,mem_filter]
    constructor
    · exact fun ⟨⟨r,h,c,k⟩,d⟩ => ⟨r,k,window m h c d⟩
    · rintro ⟨r,k,p,q,hp,hq,l,u,rfl⟩
      have hn := Nat.mul_le_mul hp.two_le hq.two_le
      have lt := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
      have cut := Nat.mul_lt_mul_of_pos_left u hp.pos
      rw [balanced hp hq l]
      exact ⟨⟨r,by omega,by nlinarith,k⟩,
        Nat.not_prime_of_dvd_of_ne (dvd_mul_right p q) hp.ne_one (by simpa using lt.ne)⟩
  have eq := card_filter_add_card_filter_not (s := S) Nat.Prime
  rw [prime,other] at eq
  dsimp only [a]
  rw [← sub_div]
  change ((S.card : ℝ) - _) / _ = _
  rw [← eq, Nat.cast_add, add_sub_cancel_right]

end
end OMA.R_oeis_a179076_R1
