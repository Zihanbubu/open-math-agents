import OMAStatements.S_oeis_a169586
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a169586_R1
open Finset OMA.S_oeis_a169586
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n r : ℕ, r.Prime → 3 < r → r ∣ 100*n^3+27 →
  ∃ y : ZMod r, y^3 = 10

def H2 : Prop := ∀ K : ℕ, ∃ k > K, let X := 2^k
  4*X < k^2 * ((Ico X (2*X)).filter fun n =>
    n.Prime ∧ 10*X ≤ (100*n^3+27).minFac).card

def H3 : Prop := ∃ K : ℕ, ∀ k > K, let X := 2^k
  let D := (Ico (10*X) (100*X^2)).filter fun r =>
    r.Prime ∧ r%4 = 1 ∧ ∃ y : ZMod r, y^3=10
  k^2 * (∑ r ∈ D, ((Ico X (2*X)).filter fun n =>
    n.Prime ∧ ∃ q : ℕ, 10*X ≤ q ∧ q.Prime ∧ 100*n^3+27=r*q).card) ≤ 4*X

theorem support : H1 := by
  intro n r hr h3 hd
  letI : Fact r.Prime := ⟨hr⟩
  have a : (3 : ZMod r) ≠ 0 := by
    have e := (ZMod.natCast_eq_zero_iff 3 r).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) h3)
    simpa using e
  have e := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at e
  refine ⟨-10*(n : ZMod r)/3,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 3 a)]
  linear_combination -10 * e

theorem twoLarge : ∀ a z : ℕ, 1 < a → a < z^3 → z ≤ a.minFac → ¬ a.Prime →
  ∃ p q : ℕ, z ≤ p ∧ z ≤ q ∧ p.Prime ∧ q.Prime ∧ a = p*q := by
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

theorem oriented {m X : ℕ} (hx : 1 ≤ X) (cong : m%4=3)
    (hm : 1 < m) (size : m < (10*X)^3) (rough : 10*X ≤ m.minFac) (np : ¬ m.Prime) :
    ∃ r q : ℕ, 10*X ≤ r ∧ r < 100*X^2 ∧ r.Prime ∧ r%4=1 ∧
      10*X ≤ q ∧ q.Prime ∧ m=r*q := by
  obtain ⟨r,q,lr,lq,pr,pq,eq⟩ := twoLarge m (10*X) hm size rough np
  have up {v u : ℕ} (h : 10*X ≤ u) (e : m=v*u) : v < 100*X^2 := by
    by_contra! big
    have := Nat.mul_le_mul big h
    rw [e] at size
    linarith
  rw [eq,Nat.mul_mod] at cong
  have a := Nat.mod_lt r (by decide : 0 < 4)
  have b := Nat.mod_lt q (by decide : 0 < 4)
  have key : r%4=1 ∨ q%4=1 := by
    interval_cases r%4 <;> interval_cases q%4 <;> norm_num at cong <;> omega
  rcases key with h|h
  · exact ⟨r,q,lr,up lq eq,pr,h,lq,pq,eq⟩
  · have e := eq.trans (mul_comm _ _)
    exact ⟨q,r,lq,up lr e,pq,h,lr,pr,e⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a169586.main := by
  intro roots lower upper
  obtain ⟨K,hK⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := lower (K+N)
  let X := 2^k
  let D := (Ico (10*X) (100*X^2)).filter fun r =>
    r.Prime ∧ r%4 = 1 ∧ ∃ y : ZMod r, y^3=10
  let B (r : ℕ) := (Ico X (2*X)).filter fun n =>
    n.Prime ∧ ∃ q : ℕ, 10*X ≤ q ∧ q.Prime ∧ 100*n^3+27=r*q
  have hx : k < X := Nat.lt_two_pow_self
  by_contra! none
  apply count.not_ge
  refine le_trans (Nat.mul_le_mul_left (k^2) (le_trans (card_le_card ?_) (card_biUnion_le (s:=D) (t:=B)))) (hK k (by omega))
  intro n hn
  obtain ⟨hw,hp,hr⟩ := mem_filter.mp hn
  obtain ⟨lo,hi⟩ := mem_Ico.mp hw
  change X ≤ n at lo
  change n < 2*X at hi
  have np : ¬ Nat.Prime (100*n^3+27) := fun h => (show N < n by omega).not_ge (none n ⟨hp,h⟩)
  have size : 100*n^3+27 < (10*X)^3 := by
    have u := Nat.pow_le_pow_left hi.le 3
    have h : 0 < X^3 := pow_pos (by omega) _
    linarith
  obtain ⟨r,q,lr,ur,pr,cong,lq,pq,eq⟩ := oriented (by omega : 1 ≤ X)
    (by omega) (by omega) size hr np
  exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_Ico.mpr ⟨lr,ur⟩,pr,cong,
    roots n r pr (by omega) ⟨q,eq⟩⟩,mem_filter.mpr ⟨hw,hp,q,lq,pq,eq⟩⟩

end
end OMA.R_oeis_a169586_R1
