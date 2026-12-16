import OMAReductions.R_oeis_a158979_R1
import Mathlib

/-! A split-prime sieve for the first tail in @hafidh561's R1.
Restrict to n < m ≤ n², with coprime inputs and odd value.
Every prime divisor then splits (the ratio has order eight). Sieve
only these primes through the cube root. The remaining composites
inject into strict prime pairs p < q < p², with equality of the
factors excluded by Fermat descent. Compare both counts against
a local product, using four forbidden roots at split primes away
from n and one at odd primes dividing n. The product is a benchmark,
not a claimed asymptotic. The factorization argument adapts my
cube-root sieve for oeis-a190273.R1.H2. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a158979_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

private def Q (n m : ℕ) := n^4 + m^4
private def top (n : ℕ) := Q n (n^2)

private def survivors (n : ℕ) :=
  (Ioc n (n^2)).filter fun m => n.Coprime m ∧ ¬ 2 ∣ Q n m ∧
    ∀ p ∈ (Q n m).primeFactors, p%8 = 1 → Q n m < p^3

private def base (n : ℕ) (t : ℕ × ℕ) :=
  Nat.sqrt (Nat.sqrt (t.1*t.2-n^4))

private def pairs (n : ℕ) :=
  ((Icc 2 (top n)) ×ˢ (Icc 2 (top n))).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1%8 = 1 ∧ t.2%8 = 1 ∧
    t.1 < t.2 ∧ t.2 < t.1^2 ∧ n < base n t ∧ base n t ≤ n^2 ∧
    t.1*t.2 = Q n (base n t)

private def model (n : ℕ) : ℝ :=
  ((n^2-n : ℕ) : ℝ) / 2 *
    ∏ p ∈ (Icc 3 (top n)).filter (fun p => p.Prime ∧ p^3 ≤ top n),
      if p ∣ n then 1 - 1/(p : ℝ) else if p%8=1 then 1 - 4/(p : ℝ) else 1

private theorem residue {n m p : ℕ} (co : n.Coprime m) (odd : ¬ 2 ∣ Q n m)
    (hp : p.Prime) (dv : p ∣ Q n m) : p%8 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have pt : 2 < p := lt_of_le_of_ne hp.two_le (fun e => odd (e.symm ▸ dv))
  have hm : (m : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have h4 : p ∣ m^4 := dvd_pow h (by decide)
    have hn : p ∣ n^4 := (Nat.dvd_add_iff_left h4).mpr dv
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hp.dvd_of_dvd_pow hn,h⟩ co
  have z : (n : ZMod p)^4 + m^4 = 0 := by
    have v := (ZMod.natCast_eq_zero_iff (Q n m) p).mpr dv
    simpa [Q] using v
  let a : ZMod p := (n : ZMod p) / m
  have h4 : a^4 = -1 := by
    rw [show a = (n : ZMod p)/m from rfl,div_pow,div_eq_iff (pow_ne_zero _ hm)]
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_left z
  have h8 : a^8 = 1 := by rw [show 8 = 4*2 from rfl,pow_mul,h4];norm_num
  have ha : a ≠ 0 := by intro h; simp [h] at h8
  have no : ¬ orderOf a ∣ 4 := by
    intro e
    have eq : (-1 : ZMod p) = 1 := h4.symm.trans (orderOf_dvd_iff_pow_eq_one.mp e)
    have two : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -eq
    exact (not_le_of_gt pt) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp two))
  have full : orderOf a = 8 := by
    have h : orderOf a ∣ 8 := orderOf_dvd_of_pow_eq_one h8
    have l := Nat.le_of_dvd (by decide : 0 < 8) h
    generalize orderOf a = d at h no l ⊢
    revert h no
    interval_cases d <;> decide
  have d := ZMod.orderOf_dvd_card_sub_one ha
  rw [full] at d
  omega

private theorem splitFactors {m : ℕ} (hm : 2 ≤ m) (hc : m < m.minFac^3)
    (small : m.minFac < m) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ q < m.minFac^2 ∧ m.minFac*q = m := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q,e⟩ := Nat.minFac_dvd m
  have q2 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp at e <;> omega
  have lower : m.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
      ((Nat.minFac_dvd q).trans (show q ∣ m from ⟨m.minFac,e.trans (mul_comm _ _)⟩))
  have upper : q < m.minFac^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m.minFac)
    rw [← e,← pow_succ']
    exact hc
  refine ⟨q,?_,lower.trans (Nat.minFac_le (by omega)),upper,e.symm⟩
  by_contra np
  exact (not_le.mpr upper) ((Nat.pow_le_pow_left lower 2).trans
    (Nat.minFac_sq_le_self (by omega) np))

private theorem cover (n : ℕ) (hn : 40 < n)
    (bad : ∀ m ∈ survivors n, ¬ (Q n m).Prime) :
    (survivors n).card ≤ (pairs n).card := by
  suffices survivors n ⊆ (pairs n).image (base n) from
    (card_le_card this).trans card_image_le
  intro m hm
  obtain ⟨b,co,odd,sieve⟩ := mem_filter.mp hm
  obtain ⟨lo,hi⟩ := mem_Ioc.mp b
  let v := Q n m
  have two : 2 ≤ v := by
    have := Nat.pow_le_pow_left (show 2 ≤ n by omega) 4
    unfold v Q
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have dv := Nat.minFac_dvd v
  have rp := residue co odd hp dv
  have hc : v < v.minFac^3 := sieve _ (Nat.mem_primeFactors.mpr ⟨hp,dv,by omega⟩) rp
  have small : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (fun e => bad m hm (show v.Prime from e ▸ hp))
  obtain ⟨q,hq,bound,upper,e⟩ := splitFactors two hc small
  have strict : v.minFac < q := by
    apply lt_of_le_of_ne bound
    intro eq
    have sq : n^4+m^4=q^2 := by rw [← show v = n^4+m^4 from rfl,← e,eq,pow_two]
    apply not_fermat_42 (a := n) (b := m) (c := q) (by omega) (by omega)
    exact_mod_cast sq
  have dq : q ∣ v := ⟨v.minFac,e.symm.trans (mul_comm _ _)⟩
  have rq := residue co odd hq dq
  have maxv : v ≤ top n := Nat.add_le_add_left (Nat.pow_le_pow_left hi 4) _
  have qv := Nat.le_of_dvd (by omega : 0 < v) dq
  have inv : base n (v.minFac,q) = m := by
    change Nat.sqrt (Nat.sqrt (v.minFac*q-n^4)) = m
    have root (k : ℕ) : Nat.sqrt (k^2) = k :=
      (Nat.eq_sqrt.mpr ⟨by nlinarith,by nlinarith⟩).symm
    rw [e,show v = n^4+m^4 from rfl,Nat.add_sub_cancel_left,
      show m^4 = (m^2)^2 by ring,root,root]
  refine mem_image.mpr ⟨(v.minFac,q),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le,small.le.trans maxv⟩,
    mem_Icc.mpr ⟨hq.two_le,qv.trans maxv⟩⟩,hp,hq,rp,rq,strict,upper,?_⟩,inv⟩
  rw [inv]
  exact ⟨lo,hi,e⟩

/-- Lower sieve estimate on primitive arguments. -/
def H1 : Prop := ∀ n : ℕ, 40 < n →
  2 * model n < 3 * ((survivors n).card : ℝ)

/-- Upper bound for shifted fourth powers in products of split primes. -/
def H2 : Prop := ∀ n : ℕ, 40 < n →
  3 * ((pairs n).card : ℝ) ≤ 2 * model n

theorem main : H1 → H2 → OMA.R_oeis_a158979_R1.H1 := by
  intro a b n hn
  by_contra! h
  have bad (m : ℕ) (hm : m ∈ survivors n) : ¬ (Q n m).Prime :=
    h m (mem_Ioc.mp (mem_filter.mp hm).1).1
  have le : ((survivors n).card : ℝ) ≤ (pairs n).card := by exact_mod_cast cover n hn bad
  linarith [a n hn,b n hn]

end
end OMA.R_oeis_a158979_R1_H1_R1

