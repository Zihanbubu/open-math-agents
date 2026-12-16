import OMAReductions.R_OeisA218656_conjecture_1_R1_H2_R1
import Mathlib

/-! Primitive partitions and the order-eight sieve. Only one residue
class of primes is tested, with a moving cube-root cutoff. The second
estimate is about two prime factors in a specified product region.
The target and the interval convention are from @Alewawa's parent step. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA218656_conjecture_1_R1_H2_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

private def value (n x : ℕ) := x^4+(2*n+1-x)^4

private def shortList (n : ℕ) :=
  (Icc 1 n).filter fun x => x.Coprime (2*n+1-x) ∧
    ∀ p : ℕ, p.Prime → p%8 = 1 → p^3 ≤ value n x → ¬ p ∣ value n x

private def products (n : ℕ) :=
  (Icc 1 n).filter fun x => ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ p%8 = 1 ∧ q%8 = 1 ∧ p ≤ 2*n^2 ∧ p ≤ q ∧ q < p^2 ∧
    p*q = value n x

private theorem class_eight {x y p : ℕ} (hp : p.Prime) (co : x.Coprime y)
    (odd : (x+y)%2 = 1) (hd : p ∣ x^4+y^4) : p%8 = 1 := by
  have big : 2 < p := by
    by_contra! h
    have e : p = 2 := le_antisymm h hp.two_le
    subst p
    have f := Nat.mod_eq_zero_of_dvd hd
    have parity (z : ℕ) : z^4%2 = z%2 := by
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one z with u|u <;> rw [u]
    rw [Nat.add_mod,parity,parity,← Nat.add_mod,odd] at f
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have h : (x : ZMod p)^4+(y : ZMod p)^4 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have yn : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx : (x : ZMod p) = 0 := by
      simpa [hy] using h
    have e := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx)
      ((ZMod.natCast_eq_zero_iff _ _).mp hy)
    rw [co.gcd_eq_one] at e
    exact hp.not_dvd_one e
  let r := (x : ZMod p) / y
  have four : r^4 = -1 := by
    unfold r
    rw [div_pow,div_eq_iff (pow_ne_zero 4 yn)]
    simpa using eq_neg_of_add_eq_zero_left h
  have nz : r ≠ 0 := by
    intro e
    simp [e] at four
  have ne : r^4 ≠ 1 := by
    rw [four]
    intro e
    have two : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      calc
        (2 : ZMod p) = 1+1 := by norm_num
        _ = -1+1 := by rw [e]
        _ = 0 := neg_add_cancel _
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp two)
    omega
  have eight : r^8 = 1 := by
    rw [show 8 = 4*2 by decide,pow_mul,four]
    norm_num
  have ord : orderOf r = 8 :=
    orderOf_eq_prime_pow (p:=2) (n:=2) (x:=r) ne eight
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dv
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

private theorem cover {n x : ℕ} (hn : 60 < n) (hx : x ∈ shortList n)
    (lo : (value n x).minFac ≤ 2*n^2) : x ∈ products n := by
  obtain ⟨hr,co,sieve⟩ := mem_filter.mp hx
  obtain ⟨xl,xu⟩ := mem_Icc.mp hr
  have lower : 2*n^2 < value n x := by
    calc
      2*n^2 < n^4 := by
        have h : 2 < n^2 := by nlinarith
        nlinarith [Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < n^2)]
      _ ≤ (2*n+1-x)^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.le_add_left _ _
  have gt : 2 < 2*n^2 := by nlinarith
  have odd : (x+(2*n+1-x))%2 = 1 := by omega
  have hp := Nat.minFac_prime (show value n x ≠ 1 by omega)
  have hd := Nat.minFac_dvd (value n x)
  have ep := class_eight hp co odd hd
  have hc : value n x < (value n x).minFac^3 :=
    lt_of_not_ge fun h => sieve _ hp ep h hd
  obtain ⟨q,qp,l,r,e⟩ := splitFactors (by omega : 2 ≤ value n x) hc (by omega)
  have eq := class_eight qp co odd (show q ∣ value n x from ⟨(value n x).minFac,e.symm.trans (mul_comm _ _)⟩)
  exact mem_filter.mpr ⟨hr,_,q,hp,qp,ep,eq,lo,l,r,e⟩

/-- Nonvanishing after sieving the primitive partitions at primes 1 mod 8. -/
def H1 : Prop := ∀ n : ℕ, 60 < n → 0 < (shortList n).card

/-- Upper bound for products in the intermediate window. -/
def H2 : Prop := ∀ n : ℕ, 60 < n →
    4 * (products n).card ≤ 3 * (shortList n).card

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  have hs := h1 n hn
  have he := h2 n hn
  obtain ⟨x,hx,he'⟩ := exists_mem_notMem_of_card_lt_card
    (show (products n).card < (shortList n).card by omega)
  change 0 < ((Icc 1 n).filter fun z => 2*n^2 < (value n z).minFac).card
  exact card_pos.mpr ⟨x,mem_filter.mpr
    ⟨(mem_filter.mp hx).1,lt_of_not_ge fun h => he' (cover hn hx h)⟩⟩

end
end OMA.R_OeisA218656_conjecture_1_R1_H2_R1_H1_R1

