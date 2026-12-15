import OMAReductions.R_OeisA219791_conjecture_1_R1

-- Reduction OeisA219791.conjecture_1.R1.H2.R2 of step OeisA219791.conjecture_1.R1.H2
-- Credit: @Zihanbubu

/-!
A one-base converse to Fermat for a subfamily of Sun's splits.
If M = 1 + (2*x*q)^2 and q > 2*x is prime, a jump in order from
q to q^2 (for the base 2^(4*x^2)) detects primality. Unlike a generic
Pocklington test we require only failure of the shorter congruence,
not a gcd certificate: extract one factor from the geometric sum,
then use the residue of its complementary factor.
The two open estimates count modular returns at different exponents.
-/
namespace OMA.R_OeisA219791_conjecture_1_R1_H2_R2
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 10000000 < n →
    n / (100 * (1 + Nat.log 2 n)^3) <
      ((Icc 1 (n / 2)).filter fun q =>
        let x := n - 2*q
        q.Prime ∧ 0 < x ∧ 2*x < q ∧
        (2*x*q)^2 + 1 ∣ (2^(4*x^2))^(q*q) - 1).card

def H2 : Prop :=
  ∀ n : ℕ, 10000000 < n →
    ((Icc 1 (n / 2)).filter fun q =>
      let x := n - 2*q
      q.Prime ∧ 0 < x ∧ 2*x < q ∧
      (2*x*q)^2 + 1 ∣ (2^(4*x^2))^q - 1).card ≤
        n / (100 * (1 + Nat.log 2 n)^3)

theorem certify {A q M : ℕ} (ha : 1 ≤ A) (hq : q.Prime)
    (hm : 1 < M) (hs : M ≤ (q*q)^2) (hr : M % (q*q) = 1)
    (hl : M ∣ A^(q*q) - 1) (he : ¬ M ∣ A^q - 1) : M.Prime := by
  rw [pow_mul, ← geom_sum_mul_of_one_le (one_le_pow₀ ha)] at hl
  obtain ⟨p,hp,hpm,hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp
    (show ¬ M.Coprime (∑ j ∈ range q, (A^q)^j) from fun h => he (h.dvd_of_dvd_mul_left hl))
  haveI : Fact p.Prime := ⟨hp⟩
  have hg : (∑ j ∈ range q, ((A : ZMod p)^q)^j) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hpg
  have hn : (A : ZMod p)^q ≠ 1 := by
    intro h
    have hd : p ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [h] using hg)
    have : p ∣ M % (q*q) := (Nat.dvd_mod_iff (dvd_mul_of_dvd_left hd q)).mpr hpm
    rw [hr] at this
    exact hp.not_dvd_one this
  have hf : (A : ZMod p)^(q*q) = 1 := by
    rw [pow_mul, ← sub_eq_zero, ← geom_sum_mul, hg, zero_mul]
  have ho : orderOf (A : ZMod p) = q*q := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by have := hq.pos; positivity) hf
    intro r hpr hd
    have : r = q := (Nat.prime_dvd_prime_iff_eq hpr hq).mp ((hpr.dvd_mul.mp hd).elim id id)
    simpa [this, Nat.mul_div_cancel_left _ hq.pos] using hn
  have hnz : (A : ZMod p) ≠ 0 := by
    intro h
    have : q*q ≠ 0 := by have := hq.pos; positivity
    simp [h, this] at hf
  have hdp := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hdp
  have hp1 := hp.one_lt
  have hlt := Nat.le_of_dvd (show 0 < p - 1 by omega) hdp
  have hq2 : 1 < q*q := by have := hq.two_le; nlinarith
  have hpmod : p % (q*q) = 1 := by
    calc
      _ = (1 + (p - 1)) % (q*q) := by congr 1; omega
      _ = 1 := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdp, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hq2]
  obtain ⟨c,hc⟩ := hpm
  have hsmall : c < q*q := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    have ht := Nat.mul_lt_mul_of_pos_right (show q*q < p by omega) (by omega : 0 < q*q)
    rw [pow_two] at hs
    omega
  rw [hc,Nat.mul_mod,hpmod,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt hsmall] at hr
  simpa [hc,hr] using hp

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_1_R1.H2 := by
  intro supply early n _ _ _ _ _ hn
  obtain ⟨q,h,h'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (early n hn) (supply n hn))
  obtain ⟨hq,hqp,hx,hlt,hpow⟩ := mem_filter.mp h
  let x := n - 2*q
  have hle := (mem_Icc.mp hq).2
  change 0 < x at hx
  change 2*x < q at hlt
  have hne : ¬ (2*x*q)^2 + 1 ∣ (2^(4*x^2))^q - 1 :=
    fun h0 => h' (mem_filter.mpr ⟨hq,hqp,hx,hlt,h0⟩)
  have hq2 : 1 < q*q := by nlinarith
  have hprime : ((2*x*q)^2 + 1).Prime := by
    have hq0 := hqp.pos
    change (2*x*q)^2 + 1 ∣ (2^(4*x^2))^(q*q) - 1 at hpow
    apply certify (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) hqp (by exact Nat.lt_add_of_pos_left (by positivity)) _ _ hpow hne
    · have hsq := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right hlt hqp.pos) (by decide : 2 ≠ 0)
      exact hsq
    · rw [mul_pow, pow_two q, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _), zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hq2]
  apply Finset.card_pos.mpr
  refine ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨hx,by omega⟩, ?_⟩⟩
  rw [show n - x = 2*q by dsimp [x]; omega, show x*(2*q) = 2*x*q by ring]
  exact hprime


end OMA.R_OeisA219791_conjecture_1_R1_H2_R2
