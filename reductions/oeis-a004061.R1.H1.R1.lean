import OMAReductions.R_oeis_a004061_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a004061_R1_H1_R1
open Finset OMA.S_oeis_a004061
open scoped Classical
noncomputable section

/- OEIS A004061 records probable-prime testing. Separate global simultaneous
   Fermat hits on a polynomially sifted set from local coincidences with a small prime.
   Neither estimate below is established by the reduction. -/
private def R (k : ℕ) := (5^k - 1) / 4

def H1 : Prop :=
  ∀ B : ℕ, ∃ k > B, k.Prime ∧ 1 < R k ∧ k^3 < (R k).minFac ∧
    ∀ a ∈ ({2,3} : Finset ℕ), a^(R k - 1) ≡ 1 [MOD R k]

def H2 : Prop :=
  ∃ B : ℕ, ∀ k > B, k.Prime → ∀ p d : ℕ, p.Prime → k^3 < p → p ≤ d → R k = p*d →
    ∃ a ∈ ({2,3} : Finset ℕ), (a : ZMod p)^Nat.gcd (p-1) (d-1) ≠ 1

private lemma descend {a p d : ℕ} (hp : p.Prime) (hd : p ≤ d)
    (h : a^(p*d-1) ≡ 1 [MOD p*d]) :
    (a : ZMod p)^Nat.gcd (p-1) (d-1) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hh := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (h.of_dvd (dvd_mul_right p d))
  rw [Nat.cast_pow, Nat.cast_one] at hh
  have ha : (a : ZMod p) ≠ 0 := by
    intro hz
    have hpd : p*d-1 ≠ 0 := by
      have := Nat.mul_le_mul hp2 (hp2.trans hd)
      omega
    rw [hz, zero_pow hpd] at hh
    exact zero_ne_one hh
  have hp' := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
  have he : p*d-1 = (p-1)*d+(d-1) := by
    have ht : p*d = (p-1)*d+d := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d hp.pos)]
    omega
  rw [he] at hh
  have hd' := (Nat.dvd_add_right (dvd_mul_of_dvd_left hp' d)).mp
    (orderOf_dvd_of_pow_eq_one hh)
  obtain ⟨j,hj⟩ := Nat.dvd_gcd hp' hd'
  rw [hj, pow_mul, pow_orderOf_eq_one, one_pow]

theorem main : H1 → H2 → OMA.R_oeis_a004061_R1.H1 := by
  intro h1 h2
  obtain ⟨B,hB⟩ := h2
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k,hk,hkp,hr,rough,ht⟩ := h1 (max B b)
  refine ⟨k, ?_, (max_lt_iff.mp hk).2⟩
  change (R k).Prime
  by_contra hc
  let p := (R k).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d,hd⟩ : p ∣ R k := Nat.minFac_dvd _
  have hle : p ≤ d := by
    have hs : p^2 ≤ R k := Nat.minFac_sq_le_self (by omega) hc
    rw [hd, sq] at hs
    exact Nat.le_of_mul_le_mul_left hs hp.pos
  obtain ⟨a,ha,hn⟩ := hB k (max_lt_iff.mp hk).1 hkp p d hp rough hle hd
  apply hn
  apply descend hp hle
  rw [← hd]
  exact ht a ha

end
end OMA.R_oeis_a004061_R1_H1_R1

