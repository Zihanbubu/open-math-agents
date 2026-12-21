import OMAReductions.R_oeis_a276034_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a276034_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a276034
open scoped Classical
noncomputable section

/-- Lower bound after sieving the reflected summand only to the cube root. -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k →
    let X := 3^k
    X < k^2 * ((Icc ((X+1)/2) X).filter fun p : ℕ =>
      p.Prime ∧ ∀ r : ℕ, r.Prime → r^3 ≤ 2*X → ¬ r ∣ 2*X-p).card

/-- An upper bound for the bilinear term, using only prime variables. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k →
    let X := 3^k
    k^2 * (((range (2*X+1)) ×ˢ (range (2*X+1))).filter fun t : ℕ × ℕ =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ 2*X < t.1^3 ∧
      X ≤ t.1*t.2 ∧ 2*(t.1*t.2) < 3*X ∧ (2*X-t.1*t.2).Prime).card ≤ X

lemma two_primes {n B : ℕ} (hn : 1 < n) (hb : n ≤ B) (hc : ¬ n.Prime)
    (rough : ∀ r : ℕ, r.Prime → r^3 ≤ B → ¬ r ∣ n) :
    ∃ d e : ℕ, d.Prime ∧ e.Prime ∧ d ≤ e ∧ B < d^3 ∧ d*e = n := by
  let d := n.minFac
  have dp : d.Prime := Nat.minFac_prime (by omega)
  have db : B < d^3 :=
    lt_of_not_ge fun le => rough d dp le (Nat.minFac_dvd n)
  obtain ⟨e,he⟩ := (show d ∣ n from Nat.minFac_dvd n)
  have de : d ≤ e := by
    have ds : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
    rw [he,pow_two] at ds
    exact le_of_mul_le_mul_left ds dp.pos
  refine ⟨d,e,dp,?_,de,db,he.symm⟩
  by_contra c
  have ee := dp.two_le.trans de
  have em := Nat.minFac_sq_le_self (by omega : 0 < e) c
  have pp := Nat.minFac_prime (show e ≠ 1 by omega)
  have le : d ≤ e.minFac := Nat.minFac_le_of_dvd pp.two_le
    (dvd_trans (Nat.minFac_dvd e) (by rw [he]; exact dvd_mul_left _ _))
  have small : d^2 ≤ e := le_trans (Nat.pow_le_pow_left le 2) em
  have : d^3 ≤ n := by
    rw [he,show d^3 = d*d^2 by ring]
    exact Nat.mul_le_mul_left _ small
  omega

theorem main : H1 → H2 → OMA.R_oeis_a276034_R1_H2_R1.H2 := by
  intro lower upper k hk
  let X := 3^k
  have xp : 1 < X := one_lt_pow₀ (by decide : 1 < (3:ℕ)) (by omega : k ≠ 0)
  obtain ⟨w,hw⟩ := (show Odd X from (by decide : Odd (3:ℕ)).pow)
  let A := (Icc ((X+1)/2) X).filter fun p : ℕ =>
    p.Prime ∧ ∀ r : ℕ, r.Prime → r^3 ≤ 2*X → ¬ r ∣ 2*X-p
  let T := ((range (2*X+1)) ×ˢ (range (2*X+1))).filter fun t : ℕ × ℕ =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ 2*X < t.1^3 ∧
    X ≤ t.1*t.2 ∧ 2*(t.1*t.2) < 3*X ∧ (2*X-t.1*t.2).Prime
  have lo : X < k^2 * A.card := lower k hk
  have hi : k^2 * T.card ≤ X := upper k hk
  by_contra miss
  have sub : A ⊆ T.image (fun t => 2*X-t.1*t.2) := by
    intro p hp
    obtain ⟨ip,pp,rough⟩ := mem_filter.mp hp
    obtain ⟨le,ge⟩ := mem_Icc.mp ip
    have comp : ¬ (2*X-p).Prime := fun h => miss ⟨p,le,ge,pp,h⟩
    obtain ⟨d,e,dp,ep,de,db,he⟩ :=
      two_primes (by omega) (by omega) comp rough
    have ebb : e ≤ d*e := Nat.le_mul_of_pos_left _ dp.pos
    have eq : 2*X-d*e = p := by omega
    refine mem_image.mpr ⟨(d,e),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (show d < 2*X+1 by omega),mem_range.mpr (show e < 2*X+1 by omega)⟩,
      dp,ep,de,db,?_,?_,?_⟩,eq⟩
    · change X ≤ d*e
      omega
    · change 2*(d*e) < 3*X
      omega
    · change (2*X-d*e).Prime
      rwa [eq]
  exact lo.not_ge ((Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)).trans hi)

end
end OMA.R_oeis_a276034_R1_H2_R1_H2_R1
