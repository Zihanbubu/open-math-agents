import OMAReductions.R_oeis_a198472_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a198472_R2_H1_R1
open Finset OMA.S_oeis_a198472
open scoped Classical
noncomputable section

-- Uses @jmillertasirio's digit_mul from R2.
open OMA.R_oeis_a198472_R2 (digit_mul ready_one)

private theorem last_factor {n : ℕ} (hn : 0 < n)
    (hs : ∀ a b : ℕ, n = a*b → 1 < b → 3*a*a ≤ n → b.minFac ≤ 2*a)
    (bad : ¬ IsPractical n) :
    ∃ a p : ℕ, n = a*p ∧ p.Prime ∧ 2*a < p ∧ n < 3*a*a := by
  suffices ∀ b a : ℕ, n = a*b → IsPractical a →
      ∃ m p : ℕ, n = m*p ∧ p.Prime ∧ 2*m < p ∧ n < 3*m*m from
    this n 1 (one_mul n).symm ready_one
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a eq ha
    have hb : 1 < b := by
      by_contra! he
      interval_cases b
      · simp at eq
        omega
      · rw [mul_one] at eq
        exact bad (eq.symm ▸ ha)
    have hp := Nat.minFac_prime (show b ≠ 1 by omega)
    by_cases small : b.minFac ≤ 2*a
    · obtain ⟨q, hq⟩ := Nat.minFac_dvd b
      have lt : q < b := by
        have := Nat.mul_le_mul_right q hp.two_le
        omega
      exact ih q lt (a*b.minFac) (by rw [mul_assoc, ← hq, eq])
        (digit_mul ha hp.pos small)
    have cut : n < 3*a*a := lt_of_not_ge fun ge => small (hs a b eq hb ge)
    have le : b.minFac ≤ b := Nat.minFac_le (by omega)
    refine ⟨a,b,eq,?_,by omega,cut⟩
    by_contra composite
    have sq := Nat.minFac_sq_le_self (by omega : 0 < b) composite
    have bl : b < 3*a := Nat.lt_of_mul_lt_mul_left
      (show a*b < a*(3*a) by rw [← eq, mul_comm a]; exact cut)
    have ap := ha.1
    nlinarith [Nat.pow_le_pow_left (show 2*a ≤ b.minFac by omega) 2]

/-- A lower bound for offsets passing the small-divisor test at both ends. -/
def H1 : Prop :=
  ∀ x : ℕ, 633 ≤ x → IsPractical x → x % 12 = 6 →
    let smooth := fun n : ℕ => ∀ a b : ℕ, n = a*b → 1 < b → 3*a*a ≤ n → b.minFac ≤ 2*a
    let S := (Ico 1 (4*x.sqrt)).filter fun d =>
      Odd d ∧ smooth (x+1-d) ∧ smooth (x+1+d)
    x.sqrt ≤ (Nat.log 2 x)^2 * S.card

/-- Upper bound for prime cofactors in the remaining narrow band.
An offset with two such cofactors is charged twice. -/
def H2 : Prop :=
  ∀ x : ℕ, 633 ≤ x → IsPractical x → x % 12 = 6 →
    let smooth := fun n : ℕ => ∀ a b : ℕ, n = a*b → 1 < b → 3*a*a ≤ n → b.minFac ≤ 2*a
    let S := (Ico 1 (4*x.sqrt)).filter fun d =>
      Odd d ∧ smooth (x+1-d) ∧ smooth (x+1+d)
    let terminal := fun n : ℕ => ∃ a p : ℕ, n = a*p ∧ p.Prime ∧ 2*a < p ∧ n < 3*a*a
    5 * ((S.filter fun d => terminal (x+1-d)).card +
      (S.filter fun d => terminal (x+1+d)).card) ≤ 4 * S.card

theorem main : H1 → H2 → OMA.R_oeis_a198472_R2.H1 := by
  intro h1 h2 x hx hp hr
  let smooth := fun n : ℕ => ∀ a b : ℕ, n = a*b → 1 < b → 3*a*a ≤ n → b.minFac ≤ 2*a
  let S := (Ico 1 (4*x.sqrt)).filter fun d =>
    Odd d ∧ smooth (x+1-d) ∧ smooth (x+1+d)
  let terminal := fun n : ℕ => ∃ a p : ℕ, n = a*p ∧ p.Prime ∧ 2*a < p ∧ n < 3*a*a
  let E := S.filter fun d => terminal (x+1-d)
  let F := S.filter fun d => terminal (x+1+d)
  have lo : x.sqrt ≤ (Nat.log 2 x)^2 * S.card := h1 x hx hp hr
  have hi : 5 * (E.card + F.card) ≤ 4 * S.card := h2 x hx hp hr
  have root : 25 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
  have width : 4*x.sqrt ≤ x := by nlinarith [Nat.le_sqrt.mp (le_refl x.sqrt)]
  have pos : S.card ≠ 0 := by intro z; rw [z,mul_zero] at lo; omega
  by_contra noSplit
  have sub : S ⊆ E ∪ F := by
    intro d hd
    obtain ⟨h, _, hl, hu⟩ := mem_filter.mp hd
    obtain ⟨_,lt⟩ := mem_Ico.mp h
    by_cases pl : IsPractical (x+1-d)
    · by_cases pu : IsPractical (x+1+d)
      · exact False.elim (noSplit ⟨_,_,pl,pu,by omega,by omega,by omega⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,last_factor (by omega) hu pu⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,last_factor (by omega) hl pl⟩)
  have := (card_le_card sub).trans (card_union_le E F)
  omega

end
end OMA.R_oeis_a198472_R2_H1_R1
