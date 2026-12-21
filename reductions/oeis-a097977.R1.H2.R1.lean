import OMAReductions.R_oeis_a097977_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a097977_R1_H2_R1
open Finset OMA.S_oeis_a097977
open scoped Classical
noncomputable section

-- Charles R. Greathouse IV, comment on OEIS A097977 (2012-01-16):
-- Dickson's conjecture suffices. We isolate the two-form instance.

/-- Elementary coefficient selection, independent of prime pairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ A : ℕ, 0 < A ∧ Squarefree A ∧
    A.primeFactors.card + 1 = n ∧ A.Coprime n ∧ A % 2 ≠ n % 2

/-- Dickson for X and A X - n with the explicit no-local-obstruction
condition. The equation with p avoids truncated subtraction. -/
def H2 : Prop :=
  ∀ A n : ℕ, 0 < A → 0 < n →
    (∀ r : ℕ, r.Prime → ∃ z : ℕ, ¬ r ∣ z ∧ ¬ (A * z ≡ n [MOD r])) →
    ∀ B : ℕ, ∃ q p : ℕ, B < q ∧ q.Prime ∧ p.Prime ∧ p + n = q * A

lemma residues {A n : ℕ} (hc : A.Coprime n) (ht : A % 2 ≠ n % 2)
    (r : ℕ) (hr : r.Prime) : ∃ z : ℕ, ¬ r ∣ z ∧ ¬ (A * z ≡ n [MOD r]) := by
  by_cases he : A ≡ n [MOD r]
  · have hne : r ≠ 2 := by
      intro e
      subst r
      exact ht he
    have hgt : 2 < r := lt_of_le_of_ne hr.two_le hne.symm
    refine ⟨2, fun h => hgt.not_ge (Nat.le_of_dvd (by decide) h), ?_⟩
    intro h
    rw [mul_two] at h
    have ha : A ≡ 0 [MOD r] := Nat.ModEq.add_left_cancel he (by simpa using h)
    have hn : n ≡ 0 [MOD r] := he.symm.trans ha
    have hd := Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp ha) (Nat.modEq_zero_iff_dvd.mp hn)
    rw [hc.gcd_eq_one] at hd
    exact hr.not_dvd_one hd
  · exact ⟨1, hr.not_dvd_one, by simpa using he⟩

lemma extend {q A : ℕ} (hq : q.Prime) (ha : 0 < A) (hs : Squarefree A) (lt : A < q) :
    Squarefree (q * A) ∧ (q * A).primeFactors.card = A.primeFactors.card + 1 := by
  have hd : ¬ q ∣ A := fun h => lt.not_ge (Nat.le_of_dvd ha h)
  have hc := hq.coprime_iff_not_dvd.mpr hd
  refine ⟨(Nat.squarefree_mul hc).mpr ⟨hq.squarefree, hs⟩, ?_⟩
  rw [Nat.primeFactors_mul hq.ne_zero ha.ne', hq.primeFactors, singleton_union]
  exact card_insert_of_notMem (fun e => hd (Nat.dvd_of_mem_primeFactors e))

theorem main : H1 → H2 → OMA.R_oeis_a097977_R1.H2 := by
  intro coeff dickson n hn
  obtain ⟨A, ha, hs, ct, cop, par⟩ := coeff n hn
  obtain ⟨q, p, lt, hq, hp, he⟩ :=
    dickson A n ha (by omega) (residues cop par) A
  obtain ⟨sq, eq⟩ := extend hq ha hs lt
  exact ⟨p, hp, he.symm ▸ sq, by rw [he, eq, ct]⟩

end
end OMA.R_oeis_a097977_R1_H2_R1
