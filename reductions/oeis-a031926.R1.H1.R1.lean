import OMAReductions.R_oeis_a031926_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a031926_R1_H1_R1
open Finset OMA.S_oeis_a031926
open scoped Classical
noncomputable section

/-- A fixed pair has order at least X / log^2 X on some late dyadic blocks. -/
def H1 : Prop := ∃ C : ℕ, ∀ B : ℕ, ∃ k > B, 2^k < C*k^2 *
  ((Ioc (2^k) (2^(k+1))).filter fun p : ℕ => p.Prime ∧ (p+8).Prime).card

/-- A little-oh upper sieve estimate only for the two admissible triples. -/
def H2 : Prop := ∀ d : ℕ, d = 2 ∨ d = 6 → ∀ C : ℕ, ∃ B : ℕ, ∀ k > B,
  C*k^2 * ((Ioc (2^k) (2^(k+1))).filter fun p : ℕ =>
    p.Prime ∧ (p+8).Prime ∧ (p+d).Prime).card ≤ 2^k

private theorem interior {p q : ℕ} (big : 3 < p) (hp : p.Prime)
    (he : (p+8).Prime) (lo : p < q) (hi : q < p+8) (hq : q.Prime) :
    q = p+2 ∨ q = p+6 := by
  have avoid (m : ℕ) (hm : m.Prime) (gt : 3 < m) :
      ¬ 2 ∣ m ∧ ¬ 3 ∣ m := by
    constructor
    · intro h
      have := hm.eq_one_or_self_of_dvd 2 h
      omega
    · intro h
      have := hm.eq_one_or_self_of_dvd 3 h
      omega
  have a := avoid p hp big
  have b := avoid q hq (by omega)
  have c := avoid (p+8) he (by omega)
  have rem : p % 3 = 2 := by
    have f := mt Nat.dvd_iff_mod_eq_zero.mpr c.2
    rw [Nat.add_mod] at f
    have z := mt Nat.dvd_iff_mod_eq_zero.mpr a.2
    by_cases h : p%3 = 1
    · rw [h] at f
      exact (f (by decide)).elim
    omega
  have skip : q ≠ p+4 := by
    intro e
    apply b.2
    rw [e,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,rem]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a031926_R1.H1 := by
  rintro ⟨C,pairs⟩ triples
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M,cap⟩
  obtain ⟨U,hu⟩ := triples 2 (Or.inl rfl) (2*C)
  obtain ⟨V,hv⟩ := triples 6 (Or.inr rfl) (2*C)
  obtain ⟨k,large,lower⟩ := pairs (max (max M 3) (max U V))
  let I := Ioc ((2:ℕ)^k) (2^(k+1))
  let A := I.filter fun p => p.Prime ∧ (p+8).Prime
  let T := fun d : ℕ => I.filter fun p => p.Prime ∧ (p+8).Prime ∧ (p+d).Prime
  have cover : A ⊆ T 2 ∪ T 6 := by
    intro p h
    obtain ⟨mem,hp,he⟩ := mem_filter.mp h
    have l : 2^k < p := (mem_Ioc.mp mem).1
    have z : k < 2^k := Nat.lt_two_pow_self
    by_contra bad
    have good : P p := by
      refine ⟨hp,he,?_⟩
      intro q lo hi hq
      apply bad
      rcases interior (by omega) hp he lo hi hq with e|e
      · subst q
        exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,hp,he,hq⟩))
      · subst q
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem,hp,he,hq⟩))
    exact (show M < p by omega).not_ge (cap good)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  specialize hu k (by omega)
  specialize hv k (by omega)
  change 2^k < C*k^2*A.card at lower
  change 2*C*k^2*(T 2).card ≤ 2^k at hu
  change 2*C*k^2*(T 6).card ≤ 2^k at hv
  have r := lower.trans_le (Nat.mul_le_mul_left _ bound)
  linarith

end
end OMA.R_oeis_a031926_R1_H1_R1
