import OMAReductions.R_oeis_a349943_R1
import Mathlib

/-! Quartic residuals and a first moment sieve. Following the two-squares
observation in @MBimrose's note on the step. Count pairs instead of
quadruples, then count incidences with large obstructing primes. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a349943_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a349943 OMA.R_oeis_a349943_R1

private def weight (x : ℕ × ℕ) := 9*x.1^4 + x.2^4
private def bad (r : ℕ) : Finset ℕ :=
  r.primeFactors.filter fun q => q % 4 = 3 ∧ ¬ Even (padicValNat q r)
private def sift (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (9*n+1) ×ˢ range (9*n+1)).filter fun x =>
    weight x ≤ 9*n ∧ ∀ q ∈ bad (9*n - weight x), 257 < q ∧ 9*n < q^3
private def loss (n : ℕ) (x : ℕ × ℕ) :=
  ((bad (9*n - weight x)).filter fun q => 257 < q ∧ 9*n < q^3).card

private lemma finiteReps (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have f := Set.finite_Iic (9*n)
  apply (f.prod (f.prod (f.prod f))).subset
  rintro ⟨u,v,w,z⟩ ht
  have e : 9*u^4 + v^4 + w^2 + z^2 = 9*n := (representation.mp ht).2
  have hu := Nat.le_self_pow (by decide : 4 ≠ 0) u
  have hv := Nat.le_self_pow (by decide : 4 ≠ 0) v
  have hw := Nat.le_self_pow (by decide : 2 ≠ 0) w
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  change u ≤ 9*n ∧ v ≤ 9*n ∧ w ≤ 9*n ∧ z ≤ 9*n
  omega

private lemma liftPair (n : ℕ) (x : ℕ × ℕ) (hx : x ∈ sift n)
    (hl : loss n x = 0) : 0 < a n := by
  obtain ⟨hu,hs⟩ := (mem_filter.mp hx).2
  have h : ∃ c d : ℕ, 9*n - weight x = c^2+d^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hm
    by_contra he
    have hb : q ∈ bad (9*n-weight x) := mem_filter.mpr ⟨hq,hm,he⟩
    have ht : 0 < loss n x := card_pos.mpr ⟨q, mem_filter.mpr ⟨hb,hs q hb⟩⟩
    omega
  obtain ⟨c,d,e⟩ := h
  unfold weight at hu e
  apply (Set.ncard_pos (finiteReps n)).mpr
  rcases le_total c d with h|h
  · exact ⟨(x.1,x.2,c,d), representation.mpr ⟨h,by dsimp; omega⟩⟩
  · exact ⟨(x.1,x.2,d,c), representation.mpr ⟨h,by dsimp; omega⟩⟩

/-- Lower bound for the population left by the small prime sieve. -/
def H1 : Prop := ∀ n : ℕ, ¬16 ∣ n → n.sqrt.sqrt / 8 < (sift n).card

/-- The large-prime incidence count has mean at most 99/100. -/
def H2 : Prop := ∀ n : ℕ, ¬16 ∣ n →
  100 * (∑ x ∈ sift n, loss n x) ≤ 99 * (sift n).card

theorem main : H1 → H2 → OMA.R_oeis_a349943_R1.H1 := by
  intro h₁ h₂ n hn
  by_contra h
  have hmin : ∀ x ∈ sift n, 1 ≤ loss n x := by
    intro x hx
    exact Nat.pos_of_ne_zero (fun he => h (liftPair n x hx he))
  have ht : (sift n).card ≤ ∑ x ∈ sift n, loss n x := by
    simpa using (sum_le_sum hmin)
  have := h₁ n hn
  have := h₂ n hn
  omega

end
end OMA.R_oeis_a349943_R1_H1_R1

