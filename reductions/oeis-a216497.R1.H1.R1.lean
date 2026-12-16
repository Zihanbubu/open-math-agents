import OMAReductions.R_oeis_a216497_R1
import Mathlib

/-! A dyadic correlation criterion for prescribed prime endpoints.
Use differences d = 210 i. Split the four primality tests into two
binary profiles. The loss only charges negative correlations after
aggregation over a whole scale, not over individual dyadic cells. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a216497_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a216497

private def leftPair (p i : ℕ) : ℤ :=
  if (p-210*i).Prime ∧ (p-2*(210*i)).Prime then 1 else 0
private def rightPair (p i : ℕ) : ℤ :=
  if (p-3*(210*i)).Prime ∧ (p-4*(210*i)).Prime then 1 else 0
private def height (p : ℕ) := Nat.log 2 ((p-1)/840)

private def mass (f : ℕ → ℤ) (a : ℕ) : ℕ → ℤ
  | 0 => f a
  | h+1 => mass f a h + mass f (a+2^h) h

private def detail (f g : ℕ → ℤ) (a : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | h+1, 0 => (mass f a h - mass f (a+2^h) h) *
      (mass g a h - mass g (a+2^h) h)
  | h+1, j+1 => 2 * (detail f g a h j + detail f g (a+2^h) h j)

private lemma identity (f g : ℕ → ℤ) (a h : ℕ) :
    2^h * mass (fun i => f i * g i) a h =
      mass f a h * mass g a h + ∑ j ∈ range h, detail f g a h j := by
  induction h generalizing a with
  | zero => simp [mass]
  | succ h ih =>
    rw [sum_range_succ']
    simp only [detail, ← Finset.mul_sum, sum_add_distrib, mass]
    linear_combination 2 * ih a + 2 * ih (a+2^h)

private def total (p : ℕ) (f : ℕ → ℤ) := mass f 1 (height p)
private def loss (p : ℕ) : ℤ :=
  ∑ j ∈ range (height p), max 0 (-detail (leftPair p) (rightPair p) 1 (height p) j)

private lemma vanish (p : ℕ) (hp : p ∈ S) (a h : ℕ) (ha : 0 < a) :
    mass (fun i => leftPair p i * rightPair p i) a h = 0 := by
  induction h generalizing a with
  | zero =>
    rw [mass]
    unfold leftPair rightPair
    split_ifs with h₁ h₂
    · have hpos := h₂.2.pos
      exact (hp.2 ⟨210*a,by omega,by omega,h₁.1,h₁.2,h₂.1,h₂.2⟩).elim
    all_goals simp
  | succ h ih =>
    rw [mass, ih a ha, ih _ (Nat.add_pos_left ha _), add_zero]

/-- Binary prime pair coverage at the first two translates. -/
def H1 : Prop := ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → 0 < total p (leftPair p)

/-- Binary prime pair coverage at the other two translates. -/
def H2 : Prop := ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → 0 < total p (rightPair p)

/-- A relative first moment bound on the negative part of the Haar
correlations. This condition alone also permits identically zero profiles. -/
def H3 : Prop := ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
  10 * loss p ≤ 9 * (total p (leftPair p) * total p (rightPair p))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a216497_R1.H1 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  apply (Set.finite_Iic (a+b+c)).subset
  intro p hp
  change p ∈ S at hp
  change p ≤ a+b+c
  by_contra! h
  have hpos := mul_pos (ha p (by omega) hp.1) (hb p (by omega) hp.1)
  have hbnd := hc p (by omega) hp.1
  have he := identity (leftPair p) (rightPair p) 1 (height p)
  rw [vanish p hp 1 (height p) (by decide), mul_zero] at he
  have hneg : -(∑ j ∈ range (height p), detail (leftPair p) (rightPair p) 1 (height p) j)
      ≤ loss p := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  unfold total at hpos hbnd
  omega

end
end OMA.R_oeis_a216497_R1_H1_R1

