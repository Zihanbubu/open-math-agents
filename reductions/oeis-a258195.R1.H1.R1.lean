import OMAReductions.R_oeis_a258195_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a258195_R1_H1_R1
open Finset OMA.S_oeis_a258195
open scoped Classical
noncomputable section

/-- A local invariant of the odd-part recursion. -/
def H1 : Prop := ∀ j : ℕ, ¬ 2 ∣ f j

/-- A prime-free coverage criterion. On arbitrarily late blocks the
odd integers missed by the trajectory have small reciprocal mass. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
    (∑ m ∈ (Icc k (4^(k+1))).filter (fun m : ℕ => ¬ 2 ∣ m ∧ ∀ j, f j ≠ m),
      (1 / m : ℝ)) < 1/2

lemma hit (h : H2) (B : ℕ) : ∃ j, P j ∧ B < f j := by
  obtain ⟨k, hk, hm⟩ := h (B+3)
  have hc : k.primesBelow.card ≤ k := by
    have hle : k.primesBelow ⊆ range k := by
      intro p hp
      exact mem_range.mpr (Nat.mem_primesBelow.mp hp).1
    simpa using card_le_card hle
  by_contra! he
  refine (not_lt.mpr ((one_half_le_sum_primes_ge_one_div k).trans ?_)) hm
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
  intro p hp
  obtain ⟨hu, hl⟩ := mem_sdiff.mp hp
  obtain ⟨hup, hprime⟩ := Nat.mem_primesBelow.mp hu
  have hkp : k ≤ p := le_of_not_gt fun hlt => hl (Nat.mem_primesBelow.mpr ⟨hlt, hprime⟩)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hkp, ?_⟩, ?_, ?_⟩
  · exact (Nat.le_of_lt_succ hup).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro h2
    rcases (Nat.dvd_prime hprime).mp h2 with h | h <;> omega
  · intro j hj
    have ex : ∃ m, f m = p := ⟨j,hj⟩
    have eq := Nat.find_spec ex
    have hP : P (Nat.find ex) := by
      refine ⟨by rw [eq]; exact hprime, fun m hm' em => ?_⟩
      exact (Nat.find_min ex hm') (em.trans eq)
    have ht := he _ hP
    omega
theorem main : H1 → H2 → OMA.R_oeis_a258195_R1.H1 := by
  intro odd miss
  have hi : (Set.ofPred P).Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := (hfin.image f).bddAbove
    obtain ⟨j, hj, hj'⟩ := hit miss B
    exact hj'.not_ge (hB ⟨j, hj, rfl⟩)
  intro n _
  have h := Nat.nth_mem_of_infinite hi (n-1)
  refine ⟨h.1, ?_⟩
  intro he
  exact odd (Nat.nth P (n-1)) (dvd_of_eq he.symm)

end
end OMA.R_oeis_a258195_R1_H1_R1
