import OMAStatements.S_oeis_a096301
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a096301_R1
open Finset OMA.S_oeis_a096301
open scoped Classical
noncomputable section

/-- The first moment of adjacent digit sums at gap one diverges on each tail. -/
def H1 : Prop :=
  ∀ M K : ℕ, ∃ N : ℕ,
    let F := fun r : ℕ => ((Ioc M N).filter fun n =>
      sumDigits ((n+1)^(n+1)) = sumDigits (n^n) + 1 ∧ sumDigits (n^n) % 10 = r).card
    K ≤ ∑ r ∈ range 10, F r

/-- Collision estimate among the ten possible terminal digits at gap one. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ N : ℕ,
    let F := fun r : ℕ => ((Ioc M N).filter fun n =>
      sumDigits ((n+1)^(n+1)) = sumDigits (n^n) + 1 ∧ sumDigits (n^n) % 10 = r).card
    K ≤ ∑ r ∈ range 10, F r →
    9 * (∑ r ∈ range 10, F r ^ 2) < (∑ r ∈ range 10, F r) ^ 2

lemma same (x : ℕ) (hx : x % 10 = 0) :
    prodNonzeroDigits x = prodNonzeroDigits (x+1) := by
  by_cases h : x = 0
  · subst x
    simp [prodNonzeroDigits]
  unfold prodNonzeroDigits
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (show 0 < x by omega),
    Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (show 0 < x+1 by omega)]
  simp [hx,show (x+1)%10 = 1 by omega,show (x+1)/10 = x/10 by omega]

lemma forceZero (F : ℕ → ℕ)
    (h : 9 * (∑ r ∈ range 10, F r ^ 2) < (∑ r ∈ range 10, F r) ^ 2) :
    0 < F 0 := by
  by_contra! hn
  have z : F 0 = 0 := by omega
  have bad := sq_sum_le_card_mul_sum_sq (s := (range 10).erase 0) (f := F)
  rw [show ((range 10).erase 0).card = 9 by decide] at bad
  have e : 0 ∈ range 10 := by simp
  rw [← sum_erase_add _ (fun r => F r ^ 2) e,← sum_erase_add _ F e] at h
  simp only [z,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  exact (not_lt_of_ge bad) h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096301.main := by
  intro h g
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨K,hK⟩ := g M
  obtain ⟨N,hN⟩ := h M K
  let F := fun r : ℕ => ((Ioc M N).filter fun n =>
    sumDigits ((n+1)^(n+1)) = sumDigits (n^n) + 1 ∧ sumDigits (n^n) % 10 = r).card
  have pos := forceZero F (hK N hN)
  unfold F at pos
  obtain ⟨n,hn⟩ := card_pos.mp pos
  obtain ⟨hn,eq,z⟩ := mem_filter.mp hn
  have gt := (mem_Ioc.mp hn).1
  refine ⟨n,⟨by omega,?_⟩,gt⟩
  unfold a
  rw [eq]
  exact same _ z

end
end OMA.R_oeis_a096301_R1
