import OMAReductions.R_oeis_a224487_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a224487_R1_H3_R1
open Finset OMA.S_oeis_a224487
open scoped Classical
noncomputable section

/-- The low two digits obstruct perfect powers, for an arbitrary
natural high part and no primality restriction on the putative root. -/
def H1 : Prop := ∀ b q x z : ℕ, q.Prime → q ∣ b → ¬ q^2 ∣ b →
  x^q ≠ 1+b+b^2*z

/-- Truncated prime-power values on a progression of bases.
The local restrictions are consistent, for example b congruent to
the primorial through n modulo its square. -/
def H2 : Prop := ∀ n B : ℕ, 1 < n → ∃ b p k : ℕ, B < b ∧
    (∀ q : ℕ, q.Prime → q ≤ n → q ∣ b ∧ ¬ q^2 ∣ b) ∧
    p.Prime ∧ 0 < k ∧ k ≤ n ∧ S n b = p^k

theorem main : H1 → H2 → OMA.R_oeis_a224487_R1.H3 := by
  intro obstruction hits n hn
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨b,p,k,large,localize,hp,hk,bd,eq⟩ := hits n (max B (Nat.fib n)) hn
  have digits : ∃ z : ℕ, S n b = 1+b+b^2*z := by
    suffices ∀ m : ℕ, ∃ z : ℕ, S (m+2) b = 1+b+b^2*z by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [hm,add_comm]
      exact this m
    intro m
    induction m with
    | zero =>
      refine ⟨0,?_⟩
      norm_num [S,show Icc (1:ℕ) 2 = {1,2} by decide]
    | succ m ih =>
      obtain ⟨z,old⟩ := ih
      refine ⟨z+Nat.fib (m+3)*b^m,?_⟩
      unfold S at *
      rw [show m.succ+2 = (m+2)+1 by omega,sum_Icc_succ_top (by omega),old,
        show m+2+1-1 = m+2 by omega,pow_add]
      ring
  have one : k = 1 := by
    by_contra ne
    let q := k.minFac
    have prime : q.Prime := Nat.minFac_prime ne
    obtain ⟨dvd,once⟩ := localize q prime ((Nat.minFac_le hk).trans bd)
    obtain ⟨u,hu⟩ := Nat.minFac_dvd k
    obtain ⟨z,hz⟩ := digits
    apply obstruction b q (p^u) z prime dvd once
    rw [← pow_mul,mul_comm u,← hu,← eq,hz]
  rw [one,pow_one] at eq
  have hy : (S n b).Prime := eq.symm ▸ hp
  exact (lt_of_le_of_lt (le_max_left _ _) large).not_ge
    (cap (show Nat.fib n < b ∧ (S n b).Prime from
      ⟨lt_of_le_of_lt (le_max_right _ _) large,hy⟩))

end
end OMA.R_oeis_a224487_R1_H3_R1
