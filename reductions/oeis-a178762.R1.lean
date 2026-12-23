import OMAStatements.S_oeis_a178762
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a178762_R1
open Finset OMA.S_oeis_a178762
open scoped Classical
noncomputable section

-- The thin family still includes F_u (b=1) and Lucas numbers (u=2*b).
def H1 : Prop := ∀ u b : ℕ, 0 < b → 2*b ≤ u →
    Nat.fib (u/2) * Nat.fib b ≤ Nat.fib u

def H2 : Prop := ∀ N : ℕ, ∃ u > N, ∃ b p : ℕ, 0 < b ∧ 2*b ≤ u ∧
    p.Prime ∧ Nat.fib u = p * Nat.fib b

theorem growth : H1 := by
  intro u b hb h
  have le := Nat.fib_mono (show u/2 ≤ u-b by omega)
  have e := Nat.fib_add (u-b) (b-1)
  rw [show u-b+(b-1)+1=u by omega,show b-1+1=b by omega] at e
  apply le_trans (Nat.mul_le_mul_right (Nat.fib b) (le.trans Nat.fib_le_fib_succ))
  omega

theorem certificate (u b p : ℕ) (hb : 0 < b) (lt : b < u)
    (mul : Nat.fib u = p * Nat.fib b) : IsFibInt p := by
  refine ⟨Finsupp.single u 1 + Finsupp.single b (-1), ?_⟩
  have dis : Disjoint (Finsupp.single u (1:ℤ)).support
      (Finsupp.single b (-1:ℤ)).support := by
    simp [ne_of_gt lt]
  rw [Finsupp.prod_add_index_of_disjoint dis,
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  have nz : (Nat.fib b : ℚ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hb).ne'
  simp [mul, nz]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178762.main := by
  intro size many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨u,hu,b,p,hb,h,pr,mul⟩ := many (2*N+10)
  have ge := size u b hb h
  rw [mul] at ge
  have bd := Nat.le_of_mul_le_mul_right ge (Nat.fib_pos.mpr hb)
  have high := Nat.le_fib_self (show 5 ≤ u/2 by omega)
  exact ⟨p,⟨pr,certificate u b p hb (by omega) mul⟩,by omega⟩

end
end OMA.R_oeis_a178762_R1
