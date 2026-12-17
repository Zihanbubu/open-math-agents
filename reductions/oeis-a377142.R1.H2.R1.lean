import OMAReductions.R_oeis_a377142_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a377142_R1_H2_R1
open Finset OMA.S_oeis_a377142
open scoped Classical
noncomputable section

open LucasLehmer

private lemma doubleTrace (A : Matrix (Fin 2) (Fin 2) ℤ) (ha : A.det = 1) :
    (A^2).trace = A.trace^2-2 := by
  simp only [Matrix.det_fin_two] at ha
  simp [sq,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply]
  linear_combination -2*ha

/-- A divisibility problem for a fixed integral matrix, sampled at powers of two. -/
def H1 : Prop := ∀ B : ℕ, ∃ n > B,
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![2,3;1,2]
  ((2^(n+2)-1 : ℕ) : ℤ) ∣ (A^(2^n)).trace

/-- The sufficient direction of the Lucas-Lehmer criterion. -/
def H2 : Prop := ∀ p : ℕ, 1 < p → LucasLehmerTest p → Nat.Prime (2^p-1)

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1.H2 := by
  intro hTr ll
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![2,3;1,2]
  have det : A.det = 1 := by norm_num [A,Matrix.det_fin_two]
  have tr (j : ℕ) : (A^(2^j)).trace = LucasLehmer.s j := by
    induction j with
    | zero => norm_num [A,Matrix.trace,Fin.sum_univ_two,LucasLehmer.s]
    | succ j ih =>
      rw [pow_succ (2:ℕ),pow_mul,doubleTrace _ (by rw [Matrix.det_pow,det,one_pow]),ih]
      rfl
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hn,h⟩ := hTr B
  change ((2^(n+2)-1 : ℕ) : ℤ) ∣ (A^(2^n)).trace at h
  rw [tr] at h
  have pr : Nat.Prime (2^(n+2)-1) := by
    apply ll _ (by omega)
    unfold LucasLehmerTest lucasLehmerResidue
    rw [sZMod_eq_s]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have e : 2*2^(n+1) = (2:ℕ)^(n+2) := by rw [pow_succ _ (n+1),mul_comm]
  have ht : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  refine ⟨2^(n+1),⟨by omega,?_⟩,by omega⟩
  rw [e,Nat.totient_prime pr,Nat.totient_prime_pow_succ Nat.prime_two (n+1)]
  omega

end
end OMA.R_oeis_a377142_R1_H2_R1

