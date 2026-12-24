import OMAStatements.S_oeis_a262462
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a262462_R1
open Finset OMA.S_oeis_a262462
open scoped Classical
noncomputable section

def H1 : Prop := ∀ K : ℕ, ∃ X > K,
  let M := (2*X)^2+2
  let A := fun k : ZMod M => ∑ x ∈ Ico X (2*X), ZMod.stdAddChar (k * (Nat.primeCounting (x^2) : ZMod M))
  let B := fun k : ZMod M => ∑ y ∈ Icc 1 (2*X), ZMod.stdAddChar (k * -((y^2 : ℕ) : ZMod M))
  let low := fun k : ZMod M => k.val ≤ X ∨ M ≤ k.val+X
  (M : ℝ) ≤ (∑ k ∈ univ.filter low, A k * B k).re

def H2 : Prop := ∃ K : ℕ, ∀ X > K,
  let M := (2*X)^2+2
  let A := fun k : ZMod M => ∑ x ∈ Ico X (2*X), ZMod.stdAddChar (k * (Nat.primeCounting (x^2) : ZMod M))
  let B := fun k : ZMod M => ∑ y ∈ Icc 1 (2*X), ZMod.stdAddChar (k * -((y^2 : ℕ) : ZMod M))
  let low := fun k : ZMod M => k.val ≤ X ∨ M ≤ k.val+X;
  -(M : ℝ) < (∑ k ∈ univ.filter (fun j => ¬low j), A k * B k).re

theorem offDiagonal {M u v : ℕ} [NeZero M] (hu : u < M) (hv : v < M) (ne : u ≠ v) :
    (∑ k : ZMod M, ZMod.stdAddChar (k * (u : ZMod M)) *
      ZMod.stdAddChar (k * -(v : ZMod M))) = 0 := by
  have h : (u : ZMod M) + -(v : ZMod M) ≠ 0 := by
    rw [← sub_eq_add_neg,Ne,sub_eq_zero]
    intro eq
    have a := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt hu,ZMod.val_natCast_of_lt hv] at a
    exact ne a
  simp_rw [← AddChar.map_add_eq_mul, ← mul_add]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M),if_neg h]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262462.main := by
  rintro many ⟨K,hK⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨X,hX,first⟩ := many (K+N)
  let M := (2*X)^2+2
  let A := fun k : ZMod M => ∑ x ∈ Ico X (2*X), ZMod.stdAddChar (k * (Nat.primeCounting (x^2) : ZMod M))
  let B := fun k : ZMod M => ∑ y ∈ Icc 1 (2*X), ZMod.stdAddChar (k * -((y^2 : ℕ) : ZMod M))
  let low := fun k : ZMod M => k.val ≤ X ∨ M ≤ k.val+X
  have second := hK X (by omega)
  by_contra! none
  have zero : (∑ k : ZMod M, A k * B k) = 0 := by
    unfold A B
    simp_rw [sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    rw [sum_comm]
    apply sum_eq_zero
    intro y hy
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    obtain ⟨pos,up⟩ := mem_Icc.mp hy
    have cap : Nat.primeCounting (x^2) ≤ x^2+1 := Nat.count_le _
    have hv := Nat.pow_le_pow_left up 2
    have hu := Nat.pow_le_pow_left hi.le 2
    apply offDiagonal
    · unfold M
      omega
    · unfold M
      omega
    · intro eq
      exact (by omega : N < x).not_ge (none x ⟨by omega,y,pos,eq⟩)
  have e := sum_filter_add_sum_filter_not (univ : Finset (ZMod M)) low (fun k => A k * B k)
  rw [zero] at e
  have h := congrArg Complex.re e
  rw [Complex.add_re,Complex.zero_re] at h
  change (M : ℝ) ≤ (∑ k ∈ univ.filter low, A k * B k).re at first
  change -(M : ℝ) < (∑ k ∈ univ.filter (fun j => ¬low j), A k * B k).re at second
  linarith

end
end OMA.R_oeis_a262462_R1
