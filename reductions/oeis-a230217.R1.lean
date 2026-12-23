import OMAStatements.S_oeis_a230217
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a230217_R1
open Finset OMA.S_oeis_a230217
open scoped Classical
noncomputable section

open ArithmeticFunction
open scoped ArithmeticFunction Moebius

def H1 : Prop := ∀ L : ℕ, ∃ N : ℕ, L < N ∧
  let S := (Icc N (2*N)).filter fun p => p.Prime ∧ (p+6).Prime
  let X := ((6*N+8 : ℕ) : ℝ)
  let E := X / (Real.log X)^3
  (∑ p ∈ S, ∑ d ∈ (3*p+8).divisors.filter (fun d => d^2 ≤ 3*p+8),
    (μ d : ℝ) * ArithmeticFunction.log d) < -(2 * Real.sqrt X * Real.log X + E)

def H2 : Prop := ∃ L : ℕ, ∀ N : ℕ, L < N →
  let S := (Icc N (2*N)).filter fun p => p.Prime ∧ (p+6).Prime
  let X := ((6*N+8 : ℕ) : ℝ)
  let E := X / (Real.log X)^3
  (∑ p ∈ S, ∑ d ∈ (3*p+8).divisors.filter (fun d => ¬ d^2 ≤ 3*p+8),
    (μ d : ℝ) * ArithmeticFunction.log d) ≤ E

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230217.main := by
  intro small large
  obtain ⟨L,large⟩ := large
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨N,hN,low⟩ := small (L+M)
  specialize large N (by omega)
  let S := (Icc N (2*N)).filter fun p => p.Prime ∧ (p+6).Prime
  let X := ((6*N+8 : ℕ) : ℝ)
  let E := X / (Real.log X)^3
  have mass : 2 * Real.sqrt X * Real.log X < ∑ p ∈ S, vonMangoldt (3*p+8) := by
    have comb := add_lt_add_of_lt_of_le low large
    rw [← sum_add_distrib] at comb
    simp_rw [sum_filter_add_sum_filter_not, sum_moebius_mul_log_eq, sum_neg_distrib] at comb
    dsimp only [S,X]
    linarith
  by_contra miss
  have sub : S.image (fun p => 3*p+8) ⊆ (Ioc 0 ⌊X⌋₊).filter fun t => ¬ t.Prime := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨i,f⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Icc.mp i
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,?_⟩,fun h => miss ⟨p,⟨f.1,f.2,h⟩,by omega⟩⟩
    simp only [X,Nat.floor_natCast]
    omega
  have hx : 1 ≤ X := by dsimp [X]; norm_cast; omega
  have hi := Chebyshev.psi_sub_theta_le hx
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hi
  apply mass.not_ge
  calc
    _ = ∑ t ∈ S.image (fun p => 3*p+8), vonMangoldt t := by
      rw [sum_image]
      intro p _ q _ eq
      dsimp at eq
      omega
    _ ≤ _ := le_trans (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => vonMangoldt_nonneg)) hi

end
end OMA.R_oeis_a230217_R1
