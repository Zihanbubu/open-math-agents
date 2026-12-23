import OMAStatements.S_oeis_a216880
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a216880_R1
open Finset OMA.S_oeis_a216880
open scoped Classical
noncomputable section

open ArithmeticFunction

private theorem pure {p : ℕ} (hp : p.Prime) (large : 7 < p) (h7 : p%7 ≠ 1)
    (pw : IsPrimePow (6*p+1)) : (6*p+1).Prime := by
  obtain ⟨q,e,hq,he,eq⟩ := (isPrimePow_nat_iff _).mp pw
  by_cases first : e = 1
  · subst e
    rw [pow_one] at eq
    exact eq ▸ hq
  have lb := hq.two_le
  have qsmall : q < p := by
    have b := Nat.pow_le_pow_right hq.pos (show 2 ≤ e by omega)
    nlinarith
  have div : q-1 ∣ 6*p := by
    have h := Nat.sub_dvd_pow_sub_pow q 1 e
    simpa [eq] using h
  have cop : p.Coprime (q-1) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have d : q-1 ∣ 6 := cop.symm.dvd_of_dvd_mul_right div
  have lim := Nat.le_of_dvd (by decide : 0 < 6) d
  have qd : q ∣ 6*p+1 := eq ▸ dvd_pow_self q he.ne'
  have maxq : q ≤ 7 := by omega
  have ne4 : q ≠ 4 := fun v => (by norm_num : ¬Nat.Prime 4) (v ▸ hq)
  interval_cases q <;> norm_num at d <;> omega

private theorem split_mass (p : ℕ) (no : ¬IsPrimePow (6*p+1)) :
    (∑ d ∈ (6*p+1).properDivisors.filter (fun d => d^2 ≤ 6*p+1), vonMangoldt d) +
    (∑ d ∈ (6*p+1).properDivisors.filter (fun d => ¬ d^2 ≤ 6*p+1), vonMangoldt d) =
      Real.log (6*p+1 : ℕ) := by
  rw [sum_filter_add_sum_filter_not, ← vonMangoldt_sum, ← Nat.insert_self_properDivisors (by omega),
    sum_insert Nat.self_notMem_properDivisors, vonMangoldt_eq_zero_iff.mpr no,zero_add]

def H1 : Prop := ∀ L : ℕ, ∃ N : ℕ, L < N ∧
  let P := (Icc N (2*N)).filter fun p => p.Prime ∧ p%7 ≠ 1
  2 * (∑ p ∈ P, ∑ d ∈ (6*p+1).properDivisors.filter (fun d => d^2 ≤ 6*p+1),
    vonMangoldt d) < ∑ p ∈ P, Real.log (6*p+1 : ℕ)

def H2 : Prop := ∃ L : ℕ, ∀ N : ℕ, L < N →
  let P := (Icc N (2*N)).filter fun p => p.Prime ∧ p%7 ≠ 1
  2 * (∑ p ∈ P, ∑ d ∈ (6*p+1).properDivisors.filter (fun d => ¬ d^2 ≤ 6*p+1),
    vonMangoldt d) ≤ ∑ p ∈ P, Real.log (6*p+1 : ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216880.main := by
  intro lower upper
  obtain ⟨L,h⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨N,large,l⟩ := lower (L+M+7)
  specialize h N (by omega)
  by_contra miss
  let P := (Icc N (2*N)).filter fun p => p.Prime ∧ p%7 ≠ 1
  have no (p : ℕ) (a : p ∈ P) : ¬ IsPrimePow (6*p+1) := by
    obtain ⟨i,hp,h7⟩ := mem_filter.mp a
    have le := (mem_Icc.mp i).1
    exact fun pw => miss ⟨3*p-2,⟨p,hp,pure hp (by omega) h7 pw,rfl⟩,by omega⟩
  have t := sum_congr (s₁ := P) rfl (fun p hp => split_mass p (no p hp))
  rw [sum_add_distrib] at t
  dsimp only [P] at t
  have x := add_lt_add_of_lt_of_le l h
  linarith

end
end OMA.R_oeis_a216880_R1
