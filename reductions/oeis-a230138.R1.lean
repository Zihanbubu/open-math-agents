import OMAStatements.S_oeis_a230138
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a230138_R1
open Finset OMA.S_oeis_a230138
open scoped Classical
noncomputable section

private theorem one (m : ℕ) (hm : 1 < m) (rough : m < m.minFac^3)
    (h : m.primeFactorsList.length % 2 = 1) : m.Prime := by
  have prod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  have small (p : ℕ) (hp : p ∈ m.primeFactorsList) : m.minFac ≤ p :=
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  match e : m.primeFactorsList with
  | [] => simp [e] at h
  | [p] =>
    have pp := Nat.prime_of_mem_primeFactorsList (show p ∈ m.primeFactorsList by simp [e])
    simp [e] at prod
    exact prod ▸ pp
  | [p,q] => simp [e] at h
  | p::q::r::s =>
    rw [e,List.prod_cons,List.prod_cons,List.prod_cons] at prod
    have pos : 1 ≤ s.prod := Nat.one_le_iff_ne_zero.mpr fun z => by
      rw [z] at prod
      simp at prod
      omega
    exfalso
    apply rough.not_ge
    calc
      m.minFac^3 = m.minFac*(m.minFac*(m.minFac*1)) := by ring
      _ ≤ p*(q*(r*s.prod)) := Nat.mul_le_mul (small p (by simp [e]))
        (Nat.mul_le_mul (small q (by simp [e])) (Nat.mul_le_mul (small r (by simp [e])) pos))
      _ = _ := prod

def H1 : Prop := ∀ L : ℕ, ∃ N : ℕ, L < N ∧
  let W := fun x : ℕ => if x.primeFactorsList.length % 2 = 1 then (1 : ℤ) else -1
  let S := (Icc N (2*N)).filter fun p =>
    p < p.minFac^3 ∧ p+2 < (p+2).minFac^3 ∧ 2*p-5 < (2*p-5).minFac^3
  0 < ∑ p ∈ S, (W p + W (p+2) + W (2*p-5))

def H2 : Prop := ∃ L : ℕ, ∀ N : ℕ, L < N →
  let W := fun x : ℕ => if x.primeFactorsList.length % 2 = 1 then (1 : ℤ) else -1
  let S := (Icc N (2*N)).filter fun p =>
    p < p.minFac^3 ∧ p+2 < (p+2).minFac^3 ∧ 2*p-5 < (2*p-5).minFac^3
  0 ≤ ∑ p ∈ S, W p * W (p+2) * W (2*p-5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230138.main := by
  intro h₁ h₂
  obtain ⟨L,h₂⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨N,lo,h⟩ := h₁ (M+L+5)
  specialize h₂ N (by omega)
  let W := fun x : ℕ => if x.primeFactorsList.length % 2 = 1 then (1 : ℤ) else -1
  let S := (Icc N (2*N)).filter fun p =>
    p < p.minFac^3 ∧ p+2 < (p+2).minFac^3 ∧ 2*p-5 < (2*p-5).minFac^3
  have pos : 0 < ∑ p ∈ S, (W p + W (p+2) + W (2*p-5) + W p * W (p+2) * W (2*p-5)) := by
    rw [sum_add_distrib]
    exact add_pos_of_pos_of_nonneg h h₂
  have ex : ∃ p ∈ S, 0 < W p + W (p+2) + W (2*p-5) + W p * W (p+2) * W (2*p-5) := by
    by_contra! nh
    exact pos.not_ge (sum_nonpos nh)
  obtain ⟨p,hp,good⟩ := ex
  obtain ⟨a,b,c,d⟩ := mem_filter.mp hp
  have low := (mem_Icc.mp a).1
  refine ⟨p,?_,by omega⟩
  change p.Prime ∧ (p+2).Prime ∧ (2*p-5).Prime
  dsimp only [W] at good
  split_ifs at good with e f g <;> norm_num at good
  exact ⟨one _ (by omega) b e,one _ (by omega) c f,one _ (by omega) d g⟩

end
end OMA.R_oeis_a230138_R1
