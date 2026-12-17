import OMAReductions.R_oeis_a263573_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a263573_R1_H1_R1
open Finset OMA.S_oeis_a263573
open scoped Classical
noncomputable section

/-- Euclid's parameters m = u+v, n = v. -/
private theorem area {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (odd : Odd u) (co : u.Coprime v) :
    IsArea (u*v*(u+v)*(u+2*v)) := by
  have a : u.Coprime (u+v) := Nat.coprime_self_add_right.mpr co
  have b : (u+2*v).Coprime (u+v) := by
    rw [show u+2*v = (u+v)+v by ring,Nat.coprime_self_add_left]
    exact (Nat.coprime_add_self_left.mpr co).symm
  have c : (u+2*v).Coprime v := (Nat.coprime_add_mul_right_left _ _ _).mpr co
  have d : (u+2*v).Coprime 2 := by
    rw [mul_comm 2 v]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr odd.coprime_two_right
  refine ⟨u*(u+2*v),2*v*(u+v), (u+v)^2+v^2,by positivity,by positivity,by ring,?_,by ring⟩
  rw [Nat.coprime_mul_iff_left]
  exact ⟨(odd.coprime_two_right.mul_right co).mul_right a,(d.mul_right c).mul_right b⟩

/-- A nonincreasing vector of prime multiplicities with unit drops
can be assembled by using each nonempty prime prefix at most once. -/
def H1 : Prop := ∀ (N : ℕ) (e : ℕ → ℕ), Antitone e → e N = 0 →
  (∀ i, e i ≤ e (i+1) + 1) →
  IsPrimorialProd (∏ i ∈ range N, (Nat.nth Nat.Prime i) ^ (e i))

/-- Find exponent profiles among products of four linear forms.
The factors consist of a three-term arithmetic progression
and its common difference. -/
def H2 : Prop := ∀ B : ℕ, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Odd u ∧ u.Coprime v ∧
  B < u*v*(u+v)*(u+2*v) ∧ ∃ (N : ℕ) (e : ℕ → ℕ), Antitone e ∧ e N = 0 ∧
    (∀ i, e i ≤ e (i+1) + 1) ∧
    u*v*(u+v)*(u+2*v) = ∏ i ∈ range N, (Nat.nth Nat.Prime i) ^ (e i)

theorem main : H1 → H2 → OMA.R_oeis_a263573_R1.H1 := by
  intro layers forms
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨u,v,hu,hv,odd,co,lt,N,e,anti,last,drop,eq⟩ := forms B
  have h : u*v*(u+v)*(u+2*v) ∈ S :=
    ⟨area hu hv odd co, eq.symm ▸ layers N e anti last drop⟩
  exact lt.not_ge (cap h)

end
end OMA.R_oeis_a263573_R1_H1_R1

