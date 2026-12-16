import OMAReductions.R_oeis_a267084_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a267084_R1_H1_R1
open Finset OMA.S_oeis_a267084
open scoped Classical
noncomputable section

/- On a nonzero residue the two complementary partial sums have
   opposite phases. Their positive second moments can therefore be
   tested separately against half the harmonic mass. -/
open AddChar
private abbrev N (m : ℕ) := 2*m+1
private abbrev F (m : ℕ) := ZMod (N m)
private def wave (m : ℕ) (j : F m) : ℂ :=
  ZMod.stdAddChar ((sumPrimes (N m) : F m) * j)

private def small (m : ℕ) : Finset (F m) :=
  univ.filter fun j => 3*j.val < N m
private def large (m : ℕ) : Finset (F m) :=
  univ.filter fun j => ¬ 3*j.val < N m

private def energy (m : ℕ) (s : Finset (F m)) : ℝ :=
  ‖∑ j ∈ s, wave m j‖ ^ 2 / (N m : ℝ)^2

private def level (x : ℕ) : ℝ :=
  ∑ m ∈ Icc x (x*x), 1 / (2 * (N m : ℝ))

def H1 : Prop := ∃ B : ℕ, ∀ x > B,
  (∑ m ∈ Icc x (x*x), energy m (small m)) < level x

def H2 : Prop := ∃ B : ℕ, ∀ x > B,
  level x < ∑ m ∈ Icc x (x*x), energy m (large m)

private lemma matchEnergy (m : ℕ) (h : ¬ N m ∣ sumPrimes (N m)) :
    energy m (small m) = energy m (large m) := by
  have ne : (sumPrimes (N m) : F m) ≠ 0 :=
    fun eq => h ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have hz : (∑ j ∈ small m, wave m j) + (∑ j ∈ large m, wave m j) = 0 := by
    unfold small large
    rw [sum_filter_add_sum_filter_not]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ ne)
  unfold energy
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg]

theorem main : H1 → H2 → OMA.R_oeis_a267084_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  apply Set.infinite_of_forall_exists_gt
  intro t
  let x := t+A+B+1
  by_contra ht
  have eq : ∀ m ∈ Icc x (x*x), energy m (small m) = energy m (large m) := by
    intro m hm
    have hx := (mem_Icc.mp hm).1
    refine matchEnergy m (fun hd => ht ⟨N m, ⟨by unfold N; omega, hd⟩, ?_⟩)
    unfold N
    unfold x at hx
    omega
  exact (ne_of_lt ((hA x (by unfold x; omega)).trans
    (hB x (by unfold x; omega)))) (sum_congr rfl eq)

end
end OMA.R_oeis_a267084_R1_H1_R1

