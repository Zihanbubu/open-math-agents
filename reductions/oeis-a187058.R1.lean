import OMAStatements.S_oeis_a187058
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a187058_R1
open Finset OMA.S_oeis_a187058
open scoped Classical
noncomputable section

open Filter

-- Sieve to X^(12/25), strictly below the square-root barrier.
def H1 : Prop :=
  let f (n i : ℕ) := i^2+i+n
  let A (X : ℕ) := (Ico X (2*X)).filter fun n =>
    ∀ i ∈ range 6, X^12 < (f n i).minFac ^ 25
  ∀ B : ℕ, ∃ X > B, 100 * (X:ℝ) < ((A X).card:ℝ) * (Real.log X)^6

-- For each shift count incidences with a factor between X^(12/25) and sqrt(f).
def H2 : Prop :=
  let f (n i : ℕ) := i^2+i+n
  let A (X : ℕ) := (Ico X (2*X)).filter fun n =>
    ∀ i ∈ range 6, X^12 < (f n i).minFac ^ 25
  ∀ᶠ X in atTop, ∀ i ∈ range 6,
    (((A X).filter fun n => ∃ d : ℕ, d ∣ f n i ∧ X^12 < d^25 ∧ d^2 ≤ f n i).card:ℝ)
      * (Real.log X)^6 ≤ 16 * X

theorem escape (A : Finset ℕ) (bad : ℕ → Finset ℕ) (M X : ℝ) (m : 0 ≤ M)
    (pos : 0 < X) (mass : 100*X < A.card*M)
    (bound : ∀ i ∈ range 6, (bad i).card*M ≤ 16*X) :
    ∃ n ∈ A, ∀ i ∈ range 6, n ∉ bad i := by
  by_contra! h
  have sub : A ⊆ (range 6).biUnion bad := by
    intro n hn
    exact mem_biUnion.mpr (h n hn)
  have cards : (A.card:ℝ) ≤ ∑ i ∈ range 6, ((bad i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le)
  have st := mul_le_mul_of_nonneg_right cards m
  rw [sum_mul] at st
  have top := st.trans (sum_le_sum bound)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at top
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187058.main := by
  intro rough factors
  let f (n i : ℕ) := i^2+i+n
  let A (X : ℕ) := (Ico X (2*X)).filter fun n =>
    ∀ i ∈ range 6, X^12 < (f n i).minFac ^ 25
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨B,hB⟩ := eventually_atTop.1 factors
  obtain ⟨X,big,mass⟩ := rough (N+B)
  let bad (i : ℕ) := (A X).filter fun n =>
    ∃ d : ℕ, d ∣ f n i ∧ X^12 < d^25 ∧ d^2 ≤ f n i
  obtain ⟨n,hn,good⟩ := escape (A X) bad ((Real.log X)^6) X (by positivity)
    (by exact_mod_cast (show 0 < X by omega)) mass (hB X (by omega))
  have h : n ∈ A X := hn
  obtain ⟨window,sift⟩ := mem_filter.mp h
  have lo := (mem_Ico.mp window).1
  have prime (i : ℕ) (hi : i ∈ range 6) : (f n i).Prime := by
    by_contra no
    apply good i hi
    have pos : 0 < f n i := by unfold f; omega
    exact mem_filter.mpr ⟨hn,(f n i).minFac,Nat.minFac_dvd _,sift i hi,
      Nat.minFac_sq_le_self pos no⟩
  exact ⟨n,⟨by simpa [f] using prime 0 (by decide),
    fun i _ hi => prime i (mem_range.mpr (by omega))⟩,by omega⟩

end
end OMA.R_oeis_a187058_R1
