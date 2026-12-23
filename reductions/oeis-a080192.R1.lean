import OMAStatements.S_oeis_a080192
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a080192_R1
open Finset OMA.S_oeis_a080192
open scoped Classical
noncomputable section

open Filter Topology

def H1 : Prop := Tendsto (fun x : ℕ =>
    (Nat.count P x : ℝ) / Nat.primeCounting' x) atTop (𝓝 (1/3 : ℝ))

-- Regular variation of the unrestricted prime sequence.
def H2 : Prop := ∀ f : ℕ → ℕ, ∀ c : ℝ, 0 < c →
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c) →
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (f n) : ℝ) / Nat.nth Nat.Prime n)
      atTop (𝓝 c)

theorem infinite_support (dens : H1) : (Set.ofPred P).Infinite := by
  unfold H1 at dens
  apply Set.infinite_of_forall_exists_gt
  intro N
  have h₁ : ∀ᶠ x : ℕ in atTop,
      (1/6 : ℝ) < (Nat.count P x : ℝ) / Nat.primeCounting' x :=
    dens.eventually (lt_mem_nhds (by norm_num : (1/6 : ℝ) < 1/3))
  obtain ⟨x,hx,hy⟩ := (h₁.and (Nat.tendsto_primeCounting'.eventually
    (eventually_gt_atTop (6*(N+1))))).exists
  have pos : 0 < (Nat.primeCounting' x : ℝ) :=
    by exact_mod_cast (show 0 < Nat.primeCounting' x by omega)
  have gt : 6*((N:ℝ)+1) < Nat.primeCounting' x := by exact_mod_cast hy
  have big : N+1 < Nat.count P x := by
    have hx' := (lt_div_iff₀ pos).mp hx
    have hh : (N:ℝ)+1 < Nat.count P x := by linarith
    exact_mod_cast hh
  by_contra! no
  rw [Nat.count_eq_card_filter_range] at big
  have incl : (range x).filter P ⊆ range (N+1) := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le (no y (mem_filter.mp hy).2))
  exact big.not_ge (by simpa using card_le_card incl)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080192.main := by
  intro dens reg
  unfold H1 at dens
  have inf := infinite_support dens
  let f (n : ℕ) := Nat.primeCounting' (Nat.nth P n)
  have ht : Tendsto (Nat.nth P) atTop atTop := (Nat.nth_strictMono inf).tendsto_atTop
  have h : Tendsto (fun n : ℕ => (n : ℝ) / f n) atTop (𝓝 (1/3 : ℝ)) := by
    refine (Tendsto.comp dens ht).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,Nat.count_nth_of_infinite inf,f]
  have hi : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (3 : ℝ)) := by
    simpa using h.inv₀ (by norm_num)
  refine (reg f 3 (by norm_num) hi).congr' ?_
  filter_upwards with n
  have hp : Nat.Prime (Nat.nth P n) := (Nat.nth_mem_of_infinite inf n).1
  have back : Nat.nth Nat.Prime (f n) = Nat.nth P n := Nat.nth_count hp
  rw [back]

end
end OMA.R_oeis_a080192_R1
