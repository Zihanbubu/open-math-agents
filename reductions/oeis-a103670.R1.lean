import OMAStatements.S_oeis_a103670
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a103670_R1
open Finset OMA.S_oeis_a103670
open scoped Classical
noncomputable section

/-- First moment for missing short factorial words. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let d := (Nat.digits 2 (n-2).factorial).length
    let t := max n (2^d * Nat.sqrt n / d)
    let P := Icc t (min (t+t/2) (n^n))
    let hit := fun m k : ℕ => (Nat.digits 2 k.factorial).IsInfix (Nat.digits 2 m.factorial)
    2 * (∑ m ∈ P, ((range (n-1)).filter fun k => ¬ hit m k).card) < P.card

/-- First moment for matches strictly between the prefix and the diagonal. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let d := (Nat.digits 2 (n-2).factorial).length
    let t := max n (2^d * Nat.sqrt n / d)
    let P := Icc t (min (t+t/2) (n^n))
    let hit := fun m k : ℕ => (Nat.digits 2 k.factorial).IsInfix (Nat.digits 2 m.factorial)
    2 * (∑ m ∈ P, ((Ico (n-1) m).filter (hit m)).card) ≤ P.card

lemma witness (h : H1) (g : H2) (n : ℕ) (hn : 1 ≤ n) : ∃ m ≤ n^n, f m = n := by
  by_cases hs : n < 6
  · refine ⟨n-1, ?_, ?_⟩ <;> interval_cases n <;> decide +kernel
  let d := (Nat.digits 2 (n-2).factorial).length
  let t := max n (2^d * Nat.sqrt n / d)
  let P := Icc t (min (t+t/2) (n^n))
  let hit := fun m k : ℕ => (Nat.digits 2 k.factorial).IsInfix (Nat.digits 2 m.factorial)
  let A := fun m => ((range (n-1)).filter fun k => ¬ hit m k).card
  let B := fun m => ((Ico (n-1) m).filter (hit m)).card
  have ha : 2 * (∑ m ∈ P, A m) < P.card := h n (by omega)
  have hb : 2 * (∑ m ∈ P, B m) ≤ P.card := g n (by omega)
  have good : ∃ m ∈ P, A m + B m = 0 := by
    by_contra! H
    have many : P.card ≤ ∑ m ∈ P, (A m + B m) := calc
      _ = ∑ _m ∈ P, 1 := by simp
      _ ≤ _ := sum_le_sum fun m hm => Nat.one_le_iff_ne_zero.mpr (H m hm)
    rw [sum_add_distrib] at many
    omega
  obtain ⟨m,hm,zero⟩ := good
  obtain ⟨low,up⟩ := mem_Icc.mp hm
  have hnm : n ≤ m := le_trans (le_max_left _ _) low
  have short : ∀ k < n-1, hit m k := by
    intro k hk
    by_contra no
    have : 0 < A m := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,no⟩⟩
    omega
  have long : ∀ k ∈ Ico (n-1) m, ¬ hit m k := by
    intro k hk yes
    have : 0 < B m := card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,yes⟩⟩
    omega
  have diag : hit m m := by simp [hit]
  have eq : (range (m+1)).filter (hit m) = insert m (range (n-1)) := by
    ext k
    simp only [mem_filter,mem_insert,mem_range]
    constructor
    · rintro ⟨hk,hk'⟩
      by_contra! hbad
      exact long k (mem_Ico.mpr (by omega)) hk'
    · rintro (rfl|hk)
      · exact ⟨by omega,diag⟩
      · exact ⟨by omega,short k hk⟩
  refine ⟨m,le_trans up (min_le_right _ _),?_⟩
  change ((range (m+1)).filter (hit m)).card = n
  rw [eq,card_insert_of_notMem (by simp; omega),card_range]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103670.main := by
  intro h g
  refine ⟨fun n hn => ?_,Asymptotics.IsBigO.of_bound 1 ?_⟩
  · obtain ⟨m,_,hm⟩ := witness h g n hn
    exact ⟨m,hm⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m,hm,e⟩ := witness h g n hn
    have small : a n ≤ n^n := le_trans (Nat.sInf_le (s := {i | f i = n}) e) hm
    simp only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ (a n : ℝ)),
      abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)^n by positivity)]
    exact_mod_cast small

end
end OMA.R_oeis_a103670_R1
