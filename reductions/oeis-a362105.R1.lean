import OMAStatements.S_oeis_a362105
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a362105_R1
open Finset OMA.S_oeis_a362105
open scoped Classical
noncomputable section

/-- A single dyadic family recurs at the upward steps. -/
def H1 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ C : ℕ, ∃ N : ℕ,
    C < ((range N).filter (fun i => ¬ Even (st i).1 ∧
      ∃ k : ℕ, (st i).1 + Nat.nth Nat.Prime (st i).2 = 2^k*d)).card

/-- A second moment inequality allowing a finite error depending on the cutoff.
The positive multipliers are fixed before choosing the length N. -/
def H2 : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ scale : ℕ → ℕ, (∀ j ∈ Icc 1 B, 0 < scale j) ∧
    ∃ C : ℕ, ∀ N : ℕ,
    let w := fun j : ℕ => scale j * ((range N).filter (fun i => ¬ Even (st i).1 ∧
      ∃ k : ℕ, (st i).1 + Nat.nth Nat.Prime (st i).2 = 2^k*j)).card
    (B-1) * (∑ j ∈ Icc 1 B, (w j)^2) + (∑ j ∈ Icc 1 B, w j) ≤
      (∑ j ∈ Icc 1 B, w j)^2 + C

lemma descend (m k i : ℕ) (hi : (st i).1 = 2^k*m) :
    (st (i+k)).1 = m := by
  induction k generalizing i with
  | zero => simpa using hi
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hi
    have he : Even (st i).1 := by rw [hi]; exact even_two_mul _
    rw [show i + (k+1) = i+1+k by omega]
    apply ih
    rw [st, if_pos he]
    change (st i).1 / 2 = _
    rw [hi, Nat.mul_div_cancel_left _ (by decide)]

lemma boundIfZero (B m : ℕ) (hm : m ∈ Icc 1 B) (w : ℕ → ℕ) (hz : w m = 0) :
    (∑ j ∈ Icc 1 B, w j)^2 ≤ (B-1) * (∑ j ∈ Icc 1 B, (w j)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Icc 1 B).erase m) (f := w)
  have a₁ := sum_erase_add (Icc 1 B) w hm
  have a₂ := sum_erase_add (Icc 1 B) (fun j => (w j)^2) hm
  simp only [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at a₁ a₂
  rw [a₁,a₂,card_erase_of_mem hm] at h
  simpa using h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362105.main := by
  rintro ⟨d,hd,recurs⟩ moment m hm
  by_contra miss
  let B := max m d
  have hm' : m ∈ Icc 1 B := mem_Icc.mpr ⟨hm,le_max_left _ _⟩
  have hd' : d ∈ Icc 1 B := mem_Icc.mpr ⟨hd,le_max_right _ _⟩
  obtain ⟨scale,pos,C,hC⟩ := moment B (hm.trans (le_max_left _ _))
  obtain ⟨N,hN⟩ := recurs C
  let S := fun j : ℕ => (range N).filter (fun i => ¬ Even (st i).1 ∧
      ∃ k : ℕ, (st i).1 + Nat.nth Nat.Prime (st i).2 = 2^k*j)
  let w := fun j : ℕ => scale j * (S j).card
  have hz : w m = 0 := by
    have empty : S m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,he,k,hk⟩ := mem_filter.mp hi
      have hp : (st (i+1)).1 = 2^k*m := by rw [st,if_neg he]; exact hk
      apply miss
      refine ⟨i+1+k+1,by omega,?_⟩
      rw [a,Nat.add_sub_cancel]
      exact descend m k (i+1) hp
    simp [w,empty]
  have htotal : C < ∑ j ∈ Icc 1 B, w j := by
    have low : (S d).card ≤ w d := Nat.le_mul_of_pos_left _ (pos d hd')
    exact (lt_of_lt_of_le hN low).trans_le
      (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hd')
  have hsmall := boundIfZero B m hm' w hz
  have hbig : (B-1) * (∑ j ∈ Icc 1 B, (w j)^2) + (∑ j ∈ Icc 1 B, w j) ≤
      (∑ j ∈ Icc 1 B, w j)^2 + C := hC N
  omega

end
end OMA.R_oeis_a362105_R1
