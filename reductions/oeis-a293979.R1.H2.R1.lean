import OMAReductions.R_oeis_a293979_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a293979_R1_H2_R1
open Finset OMA.S_oeis_a293979
open scoped Classical
noncomputable section

def H1 : Prop := ∃ B : ℕ, ∀ x : ℕ, B ≤ x → x % 2 ≠ 0 →
  (nextPrime x + nextPrime (nextPrime x) + nextPrime (nextPrime (nextPrime x))) *
    (Nat.log 2 x + 1)^2 ≤ 3*x*(Nat.log 2 x + 1)^2 + x

def H2 : Prop := ∃ C : ℕ, ∀ m : ℕ, C ≤ m → ∃ t : ℕ,
  let v := fun j => primeLatz^[j] m
  let L := fun j => (Nat.log 2 (v j) + 1)^2
  (∏ j ∈ range t, if v j % 2 = 0 then 1 else 4 * L j + 1) <
    ∏ j ∈ range t, if v j % 2 = 0 then 2 else L j

private theorem escape (f : ℕ → ℕ) (a : ℕ)
    (bad : ¬ ∃ B, ∀ j : ℕ, f^[j] a ≤ B) (B : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, B ≤ f^[j] a := by
  have unique (i j : ℕ) (lt : i < j) (e : f^[i] a = f^[j] a) : False := by
    apply bad
    refine ⟨(range j).sup (fun t => f^[t] a), ?_⟩
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < j
      · exact le_sup (f := fun k => f^[k] a) (mem_range.mpr ht)
      have smaller := ih (t-j+i) (by omega)
      rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at smaller
      exact smaller
  induction B with
  | zero => exact ⟨0,fun j _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases occurs : ∃ i, f^[i] a = B
    · obtain ⟨i,hi⟩ := occurs
      refine ⟨N+i+1, fun j hj => ?_⟩
      have := hN j (by omega)
      by_contra! h
      exact unique i j (by omega) (by omega)
    · refine ⟨N,fun j hj => ?_⟩
      have := hN j hj
      by_contra! h
      exact occurs ⟨j,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a293979_R1.H2 := by
  rintro ⟨B,gaps⟩ ⟨C,contract⟩ n _
  by_contra bad
  obtain ⟨N,hN⟩ := escape primeLatz n bad (B+C+1)
  have ex : ∃ y : ℕ, ∃ j ≥ N, primeLatz^[j] n = y := ⟨_,N,le_rfl,rfl⟩
  let m := Nat.find ex
  obtain ⟨i,hi,eq⟩ := Nat.find_spec ex
  change primeLatz^[i] n = m at eq
  have hm : B+C+1 ≤ m := eq ▸ hN i hi
  let v := fun j => primeLatz^[j] m
  have low (j : ℕ) : m ≤ v j := by
    apply Nat.find_min' ex
    refine ⟨j+i,by omega,?_⟩
    rw [Function.iterate_add_apply, eq]
  let L := fun j => (Nat.log 2 (v j) + 1)^2
  let u := fun j => if v j % 2 = 0 then 1 else 4 * L j + 1
  let d := fun j => if v j % 2 = 0 then 2 else L j
  have step (j : ℕ) : v (j+1) * d j ≤ v j * u j := by
    have ev : v (j+1) = primeLatz (v j) := Function.iterate_succ_apply' _ _ _
    rw [ev]
    by_cases he : v j % 2 = 0
    · simp only [u,d,primeLatz,if_pos he,mul_one]
      omega
    · have hg := gaps (v j) (by have := low j; omega) he
      simp only [u,d,L,primeLatz,if_neg he]
      linarith only [hg]
  have bound (t : ℕ) :
      v t * (∏ j ∈ range t, d j) ≤ m * (∏ j ∈ range t, u j) := by
    induction t with
    | zero => simp [v]
    | succ t ih =>
      rw [prod_range_succ,prod_range_succ]
      calc
        _ = v (t+1) * d t * (∏ j ∈ range t, d j) := by ring
        _ ≤ v t * u t * (∏ j ∈ range t, d j) := Nat.mul_le_mul_right _ (step t)
        _ = v t * (∏ j ∈ range t, d j) * u t := by ring
        _ ≤ m * (∏ j ∈ range t, u j) * u t := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  obtain ⟨t,ht⟩ := contract m (by omega)
  change (∏ j ∈ range t, u j) < ∏ j ∈ range t, d j at ht
  exact (Nat.mul_lt_mul_of_pos_left ht (by omega : 0 < m)).not_ge
    ((Nat.mul_le_mul_right _ (low t)).trans (bound t))

end
end OMA.R_oeis_a293979_R1_H2_R1
