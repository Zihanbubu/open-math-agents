import OMAReductions.R_oeis_a261671_R3
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a261671_R3_H1_R1
open Finset OMA.S_oeis_a261671
open scoped Classical
noncomputable section

/- Two-sided descent. The forward sieve also occurs in oeis-a261671.R1.
   Here we additionally pull back through two short branches and allow
   asynchronous intersections, using recurrence of the three marked points. -/

def H1 : Prop :=
  ∀ d : ℕ, d % 32 ∈ ({1, 9, 17} : Finset ℕ) →
    d % 64 ≠ 17 → d % 64 ≠ 41 → d % 256 ≠ 137 → d % 256 ≠ 225 → d % 256 ≠ 241 → d % 3 = 2 →
    ∃ x i j : ℕ, Odd x ∧ x < d ∧ f^[i] d = f^[j] x

def H2 : Prop :=
  ∀ d : ℕ, d % 32 ∈ ({1, 9, 17} : Finset ℕ) →
    d % 64 ≠ 17 → d % 64 ≠ 41 → d % 256 ≠ 137 → d % 256 ≠ 225 → d % 256 ≠ 241 → d % 9 ∈ ({3, 6} : Finset ℕ) →
    d ≠ 33 → ∃ x i j : ℕ, Odd x ∧ x < d ∧ f^[i] d = f^[j] x

lemma shift_one (x : ℕ)
    (h : ∃ k : ℕ, f^[k] x ∈ ({1, 9, 33} : Finset ℕ)) :
    ∃ k : ℕ, f^[k] (f x) ∈ ({1, 9, 33} : Finset ℕ) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
  | zero =>
    simp only [Function.iterate_zero_apply, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨4, by decide +kernel⟩
    · exact ⟨17, by decide +kernel⟩

lemma shift_many (x j : ℕ)
    (h : ∃ k : ℕ, f^[k] x ∈ ({1, 9, 33} : Finset ℕ)) :
    ∃ k : ℕ, f^[k] (f^[j] x) ∈ ({1, 9, 33} : Finset ℕ) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact shift_one _ ih

set_option maxHeartbeats 2100000 in
lemma sieve (d : ℕ) (hd : Odd d) (h : d ∉ ({1,9,33} : Finset ℕ))
    (ha : H1) (hb : H2) :
    ∃ x i j : ℕ, Odd x ∧ x < d ∧ f^[i] d = f^[j] x := by
  simp only [mem_insert, mem_singleton] at h
  rw [Nat.odd_iff] at hd
  by_cases h3 : d % 4 = 3
  · refine ⟨(d-1)/2, 1, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp [f, show d % 4 ≠ 1 by omega]
  by_cases h5 : d % 8 = 5
  · refine ⟨(3*d-3)/4, 3, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, f]
    split_ifs <;> omega
  by_cases h25 : d % 32 = 25
  · obtain ⟨z,rfl⟩ : ∃ z : ℕ, d = 32*z+25 := ⟨d/32, by omega⟩
    refine ⟨18*z+13, 6, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [show f (32*z+25) = 96*z+75 by unfold f; split <;> omega]
    rw [show f (96*z+75) = 48*z+37 by unfold f; split <;> omega]
    rw [show f (48*z+37) = 144*z+111 by unfold f; split <;> omega]
    rw [show f (144*z+111) = 72*z+55 by unfold f; split <;> omega]
    rw [show f (72*z+55) = 36*z+27 by unfold f; split <;> omega]
    rw [show f (36*z+27) = 18*z+13 by unfold f; split <;> omega]
  have r : d % 32 ∈ ({1, 9, 17} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  by_cases e17 : d % 64 = 17
  · obtain ⟨z,rfl⟩ : ∃ z : ℕ, d = 64*z+17 := ⟨d/64, by omega⟩
    refine ⟨54*z+13, 8, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [show f (64*z+17) = 192*z+51 by unfold f; split <;> omega]
    rw [show f (192*z+51) = 96*z+25 by unfold f; split <;> omega]
    rw [show f (96*z+25) = 288*z+75 by unfold f; split <;> omega]
    rw [show f (288*z+75) = 144*z+37 by unfold f; split <;> omega]
    rw [show f (144*z+37) = 432*z+111 by unfold f; split <;> omega]
    rw [show f (432*z+111) = 216*z+55 by unfold f; split <;> omega]
    rw [show f (216*z+55) = 108*z+27 by unfold f; split <;> omega]
    rw [show f (108*z+27) = 54*z+13 by unfold f; split <;> omega]
  by_cases e41 : d % 64 = 41
  · obtain ⟨z,rfl⟩ : ∃ z : ℕ, d = 64*z+41 := ⟨d/64, by omega⟩
    refine ⟨54*z+33, 8, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [show f (64*z+41) = 192*z+123 by unfold f; split <;> omega]
    rw [show f (192*z+123) = 96*z+61 by unfold f; split <;> omega]
    rw [show f (96*z+61) = 288*z+183 by unfold f; split <;> omega]
    rw [show f (288*z+183) = 144*z+91 by unfold f; split <;> omega]
    rw [show f (144*z+91) = 72*z+45 by unfold f; split <;> omega]
    rw [show f (72*z+45) = 216*z+135 by unfold f; split <;> omega]
    rw [show f (216*z+135) = 108*z+67 by unfold f; split <;> omega]
    rw [show f (108*z+67) = 54*z+33 by unfold f; split <;> omega]
  by_cases e137 : d % 256 = 137
  · obtain ⟨z,rfl⟩ : ∃ z : ℕ, d = 256*z+137 := ⟨d/256, by omega⟩
    refine ⟨162*z+85, 11, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [show f (256*z+137) = 768*z+411 by unfold f; split <;> omega]
    rw [show f (768*z+411) = 384*z+205 by unfold f; split <;> omega]
    rw [show f (384*z+205) = 1152*z+615 by unfold f; split <;> omega]
    rw [show f (1152*z+615) = 576*z+307 by unfold f; split <;> omega]
    rw [show f (576*z+307) = 288*z+153 by unfold f; split <;> omega]
    rw [show f (288*z+153) = 864*z+459 by unfold f; split <;> omega]
    rw [show f (864*z+459) = 432*z+229 by unfold f; split <;> omega]
    rw [show f (432*z+229) = 1296*z+687 by unfold f; split <;> omega]
    rw [show f (1296*z+687) = 648*z+343 by unfold f; split <;> omega]
    rw [show f (648*z+343) = 324*z+171 by unfold f; split <;> omega]
    rw [show f (324*z+171) = 162*z+85 by unfold f; split <;> omega]
  by_cases e225 : d % 256 = 225
  · obtain ⟨z,rfl⟩ : ∃ z : ℕ, d = 256*z+225 := ⟨d/256, by omega⟩
    refine ⟨162*z+141, 11, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [show f (256*z+225) = 768*z+675 by unfold f; split <;> omega]
    rw [show f (768*z+675) = 384*z+337 by unfold f; split <;> omega]
    rw [show f (384*z+337) = 1152*z+1011 by unfold f; split <;> omega]
    rw [show f (1152*z+1011) = 576*z+505 by unfold f; split <;> omega]
    rw [show f (576*z+505) = 1728*z+1515 by unfold f; split <;> omega]
    rw [show f (1728*z+1515) = 864*z+757 by unfold f; split <;> omega]
    rw [show f (864*z+757) = 2592*z+2271 by unfold f; split <;> omega]
    rw [show f (2592*z+2271) = 1296*z+1135 by unfold f; split <;> omega]
    rw [show f (1296*z+1135) = 648*z+567 by unfold f; split <;> omega]
    rw [show f (648*z+567) = 324*z+283 by unfold f; split <;> omega]
    rw [show f (324*z+283) = 162*z+141 by unfold f; split <;> omega]
  by_cases e241 : d % 256 = 241
  · obtain ⟨z,rfl⟩ : ∃ z : ℕ, d = 256*z+241 := ⟨d/256, by omega⟩
    refine ⟨162*z+151, 11, 0, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [show f (256*z+241) = 768*z+723 by unfold f; split <;> omega]
    rw [show f (768*z+723) = 384*z+361 by unfold f; split <;> omega]
    rw [show f (384*z+361) = 1152*z+1083 by unfold f; split <;> omega]
    rw [show f (1152*z+1083) = 576*z+541 by unfold f; split <;> omega]
    rw [show f (576*z+541) = 1728*z+1623 by unfold f; split <;> omega]
    rw [show f (1728*z+1623) = 864*z+811 by unfold f; split <;> omega]
    rw [show f (864*z+811) = 432*z+405 by unfold f; split <;> omega]
    rw [show f (432*z+405) = 1296*z+1215 by unfold f; split <;> omega]
    rw [show f (1296*z+1215) = 648*z+607 by unfold f; split <;> omega]
    rw [show f (648*z+607) = 324*z+303 by unfold f; split <;> omega]
    rw [show f (324*z+303) = 162*z+151 by unfold f; split <;> omega]
  by_cases h1 : d % 3 = 1
  · refine ⟨(2*d+1)/3, 0, 2, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, f]
    split_ifs <;> omega
  by_cases h9 : d % 9 = 0
  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, d = 18*z + 9 := ⟨d/18, by omega⟩
    refine ⟨16*z+9, 0, 5, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [show f (16*z+9) = 48*z+27 by unfold f; split <;> omega]
    rw [show f (48*z+27) = 24*z+13 by unfold f; split <;> omega]
    rw [show f (24*z+13) = 72*z+39 by unfold f; split <;> omega]
    rw [show f (72*z+39) = 36*z+19 by unfold f; split <;> omega]
    rw [show f (36*z+19) = 18*z+9 by unfold f; split <;> omega]
  by_cases hh : d % 3 = 2
  · exact ha d r e17 e41 e137 e225 e241 hh
  exact hb d r e17 e41 e137 e225 e241 (by simp only [mem_insert, mem_singleton]; omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a261671_R3.H1 := by
  intro ha hb d hd _
  suffices ∀ n : ℕ, Odd n → ∃ k : ℕ, f^[k] n ∈ ({1,9,33} : Finset ℕ) from this d hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hit : n ∈ ({1,9,33} : Finset ℕ)
    · exact ⟨0, hit⟩
    obtain ⟨x,i,j,hx,lt,eq⟩ := sieve n hn hit ha hb
    obtain ⟨k,hk⟩ := shift_many x j (ih x lt hx)
    exact ⟨k+i, by rw [Function.iterate_add_apply, eq]; exact hk⟩

end
end OMA.R_oeis_a261671_R3_H1_R1
