import OMAReductions.R_oeis_a055179_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a055179_R1_H3_R1
open Finset OMA.S_oeis_a055179
open scoped Classical
noncomputable section

/-- At some stage up to b² a previously unwritten leading count
beats every other count by more than Kb, at arbitrarily large K. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ b s y x : ℕ, K ≤ b ∧ s ≤ b^2 ∧ x ∉ stage s ∧
    (stage s).count y = x ∧ ∀ z : ℕ, z ≠ y → (stage s).count z + K*b < x

/-- Uniform growth bound, independent of the ordering of the counts. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ b : ℕ, 1 ≤ b → ∀ n : ℕ, n ≤ 2*b^2 → ∀ z : ℕ,
    (stage (n+1)).count z ≤ (stage n).count z + C*b

lemma distinct (L : List ℕ) : L.eraseDups.Nodup := by
  match L with
  | [] => simp
  | x :: t =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨by simp [List.mem_eraseDups],distinct _⟩
termination_by L.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma once_at {x : ℕ} {L : List ℕ} (h : x ∈ L) :
    L.eraseDups.count x = 1 :=
  le_antisymm (List.nodup_iff_count_le_one.mp (distinct L) x)
    (List.count_pos_iff.mpr (List.mem_eraseDups.mpr h))

lemma pieces (f : ℕ → ℕ) (x : ℕ) (L : List ℕ) :
    (L.flatMap fun y => [y,f y]).count x = L.count x + (L.map f).count x := by
  induction L with
  | nil => simp
  | cons y l ih =>
    rw [List.flatMap_cons,List.count_append,ih]
    simp only [List.map_cons,List.count_cons,List.count_nil]
    omega

lemma write_count (n y : ℕ) (hy : 0 < (stage n).count y) :
    (stage n).count y ∈ stage (n+1) := by
  rw [stage]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨y,List.mem_eraseDups.mpr (List.count_pos_iff.mp hy),by simp⟩

lemma increment (n x : ℕ) :
    (stage (n+1)).count x = (stage n).count x + ((stage n).eraseDups.count x +
      ((stage n).eraseDups.map (fun z => (stage n).count z)).count x) := by
  rw [stage,List.count_append,nextSegment,pieces]

lemma ladder (u : H1) (v : H2) (m : ℕ) (hm : 1 ≤ m) : ∃ n, m ∈ stage n := by
  obtain ⟨C,hC⟩ := v
  let K := (m+1)*(C+1)
  obtain ⟨b,s,y,x,hb,hs,hx,hy,gap⟩ := u K
  have mb : m+1 ≤ b := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos C)) hb
  have xp : 0 < x := by have := gap (y+1) (by omega); omega
  have ym := List.count_pos_iff.mp (show 0 < (stage s).count y by omega)
  have birth : (stage (s+1)).count x = 1 := by
    have unique : ∀ L : List ℕ, (L.map (fun z => (stage s).count z)).count x = L.count y := by
      intro L
      induction L with
      | nil => simp
      | cons z L ih =>
        by_cases zy : z = y
        · simp [zy,hy,ih]
        have ne : (stage s).count z ≠ x := by have := gap z zy; omega
        simp [zy,ne,ih]
    rw [increment,unique,once_at ym,List.count_eq_zero_of_not_mem hx,
      List.count_eq_zero_of_not_mem (by simpa [List.mem_eraseDups] using hx)]
  have upper (z t : ℕ) (ht : t ≤ m) :
      (stage (s+t)).count z ≤ (stage s).count z + t*(C*b) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have time : s+t ≤ 2*b^2 := by nlinarith
      have step := hC b (by omega) (s+t) time z
      rw [← Nat.add_assoc, Nat.succ_mul]
      have := ih (by omega)
      omega
  have leader (t : ℕ) (ht : 1 ≤ t) : x < (stage (s+t)).count y := by
    induction t,ht using Nat.le_induction with
    | base =>
      rw [increment,once_at ym]
      omega
    | succ t ht ih =>
      rw [← Nat.add_assoc,increment]
      omega
  have nohit (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ m) (z : ℕ) :
      (stage (s+t)).count z ≠ x := by
    by_cases zy : z = y
    · subst z; exact (leader t lo).ne'
    have hu := upper z t hi
    have hg := gap z zy
    have le : t*(C*b) ≤ K*b := by
      rw [← Nat.mul_assoc]
      unfold K
      exact Nat.mul_le_mul_right b (Nat.mul_le_mul (by omega) (by omega))
    omega
  have climb (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ m) : (stage (s+t)).count x = t := by
    induction t,lo using Nat.le_induction with
    | base => exact birth
    | succ t ht ih =>
      have eq := ih (by omega)
      have mem := List.count_pos_iff.mp (show 0 < (stage (s+t)).count x by omega)
      have miss : x ∉ (stage (s+t)).eraseDups.map (fun z => (stage (s+t)).count z) := by
        intro h
        obtain ⟨z,_,hz⟩ := List.mem_map.mp h
        exact nohit t ht (by omega) z hz
      rw [← Nat.add_assoc,increment,once_at mem,List.count_eq_zero_of_not_mem miss,eq]
  have eq := climb m hm le_rfl
  have h := write_count (s+m) x (by omega)
  rw [eq] at h
  exact ⟨_,h⟩

lemma prefix_labels {i n : ℕ} (le : i ≤ n) :
    ∃ t, (stage n).eraseDups = (stage i).eraseDups ++ t := by
  induction n,le using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ n _ ih =>
    obtain ⟨t,h⟩ := ih
    rw [stage,List.eraseDups_append,h,List.append_assoc]
    exact ⟨_,rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a055179_R1.H3 := by
  intro u v m hm
  obtain ⟨n,mem⟩ := ladder u v m hm
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_eraseDups.mpr mem)
  let S := {k : ℕ | i < (stage k).eraseDups.length}
  have minle : sInf S ≤ n := Nat.sInf_le hi
  have lt : i < (stage (sInf S)).eraseDups.length := Nat.sInf_mem (show S.Nonempty from ⟨n,hi⟩)
  obtain ⟨t,h⟩ := prefix_labels minle
  refine ⟨i+1,Set.mem_Ici.mpr (by omega),?_⟩
  change (stage (sInf S)).eraseDups.getD i 0 = m
  have big := (List.getD_eq_getElem _ 0 hi).trans he
  rw [h] at big
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt] using big

end
end OMA.R_oeis_a055179_R1_H3_R1
