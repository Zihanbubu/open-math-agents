import OMAReductions.R_oeis_a132075_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a132075_R1_H2_R1
open Finset OMA.S_oeis_a132075
open scoped Classical
noncomputable section

private def unused (n : ℕ) (r : List ℕ) (i : ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m < n ∧ m ∉ r.take (i+1)

private theorem stepFree (n : ℕ) (r : List ℕ) (i m : ℕ) (h : i+1 < r.length) :
    unused n r (i+1) m ↔ unused n r i m ∧ m ≠ r.getD (i+1) 0 := by
  rw [List.getD_eq_getElem _ 0 h]
  unfold unused
  rw [List.take_succ_eq_append_getElem h]
  simp only [List.mem_append,List.mem_singleton]
  tauto

private theorem sameTail {n k : ℕ} {r s : List ℕ} (hr : IsRow n r) (hs : IsRow k s)
    (i j : ℕ) (hi : i < r.length) (hj : j < s.length)
    (cur : r.getD i 0 = s.getD j 0)
    (pool : ∀ m, unused n r i m ↔ unused k s j m) :
    r.drop (i+1) = s.drop (j+1) := by
  have e : ∀ m, Eligible n r i m ↔ Eligible k s j m := by
    intro m
    have p := pool m
    unfold unused at p
    unfold Eligible
    rw [cur]
    tauto
  by_cases a : i+1 < r.length
  · have b : j+1 < s.length := by
      by_contra! t
      have z := (e _).mp (hr.2.2.1 i a).1
      rw [show j = s.length-1 by omega] at z
      exact hs.2.2.2 _ z
    have eq : {m | Eligible n r i m} = {m | Eligible k s j m} := Set.ext e
    have f := hr.2.2.1 i a
    rw [eq] at f
    have g := f.unique (hs.2.2.1 j b)
    have next : ∀ m, unused n r (i+1) m ↔ unused k s (j+1) m := by
      intro m
      rw [stepFree _ _ _ _ a, stepFree _ _ _ _ b, pool m, g]
    have t := sameTail hr hs (i+1) (j+1) a b g next
    rw [List.getD_eq_getElem _ 0 a, List.getD_eq_getElem _ 0 b] at g
    rw [List.drop_eq_getElem_cons a,List.drop_eq_getElem_cons b,t,g]
  · have t : s.length ≤ j+1 := by
      by_contra! b
      have z := (e _).mpr (hs.2.2.1 j b).1
      rw [show i = r.length-1 by omega] at z
      exact hr.2.2.2 _ z
    rw [List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le t]
termination_by r.length - i

def H1 : Prop :=
  ∀ m B : ℕ, 0 < m → ∃ n r, B ≤ n ∧ IsRow n r ∧ m ∈ r

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ B c : ℕ, ∃ U : Finset ℕ, m ∈ U ∧
    ∀ n ≥ B, ∀ r, IsRow n r → ∃ i, i < r.length ∧ r.getD i 0 = c ∧
      ∀ x, unused n r i x ↔ x ∈ U

theorem main : H1 → H2 → OMA.R_oeis_a132075_R1.H2 := by
  intro cover meet m hm
  obtain ⟨B,c,U,mu,hit⟩ := meet m hm
  obtain ⟨n,r,b,hr,mr⟩ := cover m B hm
  obtain ⟨i,hi,ei,ui⟩ := hit n b r hr
  have tail : m ∈ (r.drop (i+1)).reverse := by
    have step : m ∈ r.take (i+1) ++ r.drop (i+1) := by simpa using mr
    exact List.mem_reverse.mpr ((List.mem_append.mp step).resolve_left ((ui m).mpr mu).2.2)
  obtain ⟨t,ht,get⟩ := List.mem_iff_getElem.mp tail
  refine ⟨t,B,?_⟩
  intro k hk s hs
  obtain ⟨j,hj,ej,uj⟩ := hit k hk s hs
  have eq := sameTail hr hs i j hi hj (ei.trans ej.symm)
    (fun x => (ui x).trans (uj x).symm)
  have g : (r.drop (i+1)).reverse.getD t 0 = m := by
    rw [List.getD_eq_getElem _ 0 ht,get]
  rw [eq] at g ht
  constructor
  · rw [List.length_reverse,List.length_drop] at ht
    omega
  · have v := congrArg List.reverse (List.take_append_drop (j+1) s)
    rw [List.reverse_append] at v
    rw [← v,List.getD_append _ _ _ _ ht,g]

end
end OMA.R_oeis_a132075_R1_H2_R1
