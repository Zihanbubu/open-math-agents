import OMAStatements.S_oeis_a332603
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a332603_R1
open Finset OMA.S_oeis_a332603
open scoped Classical
noncomputable section

open Filter

/-- A supply of locally valid insertions, testing squares up to period 16. -/
def H1 : Prop :=
  ∀ n w, run n = some w →
    let C := (List.range (w.length + 1 - w.length/5)).flatMap fun k =>
      [1, 2, 3].map fun c => w.take (w.length - k) ++ [c] ++ w.drop (w.length - k)
    w.length/25 < (C.filter fun v => decide
      (∀ i < v.length, ∀ m < v.length, 0 < m → m ≤ 16 → i+2*m ≤ v.length →
        (v.drop i).take m ≠ (v.drop (i+m)).take m)).length

/-- Long square obstruction budget among insertions with no doubled letter.
Periods 2 through 16 are not tested here. -/
def H2 : Prop :=
  ∀ n w, run n = some w →
    let C := (List.range (w.length + 1 - w.length/5)).flatMap fun k =>
      [1, 2, 3].map fun c => w.take (w.length - k) ++ [c] ++ w.drop (w.length - k)
    (C.filter fun v => decide
      ((∀ i < v.length, i+2 ≤ v.length →
        (v.drop i).take 1 ≠ (v.drop (i+1)).take 1) ∧
       ∃ i < v.length, ∃ m < v.length, 16 < m ∧ i+2*m ≤ v.length ∧
        (v.drop i).take m = (v.drop (i+m)).take m)).length ≤ w.length/25

lemma compare_counts {α : Type} (p q : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x → q x) : (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have t := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have a := h x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp_all
    omega

lemma advance (u : H1) (v : H2) {n : ℕ} {w : List ℕ} (hw : run n = some w) :
    ∃ z, run (n+1) = some z ∧ z.length = w.length + 1 ∧
      ∀ i < w.length/5, z[i]? = w[i]? := by
  let K := w.length+1-w.length/5
  let F := fun k => [1,2,3].map fun c => w.take (w.length-k) ++ [c] ++ w.drop (w.length-k)
  let C := (List.range K).flatMap F
  let p := fun z => decide (SqFree z)
  have go : C.find? p ≠ none := by
    intro bad
    have out := List.find?_eq_none.mp bad
    have h := lt_of_le_of_lt (v n w hw) (u n w hw)
    apply (not_le_of_gt h)
    apply compare_counts
    intro z hz hp
    have hn : ¬ SqFree z := fun a => out z hz (decide_eq_true a)
    rw [decide_eq_true_eq] at hp ⊢
    refine ⟨fun i hi hi2 => hp i hi 1 (by omega) (by decide) (by decide) hi2,?_⟩
    unfold SqFree at hn
    push Not at hn
    obtain ⟨i,hi,m,hm,hm0,hb,he⟩ := hn
    have large : 16 < m := by
      by_contra! le
      exact hp i hi m hm hm0 le hb he
    exact ⟨i,hi,m,hm,large,hb,he⟩
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp go
  refine ⟨z,?_,?_⟩
  · rw [run,hw]
    change ((List.range (w.length+1)).flatMap F).find? p = some z
    have e : w.length+1 = K + w.length/5 := by unfold K; omega
    rw [e,List.range_add,List.flatMap_append,List.find?_append,hz]
    rfl
  obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hz)
  have bound : k < w.length+1-w.length/5 := List.mem_range.mp hk
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  constructor
  · simp only [List.length_append,List.length_take,List.length_drop,List.length_cons,
      List.length_nil]
    omega
  · intro i hi
    have lt : i < (w.take (w.length-k)).length := by rw [List.length_take]; omega
    rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_left lt,List.getElem?_take]
    simp [show i < w.length-k by omega]

lemma live (u : H1) (v : H2) (n : ℕ) :
    ∃ w, run n = some w ∧ w.length = n+1 := by
  induction n with
  | zero => exact ⟨[1],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,l⟩ := ih
    obtain ⟨z,hz,lt,_⟩ := advance u v hw
    exact ⟨z,hz,by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332603.main := by
  intro u v
  constructor
  · intro n _
    obtain ⟨w,h,_⟩ := live u v (n-1)
    simp [a,h]
  have conv (i : ℕ) : ∃ x : ℕ, ∀ᶠ n in atTop,
      (a n).bind (fun l => l[i]?) = some x := by
    let N := 5*(i+1)
    obtain ⟨w,hw,l⟩ := live u v N
    have lt : i < w.length := by unfold N at l; omega
    refine ⟨w[i],?_⟩
    have stable (k : ℕ) (hk : N ≤ k) :
        (run k).bind (fun l => l[i]?) = some w[i] := by
      induction k,hk using Nat.le_induction with
      | base => simp [hw,lt]
      | succ k hk ih =>
        obtain ⟨t,ht,len⟩ := live u v k
        obtain ⟨z,hz,_,same⟩ := advance u v ht
        rw [ht] at ih
        rw [hz]
        exact (same i (by unfold N at hk; omega)).trans ih
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    exact stable (n-1) (by omega)
  choose x hx using conv
  exact ⟨x,hx⟩

end
end OMA.R_oeis_a332603_R1
