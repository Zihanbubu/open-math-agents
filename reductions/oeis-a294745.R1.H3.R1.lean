import OMAReductions.R_oeis_a294745_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a294745_R1_H3_R1
open Finset OMA.S_oeis_a294745
open scoped Classical
noncomputable section

/-- Translated triangular hits on the upper part of the orbit.
No restriction is imposed on the use of a difference. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ n ≥ N, 3*n^2 ≤ 4*(terms n).headD 0 ∧
    IsTri (Nat.dist m ((terms n).headD 0))

/-- The upper part of the orbit clears all previously used differences
by a margin tending to infinity. No triangular test is involved. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, 3*n^2 ≤ 4*(terms n).headD 0 →
    ∀ d ∈ diffs (terms n), d+B < (terms n).headD 0

lemma stabilize (L : ℕ → List ℕ) (mono : ∀ i j, i ≤ j → L i ⊆ L j) (B : ℕ) :
    ∃ N, ∀ x ≤ B, ∀ k, x ∈ L k → x ∈ L N := by
  induction B with
  | zero =>
    by_cases e : ∃ n, 0 ∈ L n
    · obtain ⟨n,hn⟩ := e
      exact ⟨n,fun x hx k _ => by simpa [show x = 0 by omega] using hn⟩
    refine ⟨0,fun x hx k hk => ?_⟩
    have : x = 0 := by omega
    subst x
    exact (e ⟨k,hk⟩).elim
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases e : ∃ n, B+1 ∈ L n
    · obtain ⟨n,hn⟩ := e
      refine ⟨max n N,fun x hx k hk => ?_⟩
      rcases hx.eq_or_lt with he|hlt
      · subst x
        exact mono _ _ (le_max_left n N) hn
      · exact mono _ _ (le_max_right n N) (hN x (by omega) k hk)
    refine ⟨N,fun x hx k hk => hN x ?_ k hk⟩
    by_contra! gt
    have : x = B+1 := by omega
    subst x
    exact e ⟨k,hk⟩

lemma grows (i j : ℕ) (h : i ≤ j) : terms i ⊆ terms j := by
  induction j,h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ j _ ih =>
    rw [terms]
    exact fun _ ht => List.mem_cons_of_mem _ (ih ht)

lemma head_eq (n : ℕ) : a (n+1) = (terms n).headD 0 := by
  have len : ∀ j, (terms j).length = j+1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [terms,ih]
  have lt : n < (terms n).reverse.length := by simp [len]
  unfold a
  rw [if_neg (Nat.succ_ne_zero n),terms,List.reverse_cons,Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
  cases n with
  | zero => rfl
  | succ n =>
    have eq : n+1 = (terms n).reverse.length := by rw [List.length_reverse,len]
    rw [terms,List.reverse_cons]
    simp [len]

lemma from_val (n m : ℕ) (h : m ∈ terms n) : ∃ i, 1 ≤ i ∧ a i = m := by
  induction n with
  | zero =>
    simp [terms] at h
    exact ⟨1,le_rfl,(head_eq 0).trans (by simp [terms,h])⟩
  | succ n ih =>
    rw [terms] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨n+2,by omega,(head_eq (n+1)).trans rfl⟩
    exact ih h

theorem main : H1 → H2 → OMA.R_oeis_a294745_R1.H3 := by
  intro u v m hm
  change 1 ≤ m at hm
  obtain ⟨N,hN⟩ := stabilize terms grows m
  obtain ⟨M,hM⟩ := v m
  obtain ⟨n,hn,hi,tri⟩ := u m hm (max M N)
  suffices m ∈ terms n from from_val n m this
  by_contra miss
  have fresh : Nat.dist m ((terms n).headD 0) ∉ diffs (terms n) := by
    intro h
    have := hM n (by omega) hi _ h
    unfold Nat.dist at this
    omega
  let S := {x : ℕ | 0 < x ∧ x ∉ terms n ∧ IsTri (Nat.dist x ((terms n).headD 0)) ∧
    Nat.dist x ((terms n).headD 0) ∉ diffs (terms n)}
  have mem : m ∈ S := ⟨hm,miss,tri,fresh⟩
  have old := hN (sInf S) (Nat.sInf_le mem) (n+1) (by rw [terms]; exact List.mem_cons_self)
  exact (Nat.sInf_mem (show S.Nonempty from ⟨m,mem⟩)).2.1 (grows N n (by omega) old)

end
end OMA.R_oeis_a294745_R1_H3_R1
