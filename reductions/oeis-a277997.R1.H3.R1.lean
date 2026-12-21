import OMAReductions.R_oeis_a277997_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a277997_R1_H3_R1
open Finset OMA.S_oeis_a277997
open scoped Classical
noncomputable section

/-- For each nonprime there are late heads from which the backward
distance is a prime that has not been used as a gap. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ¬m.Prime → ∀ B : ℕ, ∃ n ≥ B,
    let x := (terms n).headD 0
    m < x ∧ (x-m).Prime ∧ x-m ∉ diffs (terms n)

/-- For each prime there is a large ascent for which the shorter forward
jump lands on a fresh nonprime. No condition on the history of gaps. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ,
    let x := (terms n).headD 0
    x+p < OMA.S_oeis_a277997.next (terms n) ∧ ¬(x+p).Prime ∧ x+p ∉ terms n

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
  rw [terms,List.reverse_cons,Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
  cases n with
  | zero => rfl
  | succ n =>
    have eq : n+1 = (terms n).reverse.length := by rw [List.length_reverse,len]
    rw [terms,List.reverse_cons]
    simp [len]

lemma from_val (n m : ℕ) (h : m ∈ terms n) : ∃ i, termsAndDiffs i = m := by
  induction n with
  | zero =>
    simp [terms] at h
    exact ⟨Sum.inl 0,(head_eq 0).trans (by simp [terms,h])⟩
  | succ n ih =>
    rw [terms] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨Sum.inl (n+1),(head_eq (n+1)).trans rfl⟩
    exact ih h

lemma from_gap (n m : ℕ) (h : m ∈ diffs (terms n)) : ∃ i, termsAndDiffs i = m := by
  induction n with
  | zero => simp [terms,OMA.S_oeis_a277997.diffs] at h
  | succ n ih =>
    have split : diffs (terms (n+1)) =
        absDiff (a (n+2)) (a (n+1)) :: diffs (terms n) := by
      rw [head_eq (n+1),head_eq n,terms]
      cases n <;> rfl
    rw [split] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨Sum.inr n,rfl⟩
    exact ih h

theorem main : H1 → H2 → OMA.R_oeis_a277997_R1.H3 := by
  intro back front m hm
  change 1 ≤ m at hm
  suffices ∃ i, termsAndDiffs i = m by
    obtain ⟨i,h⟩ := this
    exact ⟨i,Set.mem_univ _,h⟩
  by_cases pr : m.Prime
  · obtain ⟨n,lt,np,unused⟩ := front m pr
    apply from_gap n
    by_contra miss
    let x := (terms n).headD 0
    have d : absDiff (x+m) x = m := by unfold absDiff; omega
    apply lt.not_ge
    exact Nat.sInf_le (s := {c : ℕ | 0 < c ∧ ¬ c.Prime ∧ c ∉ terms n ∧
        (absDiff c x).Prime ∧ absDiff c x ∉ diffs (terms n)})
      (show x+m ∈ _ from ⟨by omega,np,unused,by rwa [d],by rwa [d]⟩)
  obtain ⟨N,hN⟩ := stabilize terms grows m
  obtain ⟨n,hn,lt,prime,free⟩ := back m hm pr N
  apply from_val n
  by_contra miss
  let x := (terms n).headD 0
  let S := {c : ℕ | 0 < c ∧ ¬ c.Prime ∧ c ∉ terms n ∧
    (absDiff c x).Prime ∧ absDiff c x ∉ diffs (terms n)}
  have d : absDiff m x = x-m := by change m < x at lt; unfold absDiff; omega
  have elig : m ∈ S := ⟨hm,pr,miss,by rw [d]; exact prime,by rw [d]; exact free⟩
  have fresh : sInf S ∈ S := Nat.sInf_mem ⟨_,elig⟩
  have mem : sInf S ∈ terms (n+1) := by rw [terms]; exact List.mem_cons_self
  exact fresh.2.2.1 (grows _ _ hn (hN _ (Nat.sInf_le elig) _ mem))

end
end OMA.R_oeis_a277997_R1_H3_R1
