import OMAReductions.R_oeis_a365453_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a365453_R1_H3_R1
open Finset OMA.S_oeis_a365453
open scoped Classical
noncomputable section

/-- Two local gcd tests at arbitrarily late sites with no incoming forward link.
The test does not ask what value is chosen at the site. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ∀ B : ℕ, ∃ n : ℕ, B < n ∧ m < n ∧
    (∀ i, 2 < i → i < n → i + a i ≠ n) ∧
    1 < Nat.gcd m (a (n-1)) ∧ 1 < Nat.gcd m (a (n-m))

/-- A greedy-independent finite continuation problem. -/
def H2 : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℕ), 2 ≤ N →
    (∀ i, 1 ≤ i → i ≤ N → 0 < f i) →
    Set.InjOn f (Set.Icc 1 N) →
    (∀ i, 2 ≤ i → i ≤ N → 1 < f i) →
    (∀ i, 2 < i → i ≤ N →
      1 < Nat.gcd (f i) (f (i-1)) ∧
      (i+f i ≤ N → 1 < Nat.gcd (f i) (f (i+f i))) ∧
      (f i < i → 1 < Nat.gcd (f i) (f (i-f i)))) →
    ∃ g, Valid g ∧ ∀ i, 1 ≤ i → i ≤ N → g i = f i

lemma len (n : ℕ) : (terms n).length = n := by
  induction n <;> simp_all [terms]

lemma lookup (n i : ℕ) (lt : i < n) : (terms n).getD i 0 = a (i+1) := by
  induction n,lt using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms,List.getD_append _ _ _ _ (by rw [len]; omega)]
    exact ih

lemma last (n m : ℕ) : (terms n ++ [m]).getD n 0 = m := by
  simp [List.getD_eq_getElem?_getD,len]

lemma choices (n : ℕ) (h : Extendable (terms n)) :
    {m : ℕ | Extendable (terms n ++ [m])}.Nonempty := by
  obtain ⟨f,hf,eq⟩ := h
  refine ⟨f (n+1),f,hf,?_⟩
  intro i hi
  simp only [List.length_append,len,List.length_singleton] at hi
  by_cases he : i = n
  · subst i; exact (last _ _).symm
  have le : i < (terms n).length := by rw [len]; omega
  rw [List.getD_append _ _ _ _ le,eq i le]

lemma works (seed : H2) : a 1 = 1 ∧ ∀ n, Extendable (terms n) := by
  obtain ⟨g,hg,eq⟩ := seed 2 id le_rfl (by intro i hi _; exact hi)
    (fun _ _ _ _ e => e) (by intro i hi _; exact hi) (by intro i hi le; omega)
  have ex : ∀ n, Extendable (terms n) := by
    intro n
    induction n with
    | zero => exact ⟨g,hg,by simp [terms]⟩
    | succ n ih => exact Nat.sInf_mem (choices n ih)
  refine ⟨?_,ex⟩
  have pos : 1 ≤ a 1 := by
    obtain ⟨f,hf,he⟩ := ex 1
    have hh := he 0 (by simp [len])
    rw [lookup 1 0 (by omega)] at hh
    exact hh ▸ hf.1 1 le_rfl
  apply le_antisymm _ pos
  have can : Extendable (terms 0 ++ [1]) := by
    refine ⟨g,hg,?_⟩
    intro i hi
    simp [terms] at hi
    have : i = 0 := by omega
    subst i
    exact eq 1 le_rfl (by omega)
  rw [← lookup 1 0 (by omega),terms,last]
  exact Nat.sInf_le (s := {x | Extendable (terms 0 ++ [x])}) can

lemma bound (n m : ℕ) (can : Extendable (terms n ++ [m])) :
    a (n+1) ≤ m := by
  unfold a
  rw [Nat.add_sub_cancel,terms,last]
  exact Nat.sInf_le (s := {x | Extendable (terms n ++ [x])}) can

lemma early (m : ℕ) :
    ∃ N : ℕ, ∀ j, 1 ≤ j → a j ≤ m → ∃ i ≤ N, 1 ≤ i ∧ a i = a j := by
  have r (x : ℕ) : ∃ i : ℕ, (∃ k : ℕ, 1 ≤ k ∧ a k = x) → 1 ≤ i ∧ a i = x := by
    by_cases h : ∃ k : ℕ, 1 ≤ k ∧ a k = x
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun t => (h t).elim⟩
  choose f hf using r
  exact ⟨(range (m+1)).sup f,fun j hj le =>
    ⟨f (a j),le_sup (mem_range.mpr (by omega)),hf _ ⟨j,hj,rfl⟩⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a365453_R1.H3 := by
  intro recurs ext m hm
  change 1 ≤ m at hm
  obtain ⟨seed,ex⟩ := works ext
  by_cases em : m = 1
  · exact ⟨1,by simp,seed.trans em.symm⟩
  by_contra miss
  have no (i : ℕ) (hi : 1 ≤ i) : a i ≠ m := fun he => miss ⟨i,hi,he⟩
  obtain ⟨N,hN⟩ := early m
  obtain ⟨n,hn,lt,empty,adj,back⟩ := recurs m (by omega) (N+2)
  obtain ⟨f,⟨pos,inj,rule⟩,eq⟩ := ex n
  have val (i : ℕ) (hi : 1 ≤ i) (le : i ≤ n) : f i = a i := by
    cases i with
    | zero => omega
    | succ i => exact (eq i (by rw [len]; omega)).trans (lookup n i (by omega))
  let t := fun i => if i = n then m else f i
  have before (i : ℕ) (h : i < n) : t i = f i := if_neg (by omega)
  have now : t n = m := if_pos rfl
  have small (i : ℕ) (h : 1 ≤ i) (l : i < n) : t i ≠ m := by
    rw [before i l,val i h (by omega)]
    exact no i h
  have ip : Set.InjOn t (Set.Icc 1 n) := by
    intro i hi j hj e
    obtain ⟨hi,li⟩ := hi
    obtain ⟨hj,lj⟩ := hj
    rcases li.eq_or_lt with rfl|l
    · by_contra ne
      exact small j hj (by omega) (e.symm.trans now)
    rcases lj.eq_or_lt with rfl|l'
    · exact (small i hi l (e.trans now)).elim
    rw [before _ l,before _ l'] at e
    exact inj hi hj e
  have tp (i : ℕ) (hi : 1 ≤ i) (li : i ≤ n) : 0 < t i := by
    unfold t
    split
    · omega
    · exact pos i hi
  have big (i : ℕ) (hi : 2 ≤ i) (li : i ≤ n) : 1 < t i := by
    have ne : t i ≠ t 1 := by
      intro e
      have := ip (show i ∈ Set.Icc 1 n from ⟨by omega,li⟩)
        (show 1 ∈ Set.Icc 1 n from ⟨le_rfl,by omega⟩) e
      omega
    rw [before 1 (by omega),val 1 le_rfl (by omega),seed] at ne
    have := tp i (by omega) li
    omega
  obtain ⟨g,hg,ag⟩ := ext n t (by omega) tp ip big (by
    intro i hi li
    rcases li.eq_or_lt with rfl|l
    · rw [now,before _ (by omega),val _ (by omega) (by omega)]
      refine ⟨adj,by intro h; omega,?_⟩
      intro _
      rw [before _ (by omega),val _ (by omega) (by omega)]
      exact back
    obtain ⟨h1,h2,h3⟩ := rule i hi
    rw [before _ l,before (i-1) (by omega)]
    refine ⟨h1,?_,?_⟩
    · intro le
      have ne := empty i hi l
      rw [← val _ (by omega) (by omega)] at ne
      rw [before _ (by omega)]
      exact h2
    · intro lt'
      rw [before _ (by omega)]
      exact h3 lt')
  have can : Extendable (terms (n-1) ++ [m]) := by
    refine ⟨g,hg,?_⟩
    intro i hi
    simp only [List.length_append,len,List.length_singleton] at hi
    rw [ag _ (by omega) (by omega)]
    by_cases e : i = n-1
    · subst i
      rw [show n-1+1 = n by omega,now,last]
    rw [before _ (by omega),val _ (by omega) (by omega),
      List.getD_append _ _ _ _ (by rw [len]; omega),lookup _ _ (by omega)]
  have lim := bound _ _ can
  rw [show n-1+1 = n by omega] at lim
  obtain ⟨i,li,hi,eqi⟩ := hN n (by omega) lim
  have same := inj (show i ∈ {k | 1 ≤ k} from hi)
    (show n ∈ {k | 1 ≤ k} from by simp; omega)
    ((val i hi (by omega)).trans (eqi.trans (val n (by omega) le_rfl).symm))
  omega

end
end OMA.R_oeis_a365453_R1_H3_R1
