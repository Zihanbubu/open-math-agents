import OMAStatements.S_oeis_a087379
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a087379_R1
open Finset OMA.S_oeis_a087379
open scoped Classical
noncomputable section

def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ, 0 < N → a (N+2) ≤ N^2 + C*N

def H2 : Prop := ∀ B : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
  ∀ d : ℕ, IsComposite d → Even d → d ≤ N →
    B < #{i ∈ Ico N (2*N) | (a (i+2) + d).Prime}

lemma appendSeq (n : ℕ) : seqList (n+1) = seqList n ++ [a (n+1)] := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold a
    rw [seqList]
    simp only [List.getLastD_concat]

lemma dl (l : List ℕ) (b c : ℕ) :
    diffs ((l ++ [b]) ++ [c]) = diffs (l ++ [b]) ++ [c-b] := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    cases l with
    | nil => rfl
    | cons w l => exact congrArg (fun L : List ℕ => (w-z) :: L) ih

lemma plusDiff (n : ℕ) :
    diffs (seqList (n+2)) = diffs (seqList (n+1)) ++ [a (n+2)-a (n+1)] := by
  rw [appendSeq (n+1), appendSeq n, dl]

lemma defeq (n : ℕ) :
    a (n+2) = sInf {p : ℕ | a (n+1) < p ∧ p.Prime ∧
      IsComposite (p-a (n+1)) ∧ p-a (n+1) ∉ diffs (seqList (n+1))} := by
  have endeq : (seqList (n+1)).getLastD 2 = a (n+1) := by
    rw [appendSeq,List.getLastD_concat]
  change (seqList (n+2)).getLastD 0 = _
  rw [seqList]
  simp only [List.getLastD_concat,endeq]

lemma valid (n : ℕ) :
    a (n+1) < a (n+2) ∧ (a (n+2)).Prime ∧
    IsComposite (a (n+2)-a (n+1)) ∧
    a (n+2)-a (n+1) ∉ diffs (seqList (n+1)) ∧ 2 < a (n+2) := by
  induction n with
  | zero =>
    have h : (11:ℕ) ∈ {p : ℕ | 2 < p ∧ p.Prime ∧ IsComposite (p-2) ∧
        p-2 ∉ diffs (seqList 1)} := by
      change 2 < 11 ∧ Nat.Prime 11 ∧ (1 < 9 ∧ ¬ Nat.Prime 9) ∧ (9:ℕ) ∉ []
      decide
    have m := Nat.sInf_mem (Set.nonempty_of_mem h)
    rw [defeq 0]
    change 2 < _ ∧ _ ∧ _ ∧ _ ∧ 2 < _
    exact ⟨m.1,m.2.1,m.2.2.1,m.2.2.2,m.1⟩
  | succ n ih =>
    let D := diffs (seqList (n+2))
    obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (a (n+2)+D.sum+4)
    have two := ih.2.2.2.2
    have odd := hp.eq_two_or_odd.resolve_left (by omega)
    have odd' := ih.2.1.eq_two_or_odd.resolve_left (by omega)
    have ok : IsComposite (p-a (n+2)) := by
      exact ⟨by omega,Nat.not_prime_of_dvd_of_lt (by omega : 2 ∣ p-a (n+2)) le_rfl (by omega)⟩
    have fresh : p-a (n+2) ∉ D := fun h => by have := List.le_sum_of_mem h; omega
    have m : a (n+3) ∈ {q : ℕ | a (n+2) < q ∧ q.Prime ∧
        IsComposite (q-a (n+2)) ∧ q-a (n+2) ∉ D} := by
      rw [defeq (n+1)]
      exact Nat.sInf_mem ⟨p,by omega,hp,ok,fresh⟩
    exact ⟨m.1,m.2.1,m.2.2.1,m.2.2.2,two.trans m.1⟩

lemma evenGap (i : ℕ) : Even (a (i+3)-a (i+2)) := by
  have h := valid i
  have g := valid (i+1)
  exact (Nat.even_sub' g.1.le).mpr (iff_of_true
    (g.2.1.odd_of_ne_two g.2.2.2.2.ne') (h.2.1.odd_of_ne_two h.2.2.2.2.ne'))

lemma nested {n m : ℕ} (h : n ≤ m) :
    diffs (seqList (n+2)) ⊆ diffs (seqList (m+2)) := by
  induction m, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ m _ ih =>
    intro x hx
    rw [plusDiff (m+1)]
    exact List.mem_append_left _ (ih hx)

lemma different (i j : ℕ) (h : i < j) :
    a (i+3)-a (i+2) ≠ a (j+3)-a (j+2) := by
  intro e
  apply (valid (j+1)).2.2.2.1
  apply nested h
  rw [plusDiff (i+1),← e]
  simp

lemma lowerSum (f : ℕ → ℕ) (hf : Function.Injective f) (he : ∀ i, Even (f i))
    (S : Finset ℕ) : S.card^2 ≤ (∑ i ∈ S, f i) + S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨x,hx,b⟩ := exists_max_image S f ne
    have small : S.card ≤ (range (f x / 2 + 1)).card := by
      apply card_le_card_of_injOn (fun i => f i / 2)
      · intro i hi
        have := b i hi
        exact mem_range.mpr (show f i / 2 < f x / 2 + 1 by omega)
      intro i _ j _ h
      change f i / 2 = f j / 2 at h
      have u := Nat.even_iff.mp (he i)
      have v := Nat.even_iff.mp (he j)
      exact hf (by omega)
    rw [card_range] at small
    have est := ih (S.erase x) (erase_ssubset hx)
    have num := card_erase_add_one hx
    have fx : 2 * (S.erase x).card ≤ f x := by omega
    rw [← sum_erase_add _ f hx,← num]
    nlinarith

lemma rank (k : ℕ) : Nat.nth IsComposite k ≤ 2*k+4 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [Nat.nth_eq_sInf]
    apply Nat.sInf_le
    refine ⟨⟨by omega,Nat.not_prime_of_dvd_of_lt (by omega : 2 ∣ 2*k+4) le_rfl
      (by omega)⟩,?_⟩
    intro i hi
    have := ih i hi
    omega

lemma total (N : ℕ) :
    (∑ i ∈ range N, (a (i+3)-a (i+2))) + a 2 = a (N+2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    change _ + a 2 = a (N+3)
    have : a (N+2) < a (N+3) := (valid (N+1)).1
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087379.main := by
  rintro ⟨C,hC⟩ shifts
  obtain ⟨M,hM⟩ := shifts (C+1)
  refine ⟨((2*M+12 : ℕ) : ℝ),by positivity,?_⟩
  intro m k hm hk eq
  suffices aux : m < (2*M+12)*k by exact_mod_cast aux
  by_contra! far
  obtain ⟨j,rfl⟩ : ∃ j, m = j+2 := ⟨m-2,(Nat.sub_add_cancel (by nlinarith : 2 ≤ m)).symm⟩
  let N := M+4*k
  have pos : 0 < N := by unfold N; omega
  have late : 2*N ≤ j := by unfold N; nlinarith
  let f := fun i : ℕ => a (i+3) - a (i+2)
  have hf : Function.Injective f := by
    intro i l e
    rcases lt_trichotomy i l with h|h|h
    · exact False.elim (different i l h e)
    · exact h
    exact False.elim (different l i h e.symm)
  have d : f j = composite k := eq
  have size : f j ≤ N := by
    rw [d,composite]
    have := rank (k-1)
    unfold N
    omega
  have comp : IsComposite (f j) := (valid (j+1)).2.2.1
  let S := {i ∈ Ico N (2*N) | (a (i+2) + f j).Prime}
  have many : C+1 < S.card := hM N (by unfold N; omega) _ comp (evenGap j) size
  have small (i : ℕ) (hi : i ∈ S) : f i ≤ N := by
    obtain ⟨hr,hp⟩ := mem_filter.mp hi
    have lt := (mem_Ico.mp hr).2
    have free : f j ∉ diffs (seqList (i+2)) :=
      fun h => (valid (j+1)).2.2.2.1 (nested (show i ≤ j by omega) h)
    have enough : a (i+3) ≤ a (i+2) + f j := by
      rw [defeq (i+1)]
      apply Nat.sInf_le
      have p := comp.1
      exact ⟨Nat.lt_add_of_pos_right (by omega : 0 < f j),hp,
        by rw [Nat.add_sub_cancel_left]; exact comp,by rw [Nat.add_sub_cancel_left]; exact free⟩
    change a (i+3)-a (i+2) ≤ N
    omega
  have dis : Disjoint (range N) S := by
    apply disjoint_left.mpr
    intro i l r
    exact (mem_range.mp l).not_ge (mem_Ico.mp (mem_filter.mp r).1).1
  have bound := lowerSum f hf evenGap (range N ∪ S)
  rw [card_union_of_disjoint dis,card_range,sum_union dis] at bound
  have hi : ∑ i ∈ S, f i ≤ S.card * N := by
    simpa using (sum_le_sum small)
  have lo : ∑ i ∈ range N, f i ≤ N^2 + C*N := by
    exact (Nat.le_add_right _ (a 2)).trans ((total N).le.trans (hC N pos))
  nlinarith [Nat.mul_lt_mul_of_pos_right many pos, Nat.le_mul_of_pos_left S.card (by omega : 0 < S.card)]

end
end OMA.R_oeis_a087379_R1
