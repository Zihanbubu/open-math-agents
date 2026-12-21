import OMAReductions.R_oeis_a329416_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a329416_R1_H2_R1
open Finset OMA.S_oeis_a329416
open scoped Classical
noncomputable section

/-- Exactly one prime translate among nine distinct shifts. -/
def H1 : Prop :=
  ∀ L : List ℕ, L.length = 9 → L.Nodup → ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 1

/-- Exactly two prime translates, with the pair of indices free. -/
def H2 : Prop :=
  ∀ L : List ℕ, L.length = 9 → L.Nodup → ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 2

lemma count_new (L : List ℕ) (t : ℕ) :
    primePairs (t::L) = primePairs L +
      ((range L.length).filter fun i => (t + L.getD i 0).Prime).card := by
  have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
    simp
  simp only [primePairs, count, sum_product, List.length_cons, sum_range_succ',
    Nat.not_lt_zero, false_and, if_false, add_zero, Nat.succ_lt_succ_iff,
    Nat.zero_lt_succ, true_and, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]

lemma count_take (L : List ℕ) : primePairs (L.take 9) ≤ primePairs L := by
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_product, mem_range, List.length_take, lt_min_iff] at hp
  obtain ⟨⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩,lt,pr⟩ := hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi',mem_range.mpr hj'⟩,lt,?_⟩
  simpa [List.getD_eq_getElem?_getD,List.getElem?_take,hi,hj] using pr

lemma below_bound (L : List ℕ) {x : ℕ} (hx : x ∈ L) : x ≤ L.toFinset.sup id :=
  le_sup (f := id) (List.mem_toFinset.mpr hx)

lemma zero_case (L : List ℕ) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 0 := by
  let n := B + L.toFinset.sup id + 3
  have big := Nat.lt_factorial_self (n := n) (by unfold n; omega)
  refine ⟨n.factorial + 2, by unfold n at *; omega, ?_⟩
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨hr,pr⟩ := mem_filter.mp hi
  have h := mem_range.mp hr
  rw [List.getD_eq_getElem _ 0 h, add_assoc] at pr
  have hx := below_bound L (List.getElem_mem h)
  have hd := Nat.dvd_factorial (show 0 < 2 + L[i] by omega)
    (show 2 + L[i] ≤ n by unfold n; omega)
  exact Nat.not_prime_of_dvd_of_lt (dvd_add hd (dvd_refl _)) (by omega) (by omega) pr

lemma maintain (u : H1) (v : H2) (n : ℕ) :
    (terms n).length = 9 + n ∧ (terms n).Nodup ∧ primePairs ((terms n).take 9) ≤ 2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨hl,hnd,hc⟩ := ih
    let L := (terms n).take 9
    have len : L.length = 9 := by simp [L,hl]
    have nd : L.Nodup := hnd.take
    let B := (terms n).toFinset.sup id
    have ok : ∃ t : ℕ, B < t ∧
        ((range L.length).filter fun i => (t + L.getD i 0).Prime).card = 2 - primePairs L := by
      change primePairs L ≤ 2 at hc
      interval_cases e : primePairs L
      · exact v L len nd B
      · exact u L len nd B
      · exact zero_case L B
    obtain ⟨t,ht,hd⟩ := ok
    have ne : {x : ℕ | 0 < x ∧ x ∉ terms n ∧ primePairs (x :: L) = 2}.Nonempty := by
      refine ⟨t,by omega,fun h => ht.not_ge (below_bound _ h),?_⟩
      change primePairs L ≤ 2 at hc
      rw [count_new,hd,Nat.add_sub_of_le hc]
    have sel : 0 < OMA.S_oeis_a329416.next (terms n) ∧
        OMA.S_oeis_a329416.next (terms n) ∉ terms n ∧
        primePairs (OMA.S_oeis_a329416.next (terms n) :: L) = 2 := Nat.sInf_mem ne
    rw [terms]
    refine ⟨by simp [hl,add_assoc],List.nodup_cons.mpr ⟨sel.2.1,hnd⟩,?_⟩
    have h := count_take (OMA.S_oeis_a329416.next (terms n) :: L)
    rw [sel.2.2] at h
    simpa [L,List.take_take] using h

lemma stable (u : H1) (v : H2) (i n : ℕ) (h : i ≤ n) :
    a i = (terms n).reverse.getD (i-1) 0 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hl := (maintain u v n).1
    have lt : i - 1 < (terms n).reverse.length := by rw [List.length_reverse,hl]; omega
    rw [ih,terms,List.reverse_cons]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]

theorem main : H1 → H2 → OMA.R_oeis_a329416_R1.H2 := by
  intro u v i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  obtain ⟨hl,hnd,_⟩ := maintain u v (i+j)
  have ht : i - 1 < (terms (i+j)).reverse.length := by rw [List.length_reverse,hl]; omega
  have hs : j - 1 < (terms (i+j)).reverse.length := by rw [List.length_reverse,hl]; omega
  rw [stable u v i (i+j) (by omega),stable u v j (i+j) (by omega),
    List.getD_eq_getElem _ 0 ht,List.getD_eq_getElem _ 0 hs] at eq
  have hr : (terms (i+j)).reverse.Nodup := by simpa using hnd
  have := hr.getElem_inj_iff.mp eq
  omega

end
end OMA.R_oeis_a329416_R1_H2_R1
