import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a259544
open scoped Classical
noncomputable section

/- A two-mark sieve. H1 operates two levels below the original size
   with only half the nominal exponential threshold there. H2 concerns
   a table of single extensions and comparisons across its rows. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ≤ 16 → ∀ C : Finset ℕ, C.card + 2 = n →
    (∀ c ∈ C, 0 < c) → hasDistinctMeans C → ∃ c ∈ C, 2^(n-4) ≤ c

def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ≤ 16 → ∀ C : Finset ℕ, C.card + 2 = n →
    (∀ c ∈ C, 0 < c) → (∃ c ∈ C, 2^(n-4) ≤ c) →
    ∀ x y : ℕ, (∀ c ∈ C, c < x) → x < y → y < 2^(n-1) →
      hasDistinctMeans (insert x C) → hasDistinctMeans (insert y C) →
      ∃ U V : Finset ℕ, U ⊆ C ∧ V ⊆ C ∧
        (x + ∑ i ∈ U, i) * (V.card + 1) = (y + ∑ i ∈ V, i) * (U.card + 1)

lemma restrict_means {s t : Finset ℕ} (h : hasDistinctMeans s) (sub : t ⊆ s) :
    hasDistinctMeans t := by
  intro u v hu hv
  exact h u v (hu.trans sub) (hv.trans sub)

lemma separate {a b p q z : ℕ} (ha : a < z) (hb : b < z)
    (eq : a + z*p = b + z*q) : p = q ∧ a = b := by
  have h : p = q := by
    rcases lt_trichotomy p q with l | r | g
    · have h := Nat.mul_le_mul_left z (show p+1 ≤ q from l)
      rw [Nat.mul_succ] at h
      omega
    · exact r
    · have h := Nat.mul_le_mul_left z (show q+1 ≤ p from g)
      rw [Nat.mul_succ] at h
      omega
  subst p
  exact ⟨rfl, by omega⟩

lemma grow (s : Finset ℕ) (hs : hasDistinctMeans s) (z : ℕ)
    (large : (∑ i ∈ s, i) * (s.card+1) < z) : hasDistinctMeans (insert z s) := by
  intro u v hu hv hne hne' he
  have helper (w t : Finset ℕ) (hw : w ⊆ insert z s) (ht : t ⊆ insert z s) :
      w.erase z ⊆ s ∧ (∑ i ∈ w.erase z, i)*t.card < z ∧
      (∑ i ∈ w, i)*t.card =
        (∑ i ∈ w.erase z, i)*t.card + z*(if z ∈ w then t.card else 0) := by
    have sub : w.erase z ⊆ s := by
      intro i hi
      exact (mem_insert.mp (hw (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    refine ⟨sub, lt_of_le_of_lt (Nat.mul_le_mul (sum_le_sum_of_subset sub)
      ((card_le_card ht).trans (card_insert_le _ _))) large, ?_⟩
    by_cases hz : z ∈ w
    · rw [if_pos hz, ← sum_erase_add _ _ hz, Nat.add_mul]
    · simp [hz]
  obtain ⟨su,bu,eu⟩ := helper u v hu hv
  obtain ⟨sv,bv,ev⟩ := helper v u hv hu
  rw [eu,ev] at he
  obtain ⟨eq,eqs⟩ := separate bu bv he
  have pu := card_pos.mpr hne
  have pv := card_pos.mpr hne'
  by_cases uz : z ∈ u
  · rw [if_pos uz] at eq
    have vz : z ∈ v := by
      by_contra h
      rw [if_neg h] at eq
      omega
    rw [if_pos vz] at eq
    rw [eq] at eqs
    have sums := Nat.eq_of_mul_eq_mul_right pu eqs
    have cards : (u.erase z).card = (v.erase z).card := by
      rw [card_erase_of_mem uz, card_erase_of_mem vz, eq]
    have same : u.erase z = v.erase z := by
      by_cases empty : (u.erase z).card = 0
      · rw [card_eq_zero.mp empty, card_eq_zero.mp (cards.symm.trans empty)]
      exact hs _ _ su sv (card_pos.mp (by omega)) (card_pos.mp (by omega))
        (by rw [sums,cards])
    simpa only [insert_erase uz, insert_erase vz] using congrArg (insert z) same
  · have vz : z ∉ v := by
      intro h
      rw [if_neg uz, if_pos h] at eq
      omega
    rw [erase_eq_of_notMem uz] at su
    rw [erase_eq_of_notMem vz] at sv
    rw [erase_eq_of_notMem uz, erase_eq_of_notMem vz] at eqs
    exact hs _ _ su sv hne hne' eqs

lemma witnesses (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ (∀ i ∈ s, 0 < i) ∧ hasDistinctMeans s := by
  induction n with
  | zero =>
    refine ⟨∅, rfl, by simp, ?_⟩
    intro u v hu hv
    simp [subset_empty.mp hu, subset_empty.mp hv]
  | succ n ih =>
    obtain ⟨s,hs,hp,hd⟩ := ih
    let z := (∑ i ∈ s, i)*(s.card+1)+1
    have fresh : z ∉ s := by
      intro hz
      have hz' : z ≤ ∑ i ∈ s, i := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hz
      dsimp [z] at hz'
      rw [Nat.mul_succ] at hz'
      omega
    refine ⟨insert z s, by rw [card_insert_of_notMem fresh,hs], ?_, grow s hd z (by exact Nat.lt_succ_self _)⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact Nat.succ_pos _
    exact hp _ hi

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1.H2 := by
  intro low cross n hn hn'
  apply le_csInf
  · obtain ⟨s,cs,hp,hd⟩ := witnesses n
    exact ⟨s.sup id, s, cs, fun i hi => ⟨hp _ hi, le_sup (f := id) hi⟩, hd⟩
  rintro m ⟨s,cs,bounds,hd⟩
  by_contra! small
  let y := s.max' (card_pos.mp (by omega))
  have ys : y ∈ s := max'_mem _ _
  let T := s.erase y
  have ct : T.card = n-1 := by rw [show T = s.erase y from rfl,card_erase_of_mem ys,cs]
  let x := T.max' (card_pos.mp (by omega))
  have xt : x ∈ T := max'_mem _ _
  have xs := (mem_erase.mp xt).2
  have xy : x < y := lt_of_le_of_ne (le_max' _ _ xs) (mem_erase.mp xt).1
  let C := T.erase x
  have sub : C ⊆ s := (erase_subset x T).trans (erase_subset y s)
  have cc : C.card + 2 = n := by
    dsimp only [C]
    rw [card_erase_of_mem xt, ct]
    omega
  have pc : ∀ c ∈ C, 0 < c := fun c hc => (bounds c (sub hc)).1
  have left : ∀ c ∈ C, c < x := fun c hc =>
    lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hc).2) (mem_erase.mp hc).1
  obtain ⟨U,V,hu,hv,eq⟩ := cross n hn hn' C cc pc
    (low n hn hn' C cc pc (restrict_means hd sub)) x y left xy
    (lt_of_le_of_lt (bounds _ ys).2 small)
    (restrict_means hd (insert_subset xs sub)) (restrict_means hd (insert_subset ys sub))
  have xu : x ∉ U := fun h => (lt_irrefl _) (left x (hu h))
  have yv : y ∉ V := fun h => (lt_asymm xy) (left y (hv h))
  have same := hd (insert x U) (insert y V) (insert_subset xs (hu.trans sub))
    (insert_subset ys (hv.trans sub)) (insert_nonempty _ _) (insert_nonempty _ _)
    (by rw [sum_insert xu, sum_insert yv, card_insert_of_notMem xu, card_insert_of_notMem yv]; exact eq)
  have bad : y ∈ insert x U := same.symm ▸ mem_insert_self _ _
  exact (lt_asymm xy) (left y (hu ((mem_insert.mp bad).resolve_left xy.ne')))

end
end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H2_R1
