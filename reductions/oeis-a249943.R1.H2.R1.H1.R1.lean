import OMAReductions.R_oeis_a249943_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a249943_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a249943
open scoped Classical
noncomputable section

/- Count opportunities and the union of their smaller candidates separately.
   A possible blocker is discarded whenever one of its proper divisors
   still unused shares a factor with the penultimate term.
   No existence or permutation theorem is needed to justify the greedy choices
   at the opportunities if the tested mark has been missed. -/
def H1 : Prop :=
  ∀ m : ℕ, 19 < m → Even m →
    (if 3 ∣ m then 8 else 7) * ((Ico 1 m).filter fun v =>
      ∃ j ∈ ((range (43*m/19-3)).filter fun j =>
      2*m ≤ j+3 ∧ Nat.gcd m ((terms j).getD 0 0) = 1 ∧
        1 < Nat.gcd m ((terms j).getD 1 0)), v ∉ terms j ∧
        Nat.gcd v ((terms j).getD 0 0) = 1 ∧ 1 < Nat.gcd v ((terms j).getD 1 0) ∧
        (∀ w : ℕ, w ∣ v → w < v → 1 < Nat.gcd w ((terms j).getD 1 0) → w ∈ terms j)).card < Nat.totient m

def H2 : Prop :=
  ∀ m : ℕ, 19 < m → Even m →
    Nat.totient m ≤ (if 3 ∣ m then 8 else 7) * ((range (43*m/19-3)).filter fun j =>
      2*m ≤ j+3 ∧ Nat.gcd m ((terms j).getD 0 0) = 1 ∧
        1 < Nat.gcd m ((terms j).getD 1 0)).card

lemma include_filter {t : Finset ℕ} {p : ℕ → Prop} {dc : DecidablePred p} {v : ℕ}
    (hv : v ∈ t) (hp : p v) : v ∈ @Finset.filter ℕ p dc t := by
  let _ : DecidablePred p := dc
  exact Finset.mem_filter.mpr ⟨hv,hp⟩

lemma size_terms (j : ℕ) : (terms j).length = j+3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

-- Prefix stability as in the finite certificate of the parent reduction.
lemma stable (j k i : ℕ) (hi : i < j+3) :
    (terms (j+k)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, terms, List.reverse_cons,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, size_terms]; omega), ih]

lemma appears {m j : ℕ} (h : m ∈ terms j) : ∃ i, 1 ≤ i ∧ i ≤ j+3 ∧ y i = m := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  have bound := hi
  rw [List.length_reverse, size_terms] at bound
  refine ⟨i+1, by omega, by omega, ?_⟩
  rw [y, if_neg (by omega), Nat.add_sub_cancel]
  have eq : (terms (i+1)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
    rcases le_total (i+1) j with l | l
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      exact (stable _ _ _ (by omega)).symm
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l
      rw [hk]
      exact stable _ _ _ (by omega)
  rw [eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

lemma persists {i j : ℕ} (lt : i < j) :
    OMA.S_oeis_a249943.next (terms i) ∈ terms j := by
  induction j, lt using Nat.le_induction with
  | base => simp [terms]
  | succ j _ ih => simp [terms,ih]

theorem main : H1 → H2 → OMA.R_oeis_a249943_R1_H2_R1.H1 := by
  intro small many m hm he
  let J := ((range (43*m/19-3)).filter fun j =>
      2*m ≤ j+3 ∧ Nat.gcd m ((terms j).getD 0 0) = 1 ∧
        1 < Nat.gcd m ((terms j).getD 1 0))
  let A := ((Ico 1 m).filter fun v =>
      ∃ j ∈ ((range (43*m/19-3)).filter fun j =>
      2*m ≤ j+3 ∧ Nat.gcd m ((terms j).getD 0 0) = 1 ∧
        1 < Nat.gcd m ((terms j).getD 1 0)), v ∉ terms j ∧
        Nat.gcd v ((terms j).getD 0 0) = 1 ∧ 1 < Nat.gcd v ((terms j).getD 1 0) ∧
        (∀ w : ℕ, w ∣ v → w < v → 1 < Nat.gcd w ((terms j).getD 1 0) → w ∈ terms j))
  let g := fun j => OMA.S_oeis_a249943.next (terms j)
  by_contra! miss
  have out (j : ℕ) (lim : j+3 ≤ 43*m/19) : m ∉ terms j := by
    intro h
    obtain ⟨i,hi,li,eq⟩ := appears h
    exact miss i hi (by omega) eq
  have spec (j : ℕ) (hj : j ∈ J) : g j ∈ A ∧ g j ∉ terms j := by
    obtain ⟨r,_,h0,h1⟩ := mem_filter.mp hj
    have lim := mem_range.mp r
    let S := {v : ℕ | 0 < v ∧ v ∉ terms j ∧ Nat.gcd v ((terms j).getD 0 0) = 1 ∧
      1 < Nat.gcd v ((terms j).getD 1 0)}
    have ok : m ∈ S := ⟨by omega, out j (by omega),h0,h1⟩
    have le : g j ≤ m := Nat.sInf_le ok
    have mem : g j ∈ S := Nat.sInf_mem (show S.Nonempty from ⟨m,ok⟩)
    have ne : g j ≠ m := by
      intro eq
      exact out (j+1) (by omega) (eq ▸ persists (Nat.lt_succ_self j))
    refine ⟨?_,mem.2.1⟩
    unfold A
    apply include_filter
    · exact mem_Ico.mpr ⟨mem.1,lt_of_le_of_ne le ne⟩
    · refine ⟨j,hj,mem.2.1,mem.2.2.1,mem.2.2.2,?_⟩
      intro w hw hwv hpen
      by_contra missing
      have hcop : Nat.Coprime (g j) ((terms j).getD 0 0) := mem.2.2.1
      have chosen : w ∈ S := ⟨Nat.pos_of_dvd_of_pos hw mem.1, missing,
        hcop.of_dvd_left hw,hpen⟩
      exact (not_lt_of_ge (show g j ≤ w from Nat.sInf_le chosen)) hwv
  have inj : Set.InjOn g ↑J := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact False.elim ((spec j hj).2 (eq ▸ (show g i ∈ terms j from persists lt)))
    · rfl
    · exact False.elim ((spec i hi).2 (eq.symm ▸ (show g j ∈ terms i from persists gt)))
  have cc : J.card ≤ A.card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_iff.mpr (fun j hj => (spec j hj).1))
  exact (not_lt_of_ge ((many m hm he).trans (Nat.mul_le_mul_left _ cc))) (small m hm he)

end
end OMA.R_oeis_a249943_R1_H2_R1_H1_R1
