import OMAStatements.S_oeis_a359799
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a359799_R1
open Finset OMA.S_oeis_a359799
open scoped Classical
noncomputable section

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ N : ℕ, B < N ∧
    B < #{n ∈ Icc 2 N | 3*N < 2*a n ∧ p ∣ Nat.dist (a n) (a (n-1))}

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ h : ℕ, 0 < h → ∃ C : ℕ, ∀ N : ℕ,
    2 * #{n ∈ Icc 2 N | (3*N < 2*a n ∧ p ∣ Nat.dist (a n) (a (n-1))) ∧
      a n - h ∈ diffs (pre n)} ≤
    #{n ∈ Icc 2 N | 3*N < 2*a n ∧ p ∣ Nat.dist (a n) (a (n-1))} + C

lemma append_a (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  match n with
  | 0 | 1 => rfl
  | k+2 =>
    unfold a
    rw [pre]
    simp only [List.getLastD_concat]

lemma entries (i n : ℕ) (hi : 0 < i) (hn : i ≤ n) : a i ∈ pre n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [append_a, List.mem_append, List.mem_singleton]
    by_cases he : i = n+1
    · exact Or.inr (congrArg a he)
    exact Or.inl (ih (by omega))

lemma index_of_entry (m n : ℕ) (h : m ∈ pre n) : ∃ i, 0 < i ∧ a i = m := by
  induction n with
  | zero => simp [pre] at h
  | succ n ih =>
    rw [append_a, List.mem_append, List.mem_singleton] at h
    exact h.elim ih fun hm => ⟨n+1,Nat.succ_pos _,hm.symm⟩

lemma next_eq (n : ℕ) :
    a (n+3) = sInf {m | 0 < m ∧ m ∉ pre (n+2) ∧
      1 < Nat.gcd m (Nat.dist (a (n+2)) (a (n+1))) ∧
      Nat.dist m (a (n+2)) ∉ diffs (pre (n+2)) ∧ Nat.dist m (a (n+2)) ≠ 1} := by
  have e : (pre (n+2)).dropLast = pre (n+1) := by
    rw [append_a (n+1), List.dropLast_concat]
  unfold a
  rw [pre]
  simp only [List.getLastD_concat,e]

lemma step (n : ℕ) :
    0 < a (n+2) ∧ a (n+2) ∉ pre (n+1) ∧ 1 < Nat.dist (a (n+2)) (a (n+1)) := by
  induction n with
  | zero =>
    change 0 < 3 ∧ (3 : ℕ) ∉ [1] ∧ 1 < Nat.dist 3 1
    decide
  | succ n ih =>
    let x := a (n+2)
    let g := Nat.dist x (a (n+1))
    let l := pre (n+2)
    let S := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m g ∧
      Nat.dist m x ∉ diffs l ∧ Nat.dist m x ≠ 1}
    have hg : 1 < g := ih.2.2
    let T := l.sum + (diffs l).sum + x + 2
    let y := T * g
    have hy : l.sum + (diffs l).sum + x + 2 ≤ y :=
      Nat.le_mul_of_pos_right _ (by omega : 0 < g)
    have hxy : Nat.dist y x = y - x := by
      rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : x ≤ y)]
    have hS : S.Nonempty := by
      refine ⟨y,by omega,fun h => ?_,?_,fun h => ?_,by omega⟩
      · have := List.le_sum_of_mem h
        omega
      · exact lt_of_lt_of_le hg (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
          (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_refl _)))
      · have := List.le_sum_of_mem h
        omega
    have mem : a (n+3) ∈ S := by rw [next_eq]; exact Nat.sInf_mem hS
    obtain ⟨pos,fresh,_,_,one⟩ := mem
    have ne : a (n+3) ≠ x := fun he => fresh (he.symm ▸ entries (n+2) (n+2) (by omega) le_rfl)
    have nz : Nat.dist (a (n+3)) x ≠ 0 := by
      intro e
      unfold Nat.dist at e
      omega
    change 0 < a (n+3) ∧ a (n+3) ∉ l ∧ 1 < Nat.dist (a (n+3)) x
    exact ⟨pos,fresh,by omega⟩

lemma fresh (i : ℕ) (hi : 0 < i) : 0 < a i ∧ a i ∉ pre (i-1) := by
  match i with
  | 1 => change 0 < 1 ∧ (1 : ℕ) ∉ []; decide
  | n+2 => exact ⟨(step n).1,(step n).2.1⟩

lemma inj : Set.InjOn a {n | 0 < n} := by
  intro i hi j hj he
  change 0 < i at hi
  change 0 < j at hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((fresh j hj).2 (he ▸ entries i (j-1) hi (by omega)))
  · exact h
  · exact False.elim ((fresh i hi).2 (he.symm ▸ entries j (i-1) hj (by omega)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359799.main := by
  intro h₁ h₂
  refine ⟨fun i hi => (fresh i hi).1, inj, ?_⟩
  intro m hm
  change 0 < m at hm
  by_cases u : m = 1
  · exact ⟨1,Nat.one_pos,show a 1 = m from u.symm⟩
  by_contra miss
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd u
  obtain ⟨C,hC⟩ := h₂ p hp m hm
  obtain ⟨N,hN,width⟩ := h₁ p hp (C + 2*(m+2))
  let E := {n ∈ Icc 2 N | 3*N < 2*a n ∧ p ∣ Nat.dist (a n) (a (n-1))}
  let B := E.filter (fun n => a n - m ∈ diffs (pre n))
  have bound : 2*B.card ≤ E.card + C := by
    unfold B E
    rw [filter_filter]
    exact hC N
  have site (n : ℕ) (hn : n ∈ E \ B) : 2 ≤ n ∧ a (n+1) ≤ m := by
    obtain ⟨en,bn⟩ := mem_sdiff.mp hn
    obtain ⟨inN,large,dp⟩ := mem_filter.mp en
    have two := (mem_Icc.mp inN).1
    refine ⟨two,?_⟩
    have vacant : m ∉ pre n := fun h => miss (index_of_entry m n h)
    have unused : a n - m ∉ diffs (pre n) := fun h => bn (mem_filter.mpr ⟨en,h⟩)
    have far : m+1 < a n := by omega
    have g := lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd dvd dp))
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' two
    rw [next_eq]
    apply Nat.sInf_le
    refine ⟨hm,vacant,g,?_,?_⟩
    · rwa [Nat.dist_eq_sub_of_le (by omega : m ≤ a (r+2))]
    · rw [Nat.dist_eq_sub_of_le (by omega : m ≤ a (r+2))]
      omega
  have small : (E \ B).card ≤ (range (m+1)).card := by
    apply card_le_card_of_injOn (fun n => a (n+1))
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (site n hn).2)
    · intro i _ j _ he
      exact Nat.succ.inj (inj (Nat.succ_pos i) (Nat.succ_pos j) he)
  rw [card_range,card_sdiff_of_subset (filter_subset _ _)] at small
  change E.card - B.card ≤ m + 1 at small
  change C + 2*(m+2) < E.card at width
  omega

end
end OMA.R_oeis_a359799_R1
