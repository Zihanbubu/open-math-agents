import OMAReductions.R_oeis_a365642_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a365642_R1_H3_R1
open Finset OMA.S_oeis_a365642
open scoped Classical
noncomputable section

-- Compare the greedy support observations of @alinamuliak, LTS note 2207948.
-- We need neither frequency estimates nor a prescribed order of arrival.
/-- Each individual prime is witnessed in the support of a term. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n x : ℕ, x ∈ lst n ∧ p ∈ x.primeFactors

/-- The family of observed supports is directed under inclusion. -/
def H2 : Prop :=
  ∀ i j x y : ℕ, x ∈ lst i → y ∈ lst j →
    ∃ k z : ℕ, z ∈ lst k ∧ x.primeFactors ∪ y.primeFactors ⊆ z.primeFactors

lemma shape (n : ℕ) : ∃ x y t, lst n = x :: y :: t := by
  induction n with
  | zero => exact ⟨2, 1, [], rfl⟩
  | succ n ih =>
    obtain ⟨x, y, t, e⟩ := ih
    rw [lst, e, step]
    exact ⟨_, _, _, rfl⟩

private lemma extend (n : ℕ) : ∃ z, lst (n + 1) = z :: lst n := by
  obtain ⟨x, y, t, e⟩ := shape n
  rw [lst, e, step]
  exact ⟨_, rfl⟩

private lemma size_lst (n : ℕ) : (lst n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨z, hz⟩ := extend n
    rw [hz, List.length_cons, ih]

private lemma stable (r s t : ℕ) (hst : s ≤ t) (hr : r < s + 2) :
    (lst t).reverse.getD r 0 = (lst s).reverse.getD r 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    obtain ⟨z, hz⟩ := extend t
    rw [hz, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, size_lst]
      omega)]
    exact ih

private lemma observed {m n : ℕ} (h : m ∈ lst n) :
    ∃ i ∈ Set.Ici 1, a i = m := by
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem (List.mem_reverse.mpr h)
  refine ⟨r + 1, Nat.succ_pos r, ?_⟩
  change (lst (r + 1)).reverse.getD r 0 = m
  have h0 : r < n + 2 := by simpa [size_lst] using hr
  have e : (lst (r + 1)).reverse.getD r 0 = (lst n).reverse.getD r 0 := by
    rcases le_total n (r + 1) with ht | ht
    · exact stable r n (r + 1) ht h0
    · exact (stable r (r + 1) n ht (by omega)).symm
  rw [e, List.getD_eq_getElem _ _ hr, he]

-- Downward closure along support containment. The selected value itself
-- certifies nonemptiness, even without an independent well-definedness proof.
private lemma lower {m z : ℕ} (hm : 0 < m) (hz : m < z)
    (hs : m.primeFactors ⊆ z.primeFactors) (n : ℕ) (h : z ∈ lst n) : m ∈ lst n := by
  induction n with
  | zero =>
    simp [lst] at h ⊢
    omega
  | succ n ih =>
    obtain ⟨x, y, t, e⟩ := shape n
    let A := {k : ℕ | 0 < k ∧ k.primeFactors ⊆ (x+y).primeFactors ∧ k ∉ lst n}
    have hstep : lst (n+1) = sInf A :: lst n := by
      unfold A
      rw [lst, e, step]
    rw [hstep] at h ⊢
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp h with he | old
    · have hne : A.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at he
        omega
      have ha : z ∈ A := he.symm ▸ Nat.sInf_mem hne
      by_contra hmiss
      have le : sInf A ≤ m := Nat.sInf_le (show m ∈ A from ⟨hm, hs.trans ha.2.1, hmiss⟩)
      omega
    · exact ih old

private lemma common (h : H1) (d : H2) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∃ k z, z ∈ lst k ∧ S ⊆ z.primeFactors := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp [lst], empty_subset _⟩
  | @insert p S _ ih =>
    obtain ⟨i, x, hx, hpx⟩ := h p (hp p (mem_insert_self ..))
    obtain ⟨j, y, hy, hsy⟩ := ih fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨k, z, hz, hxy⟩ := d i j x y hx hy
    refine ⟨k, z, hz, ?_⟩
    intro q hq
    apply hxy
    rcases mem_insert.mp hq with rfl | hq
    · exact mem_union_left _ hpx
    · exact mem_union_right _ (hsy hq)

-- Both local requirements are necessary, so no extra distribution law is assumed.
lemma necessary (h : OMA.R_oeis_a365642_R1.H3) : H1 ∧ H2 := by
  have hit (v : ℕ) (hv : 0 < v) : ∃ n, v ∈ lst n := by
    obtain ⟨n, _, hn⟩ := h (show v ∈ Set.Ici 1 from hv)
    have hi : n - 1 < (lst n).reverse.length := by
      rw [List.length_reverse, size_lst]
      omega
    refine ⟨n, ?_⟩
    rw [← hn, a, List.getD_eq_getElem _ _ hi]
    exact List.mem_reverse.mp (List.getElem_mem _)
  constructor
  · intro p hp
    obtain ⟨k, hk⟩ := hit p hp.pos
    exact ⟨k, p, hk, hp.mem_primeFactors_self⟩
  · intro i j x y hx hy
    by_cases h₁ : x = 0
    · exact ⟨j, y, hy, by simp [h₁]⟩
    by_cases h₂ : y = 0
    · exact ⟨i, x, hx, by simp [h₂]⟩
    obtain ⟨k, hk⟩ := hit (x*y) (by positivity)
    exact ⟨k, x*y, hk, by rw [Nat.primeFactors_mul h₁ h₂]⟩

theorem main : H1 → H2 → OMA.R_oeis_a365642_R1.H3 := by
  intro h d m hm
  change 1 ≤ m at hm
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (m + 1)
  obtain ⟨k, z, hz, hs⟩ := common h d (insert p m.primeFactors) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hprime
    · exact Nat.prime_of_mem_primeFactors hq)
  have hl := Nat.le_of_mem_primeFactors (hs (mem_insert_self ..))
  exact observed (lower hm (show m < z by omega)
    (fun _ hq => hs (mem_insert_of_mem hq)) k hz)

end
end OMA.R_oeis_a365642_R1_H3_R1
