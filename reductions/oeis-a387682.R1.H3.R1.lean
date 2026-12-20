import OMAReductions.R_oeis_a387682_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a387682_R1_H3_R1
open Finset OMA.S_oeis_a387682
open scoped Classical
noncomputable section

-- The recurring admissibility approach also occurs in LTS PR #227428.
-- U means recurrent compatible ascents, D recurrent coprime non-ascents.
/-- Prime test. Either kind of recurrence suffices for an individual prime. -/
def H1 : Prop :=
  let U := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 1 0 < (terms n).getD 0 0 ∧
    ¬ Nat.Coprime m ((terms n).getD 0 0) ∧ ¬ Nat.Coprime m ((terms n).getD 1 0)
  let D := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 0 0 ≤ (terms n).getD 1 0 ∧
    Nat.Coprime m ((terms n).getD 0 0) ∧ Nat.Coprime m ((terms n).getD 1 0)
  ∀ p, Nat.Prime p → U p ∨ D p

/-- Combine two recurrent avoidance conditions. The avoidance times need
not coincide: a recurrent ascending pair touching both sides also suffices. -/
def H2 : Prop :=
  let U := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 1 0 < (terms n).getD 0 0 ∧
    ¬ Nat.Coprime m ((terms n).getD 0 0) ∧ ¬ Nat.Coprime m ((terms n).getD 1 0)
  let D := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 0 0 ≤ (terms n).getD 1 0 ∧
    Nat.Coprime m ((terms n).getD 0 0) ∧ Nat.Coprime m ((terms n).getD 1 0)
  ∀ x y, 1 < x → 1 < y → D x → D y → U (x*y) ∨ D (x*y)

lemma lift_test (U D : ℕ → Prop) (base : ∀ p, Nat.Prime p → U p ∨ D p)
    (join : ∀ x y, 1 < x → 1 < y → D x → D y → U (x*y) ∨ D (x*y))
    (up : ∀ x y, x ∣ y → U x → U y) (m : ℕ) (hm : 1 < m) : U m ∨ D m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hp : m.Prime
    · exact base m hp
    obtain ⟨x, y, hxm, hym, e⟩ := (Nat.not_prime_iff_exists_mul_eq hm).mp hp
    have hx : 1 < x := by
      by_contra! h
      have := Nat.mul_le_mul_right y h
      omega
    have hy : 1 < y := by
      by_contra! h
      have := Nat.mul_le_mul_left x h
      omega
    rcases ih x hxm hx with hu | hd
    · exact Or.inl (up x m ⟨y, e.symm⟩ hu)
    rcases ih y hym hy with hu | he
    · exact Or.inl (up y m ⟨x, by rw [Nat.mul_comm, e]⟩ hu)
    rw [← e]
    exact join x y hx hy hd he

private lemma size_terms (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terms, List.length_cons, ih]

private lemma stable (r s t : ℕ) (hst : s ≤ t) (hr : r < s + 3) :
    (terms t).reverse.getD r 0 = (terms s).reverse.getD r 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, size_terms]
      omega)]
    exact ih

private lemma observed {m n : ℕ} (h : m ∈ terms n) :
    ∃ i ∈ {s : ℕ | 1 ≤ s}, a i = m := by
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem (List.mem_reverse.mpr h)
  refine ⟨r + 1, Nat.succ_pos r, ?_⟩
  rw [a, if_neg (by omega), Nat.add_sub_cancel]
  have h0 : r < n + 3 := by simpa [size_terms] using hr
  have e : (terms (r + 1)).reverse.getD r 0 = (terms n).reverse.getD r 0 := by
    rcases le_total n (r + 1) with ht | ht
    · exact stable r n (r + 1) ht h0
    · exact (stable r (r + 1) n ht (by omega)).symm
  rw [e, List.getD_eq_getElem _ _ hr, he]

private lemma grows {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

-- All values up to m that ever occur are already present in some finite prefix.
private lemma cutoff (m : ℕ) :
    ∃ N, ∀ z ≤ m, (∃ k, z ∈ terms k) → z ∈ terms N := by
  induction m with
  | zero =>
    by_cases h : ∃ n, 0 ∈ terms n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, fun z hz _ => by simpa [show z = 0 by omega] using hn⟩
    · exact ⟨0, fun z hz he => (h (by simpa [show z = 0 by omega] using he)).elim⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ n, m+1 ∈ terms n
    · obtain ⟨n, hn⟩ := h
      refine ⟨max N n, fun z hz he => ?_⟩
      rcases Nat.eq_or_lt_of_le hz with rfl | hl
      · exact grows (le_max_right N n) hn
      · exact grows (le_max_left N n) (hN z (by omega) he)
    · refine ⟨N, fun z hz he => ?_⟩
      have : z ≠ m+1 := fun e => h (e ▸ he)
      exact hN z (by omega) he

private lemma force {m n : ℕ} (hm : 0 < m)
    (hs : ∀ z ≤ m, (∃ k, z ∈ terms k) → z ∈ terms n)
    (P : ℕ → Prop) (hp : P m)
    (he : OMA.S_oeis_a387682.next (terms n) =
      sInf {z : ℕ | 0 < z ∧ z ∉ terms n ∧ P z}) : m ∈ terms n := by
  by_contra h
  let S := {z : ℕ | 0 < z ∧ z ∉ terms n ∧ P z}
  have hmem : m ∈ S := ⟨hm, h, hp⟩
  have hnew := Nat.sInf_mem (show S.Nonempty from ⟨m, hmem⟩)
  apply hnew.2.1
  refine hs (sInf S) (Nat.sInf_le hmem) ⟨n+1, ?_⟩
  rw [terms, he]
  exact List.mem_cons_self

private lemma member_le_history_sum {L : List ℕ} {v : ℕ} (hv : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at hv
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hv with rfl | h
    · omega
    · exact le_trans (ih h) (Nat.le_add_left _ _)

private lemma produced {v : ℕ} {N k : ℕ} (h : v ∈ terms k)
    (hv : (terms N).sum < v) :
    ∃ n ≥ N, OMA.S_oeis_a387682.next (terms n) = v := by
  induction k with
  | zero =>
    have := member_le_history_sum (grows (Nat.zero_le N) h)
    omega
  | succ k ih =>
    by_cases hk : k < N
    · have := member_le_history_sum (grows hk h)
      omega
    rw [terms] at h
    rcases List.mem_cons.mp h with e | ho
    · exact ⟨k, le_of_not_gt hk, e.symm⟩
    · exact ih ho

private lemma chosen {v : ℕ} (S : Set ℕ) (e : sInf S = v) (hv : 0 < v) : v ∈ S := by
  have ne : S.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty] at e
    omega
  exact e ▸ Nat.sInf_mem ne

private lemma recur_or (P Q : ℕ → Prop)
    (h : ∀ N : ℕ, ∃ n ≥ N, P n ∨ Q n) :
    (∀ N : ℕ, ∃ n ≥ N, P n) ∨ (∀ N : ℕ, ∃ n ≥ N, Q n) := by
  by_cases hp : ∀ N : ℕ, ∃ n ≥ N, P n
  · exact Or.inl hp
  right
  push Not at hp
  obtain ⟨M, hm⟩ := hp
  intro N
  obtain ⟨n, hn, he⟩ := h (max M N)
  exact ⟨n, (le_max_right ..).trans hn, he.resolve_left (hm n ((le_max_left ..).trans hn))⟩

-- Necessity uses no statistical assumptions: look at late occurrences of m^r.
lemma necessary (hs : OMA.R_oeis_a387682_R1.H3) : H1 ∧ H2 := by
  let U := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 1 0 < (terms n).getD 0 0 ∧
    ¬ Nat.Coprime m ((terms n).getD 0 0) ∧ ¬ Nat.Coprime m ((terms n).getD 1 0)
  let D := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 0 0 ≤ (terms n).getD 1 0 ∧
    Nat.Coprime m ((terms n).getD 0 0) ∧ Nat.Coprime m ((terms n).getD 1 0)
  have both (m : ℕ) (hm : 1 < m) : U m ∨ D m := by
    apply recur_or
    intro N
    let r := (terms N).sum + 1
    have hbig : (terms N).sum < m^r :=
      (Nat.lt_succ_self _).trans (Nat.lt_pow_self hm)
    have hp : 0 < m^r := by omega
    obtain ⟨k, hk, he⟩ := hs (show m^r ∈ {i : ℕ | 1 ≤ i} from hp)
    change 1 ≤ k at hk
    have mem : m^r ∈ terms k := by
      have hi : k - 1 < (terms k).reverse.length := by
        rw [List.length_reverse, size_terms]
        omega
      rw [← he, a, if_neg (by omega), List.getD_eq_getElem _ _ hi]
      exact List.mem_reverse.mp (List.getElem_mem _)
    obtain ⟨n, hn, e⟩ := produced mem hbig
    refine ⟨n, hn, ?_⟩
    rw [OMA.S_oeis_a387682.next] at e
    split at e
    · rename_i ha
      have h := (chosen _ e hp).2.2
      exact Or.inl ⟨ha, fun hc => (ne_of_gt h.1) (hc.pow_left r),
        fun hc => (ne_of_gt h.2) (hc.pow_left r)⟩
    · rename_i ha
      have h := (chosen _ e hp).2.2
      exact Or.inr ⟨le_of_not_gt ha, (Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).mp h.1,
        (Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).mp h.2⟩
  exact ⟨fun p hp => both p hp.one_lt, fun x y hx hy _ _ => both (x*y) (by nlinarith)⟩

theorem main : H1 → H2 → OMA.R_oeis_a387682_R1.H3 := by
  intro h j m hm
  change 1 ≤ m at hm
  by_cases ho : m = 1
  · exact observed (n := 0) (by simp [terms, ho])
  let U := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 1 0 < (terms n).getD 0 0 ∧
    ¬ Nat.Coprime m ((terms n).getD 0 0) ∧ ¬ Nat.Coprime m ((terms n).getD 1 0)
  let D := fun m : ℕ => ∀ N : ℕ, ∃ n ≥ N,
    (terms n).getD 0 0 ≤ (terms n).getD 1 0 ∧
    Nat.Coprime m ((terms n).getD 0 0) ∧ Nat.Coprime m ((terms n).getD 1 0)
  have up : ∀ x y, x ∣ y → U x → U y := by
    intro x y hd hu N
    obtain ⟨n, hn, he, hf, hg⟩ := hu N
    exact ⟨n, hn, he, fun h' => hf (h'.of_dvd_left hd), fun h' => hg (h'.of_dvd_left hd)⟩
  obtain ⟨N, hN⟩ := cutoff m
  have stay (n : ℕ) (hn : N ≤ n) (z : ℕ) (hz : z ≤ m) (he : ∃ k, z ∈ terms k) :=
    grows hn (hN z hz he)
  rcases lift_test U D h j up m (by omega) with hu | hd
  · obtain ⟨n, hn, he, hf, hg⟩ := hu N
    have gt (v : ℕ) (hc : ¬ Nat.Coprime m v) : 1 < Nat.gcd m v := by
      have := Nat.gcd_pos_of_pos_left v hm
      change Nat.gcd m v ≠ 1 at hc
      omega
    apply observed (n := n)
    exact force hm (stay n hn) (fun z => 1 < Nat.gcd z ((terms n).getD 0 0) ∧
      1 < Nat.gcd z ((terms n).getD 1 0)) ⟨gt _ hf, gt _ hg⟩ (by
        rw [OMA.S_oeis_a387682.next, if_pos he])
  · obtain ⟨n, hn, he, hf, hg⟩ := hd N
    apply observed (n := n)
    exact force hm (stay n hn) (fun z => Nat.gcd z ((terms n).getD 0 0) = 1 ∧
      Nat.gcd z ((terms n).getD 1 0) = 1) ⟨hf, hg⟩ (by
        rw [OMA.S_oeis_a387682.next, if_neg (not_lt.mpr he)])

end
end OMA.R_oeis_a387682_R1_H3_R1
