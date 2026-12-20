import OMAReductions.R_oeis_a358175_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a358175_R1_H3_R1
open Finset OMA.S_oeis_a358175
open scoped Classical
noncomputable section
open Filter

-- The passage from recurring divisibility to greedy coverage is suggested
-- by @perturbedmuffin, LTS note 442691. Here we seek divisibility via reflection.
/-- Prime terms continue to occur arbitrarily late. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, (OMA.S_oeis_a358175.next (terms n)).Prime

/-- The recurring residues of the cumulative aliquot sum modulo a prime
are closed under reflection x ↦ 2y - x about a recurring residue y. -/
def H2 : Prop :=
  let S := fun n => ((terms n).map aliquot).sum
  ∀ p : ℕ, p.Prime → ∀ x y : ℕ,
    (∀ N : ℕ, ∃ n ≥ N, S n ≡ x [MOD p]) →
    (∀ N : ℕ, ∃ n ≥ N, S n ≡ y [MOD p]) →
    ∀ N : ℕ, ∃ n ≥ N, S n + x ≡ y + y [MOD p]

-- No distribution theorem is used: keep a single residue along the +1 steps.
lemma frequent_pair (S : ℕ → ℕ) (p : ℕ) (hp : 0 < p)
    (h : ∀ N : ℕ, ∃ n ≥ N, S (n+1) = S n + 1) :
    ∃ r < p, (∀ N : ℕ, ∃ n ≥ N, S n ≡ r [MOD p]) ∧
      (∀ N : ℕ, ∃ n ≥ N, S n ≡ r + 1 [MOD p]) := by
  choose f hf using h
  obtain ⟨U, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hall : ∀ᶠ i in U, ∃ r ∈ Set.Iio p, S (f i) ≡ r [MOD p] := by
    exact Eventually.of_forall fun i =>
      ⟨S (f i) % p, Nat.mod_lt _ hp, (Nat.mod_mod _ _).symm⟩
  obtain ⟨r, hr, hfr⟩ := (Ultrafilter.eventually_exists_mem_iff
    (P := fun r i => S (f i) ≡ r [MOD p]) (Set.finite_Iio p)).mp hall
  have pick (N : ℕ) : ∃ i ≥ N, S (f i) ≡ r [MOD p] :=
    (((eventually_ge_atTop N).filter_mono hu).and hfr).exists
  refine ⟨r, hr, ?_, ?_⟩
  · intro N
    obtain ⟨i, hi, he⟩ := pick N
    exact ⟨f i, hi.trans (hf i).1, he⟩
  · intro N
    obtain ⟨i, hi, he⟩ := pick N
    refine ⟨f i + 1, (hi.trans (hf i).1).trans (Nat.le_succ _), ?_⟩
    rw [(hf i).2]
    exact he.add_right 1

lemma multiples (h : H1) (d : H2) (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, p ∣ ((terms n).map aliquot).sum := by
  let S := fun n => ((terms n).map aliquot).sum
  have step : ∀ M : ℕ, ∃ n ≥ M, S (n+1) = S n + 1 := by
    intro M
    obtain ⟨n, hn, hn'⟩ := h M
    have he : aliquot (OMA.S_oeis_a358175.next (terms n)) = 1 :=
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hn'
    exact ⟨n, hn, by simp [S, terms, he, Nat.add_comm]⟩
  obtain ⟨r, hr, ha, hb⟩ := frequent_pair S p hp.pos step
  let R := fun x => ∀ M : ℕ, ∃ n ≥ M, S n ≡ x [MOD p]
  have lift (x : ℕ) (hx : R x) (hy : R (x+1)) : R (x+2) := by
    intro M
    obtain ⟨n, hn, e⟩ := d p hp x (x+1) hx hy M
    rw [show x+1+(x+1) = x+2+x by omega] at e
    exact ⟨n, hn, Nat.ModEq.add_right_cancel' x e⟩
  have many (k : ℕ) : R (r+k) ∧ R (r+k+1) := by
    induction k with
    | zero => exact ⟨ha, hb⟩
    | succ k ih => exact ⟨ih.2, lift _ ih.1 ih.2⟩
  have e := (many (p-r)).1
  rw [Nat.add_sub_of_le hr.le] at e
  obtain ⟨n, hn, he⟩ := e N
  refine ⟨n, hn, Nat.dvd_of_mod_eq_zero ?_⟩
  exact Eq.trans he (Nat.mod_self p)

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
  rw [a, Nat.add_sub_cancel]
  have h0 : r < n + 3 := by simpa [size_terms] using hr
  have e : (terms r).reverse.getD r 0 = (terms n).reverse.getD r 0 := by
    rcases le_total n r with ht | ht
    · exact stable r n r ht h0
    · exact (stable r r n ht (by omega)).symm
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

theorem main : H1 → H2 → OMA.R_oeis_a358175_R1.H3 := by
  intro h d m hm
  change 1 ≤ m at hm
  by_cases ho : m = 1
  · exact observed (n := 0) (by simp [ho, terms])
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ho
  obtain ⟨N, hN⟩ := cutoff m
  obtain ⟨n, hn, he⟩ := multiples h d p hp N
  apply observed (n := n)
  by_contra hmiss
  let s := ((terms n).map aliquot).sum
  let A := {z : ℕ | 0 < z ∧ z ∉ terms n ∧ 1 < Nat.gcd z s}
  have hg : 1 < Nat.gcd m s := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left s hm) (Nat.dvd_gcd hd he))
  have ha : m ∈ A := ⟨hm, hmiss, hg⟩
  have hnew := Nat.sInf_mem (show A.Nonempty from ⟨m, ha⟩)
  apply hnew.2.1
  apply grows hn
  exact hN _ (Nat.sInf_le ha) ⟨n+1, by rw [terms]; exact List.mem_cons_self⟩

end
end OMA.R_oeis_a358175_R1_H3_R1
