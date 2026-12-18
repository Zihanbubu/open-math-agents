import OMAReductions.R_oeis_a375281_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a375281_R1_H1_R1
open Finset OMA.S_oeis_a375281
open scoped Classical
noncomputable section

open Nat OMA.R_oeis_a375281_R1

/- The missing-support product extends the complement comparison of
@jh005479-sudo and the discussion by @koganei (desk #804386, #2491789).
Here we use a whole interval of multipliers at an external prime cutoff,
and only **finite** paths, with an explicit alphabet and length bound.
The extension / greedy lemmas are from @MBimrose's imported R1. -/

/-- When the holes outnumber the support, a complete arithmetic progression
of length p must not have been visited. No rank test on its terms. -/
def H1 : Prop :=
  ∀ (p n : ℕ) (a : ℕ → ℕ), p.Prime →
    (a 0 = 1 ∧ n ≤ primorial (2*p) ∧
      (∀ i ≤ n, 0 < a i ∧ a i ≤ primorial (2*p) ∧ a i ≠ p ∧
        (a i).primeFactors ⊆ primesLE p) ∧
      (∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j) ∧
      (∀ i < n, Adj (a i) (a (i+1)) ∧
        ∀ b, 0 < b → b < a (i+1) → Adj (a i) b → ∃ j ≤ i, a j = b)) →
    let S := (a n).primeFactors
    let M := primesLE p \ S
    S.card < M.card →
    ∃ t ∈ Icc 1 p, ∀ j ≤ n, a j ≠ (∏ q ∈ M, q) * t

/-- At and above half rank only the multipliers which add exactly
|S|-|M| new factors to M are discarded. -/
def H2 : Prop :=
  ∀ (p n : ℕ) (a : ℕ → ℕ), p.Prime →
    (a 0 = 1 ∧ n ≤ primorial (2*p) ∧
      (∀ i ≤ n, 0 < a i ∧ a i ≤ primorial (2*p) ∧ a i ≠ p ∧
        (a i).primeFactors ⊆ primesLE p) ∧
      (∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j) ∧
      (∀ i < n, Adj (a i) (a (i+1)) ∧
        ∀ b, 0 < b → b < a (i+1) → Adj (a i) b → ∃ j ≤ i, a j = b)) →
    let S := (a n).primeFactors
    let M := primesLE p \ S
    M.card ≤ S.card →
    ∃ t ∈ Icc 1 p, (M ∪ t.primeFactors).card ≠ S.card ∧
      ∀ j ≤ n, a j ≠ (∏ q ∈ M, q) * t

lemma first_one {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 0 = 1 := by
  obtain ⟨f,hf,he⟩ := exists_valid_extension 0 (fun _ => 1)
    (by simp) (by intros; omega) (by simp)
  refine le_antisymm ?_ (ha.1.1 0)
  rw [ha.2 0]
  exact Nat.sInf_le ⟨f,hf,by simp,he 0 le_rfl⟩

lemma forced {a : ℕ → ℕ} (ha : IsLexEarliest a) {i b : ℕ}
    (hb : 0 < b) (lt : b < a (i+1)) (adj : Adj (a i) b) :
    ∃ j ≤ i, a j = b := by
  by_contra! bad
  exact (not_le_of_gt lt) (next_le_of_adj_unused ha hb adj bad)

lemma bounded {a : ℕ → ℕ} (ha : IsLexEarliest a) {p n : ℕ} (hp : p.Prime)
    (sub : ∀ i ≤ n, (a i).primeFactors ⊆ primesLE p)
    (absent : ∀ i ≤ n, a i ≠ p) :
  a 0 = 1 ∧ n ≤ primorial (2*p) ∧
  (∀ i ≤ n, 0 < a i ∧ a i ≤ primorial (2*p) ∧ a i ≠ p ∧
    (a i).primeFactors ⊆ primesLE p) ∧
  (∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j) ∧
  (∀ i < n, Adj (a i) (a (i+1)) ∧
    ∀ b, 0 < b → b < a (i+1) → Adj (a i) b → ∃ j ≤ i, a j = b) := by
  obtain ⟨q,hq,hpq,hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have big : q ∈ primesLE (2*p) := mem_primesLE.mpr ⟨hq2,hq⟩
  have small (i) (hi : i ≤ n) : q ∉ (a i).primeFactors :=
    fun h => hpq.not_ge (mem_primesLE.mp (sub i hi h)).1
  have bd : ∀ i ≤ n, a i ≤ primorial (2*p) := by
    rintro (_|i) hi
    · rw [first_one ha]; exact primorial_pos _
    have si : (a i).primeFactors ⊆ primesLE (2*p) := by
      intro x hx
      obtain ⟨le,pr⟩ := mem_primesLE.mp (sub i (by omega) hx)
      exact mem_primesLE.mpr ⟨by omega,pr⟩
    apply next_le_of_adj_unused ha (primorial_pos _)
    · constructor
      · rw [primeFactors_primorial]
        exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨si, fun e => small i (by omega) (e.symm ▸ big)⟩)).ne
      · refine ⟨2*p, rad_mul_of_union (ha.1.1 i).ne' (primorial_ne_zero _) ?_⟩
        rw [primeFactors_primorial, union_eq_right.mpr si]
    · intro j hj e
      apply small j (by omega)
      rw [e, primeFactors_primorial]
      exact big
  refine ⟨first_one ha, ?_, fun i hi => ⟨ha.1.1 _, bd i hi, absent i hi, sub i hi⟩,
    fun _ _ _ _ h => ha.1.2.1 h, fun i _ => ⟨ha.1.2.2 i, fun _ => forced ha⟩⟩
  have incl : (range (n+1)).image a ⊆ range (primorial (2*p)+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (bd i (Nat.le_of_lt_succ (mem_range.mp hi))))
  have card := card_le_card incl
  rw [card_image_of_injective _ ha.1.2.1, card_range, card_range] at card
  omega

theorem main : H1 → H2 → OMA.R_oeis_a375281_R1.H1 := by
  intro thin thick a ha n r hr p hp hpr
  by_contra! absent
  have sub : ∀ k ≤ n, ∀ j ≤ k, (a j).primeFactors ⊆ primesLE p := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      obtain rfl : j = 0 := by omega
      rw [first_one ha]
      simp
    | succ i ih =>
      intro hi k hk
      have prev := ih (by omega)
      rcases (Nat.le_succ_iff.mp hk) with hk'|rfl
      · exact prev k hk'
      have path := bounded ha hp (n := i) prev (fun j hj => absent j (by omega))
      let S := (a i).primeFactors
      let M := primesLE p \ S
      let d := ∏ q ∈ M, q
      have ticket : ∃ t ∈ Icc 1 p, (M ∪ t.primeFactors).card ≠ S.card ∧
          ∀ j ≤ i, a j ≠ d*t := by
        rcases lt_or_ge S.card M.card with h|h
        · obtain ⟨t,ht,hu⟩ := thin p i a hp path h
          exact ⟨t,ht,(h.trans_le (card_le_card subset_union_left)).ne',hu⟩
        · exact thick p i a hp path h
      obtain ⟨t,ht,rank,fresh⟩ := ticket
      obtain ⟨lo,up⟩ := mem_Icc.mp ht
      have pm : ∀ q ∈ M, Nat.Prime q :=
        fun _ h => (mem_primesLE.mp (mem_sdiff.mp h).1).2
      have dp : 0 < d := prod_pos fun q h => (pm q h).pos
      have df : d.primeFactors = M := Nat.primeFactors_prod pm
      have ts : t.primeFactors ⊆ primesLE p := fun _ h =>
        mem_primesLE.mpr ⟨(le_of_mem_primeFactors h).trans up,prime_of_mem_primeFactors h⟩
      have pos : 0 < d*t := mul_pos dp lo
      have adj : Adj (a i) (d*t) := by
        constructor
        · rw [Nat.primeFactors_mul dp.ne' (show t ≠ 0 by omega), df]
          exact Ne.symm rank
        · refine ⟨p, rad_mul_of_union (ha.1.1 i).ne' pos.ne' ?_⟩
          rw [Nat.primeFactors_mul dp.ne' (show t ≠ 0 by omega), df, ← union_assoc,
            union_sdiff_of_subset (prev i le_rfl), union_eq_left.mpr ts]
      have upper := next_le_of_adj_unused ha pos adj fresh
      intro x hx
      refine mem_primesLE.mpr ⟨?_,prime_of_mem_primeFactors hx⟩
      by_contra! large
      obtain ⟨b,hb⟩ := (ha.1.2.2 i).2
      unfold rad at hb
      rw [Nat.primeFactors_mul (ha.1.1 i).ne' (ha.1.1 (i+1)).ne'] at hb
      have eq := congrArg Nat.primeFactors hb
      rw [Nat.primeFactors_prod (fun q h => (mem_union.mp h).elim
        Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors),primeFactors_primorial] at eq
      have xb : x ≤ b := (mem_primesLE.mp (eq ▸ mem_union_right (a i).primeFactors hx : x ∈ primesLE b)).1
      have subM : insert x M ⊆ (a (i+1)).primeFactors := by
        intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact hx
        obtain ⟨m,o⟩ := mem_sdiff.mp h
        obtain ⟨le,pr⟩ := mem_primesLE.mp m
        have hyb : y ∈ primesLE b := mem_primesLE.mpr ⟨by omega,pr⟩
        rw [← eq] at hyb
        exact (mem_union.mp hyb).resolve_left o
      have div := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ subM)
        (a (i+1)).prod_primeFactors_dvd
      rw [prod_insert (show x ∉ M from fun h =>
        large.not_ge (mem_primesLE.mp (mem_sdiff.mp h).1).1)] at div
      have lower : x*d ≤ a (i+1) := Nat.le_of_dvd (ha.1.1 _) div
      rw [mul_comm x] at lower
      exact (Nat.mul_lt_mul_of_pos_left (up.trans_lt large) dp).not_ge (lower.trans upper)
  exact hpr.not_ge (mem_primesLE.mp (sub n le_rfl n le_rfl hr)).1

end
end OMA.R_oeis_a375281_R1_H1_R1
