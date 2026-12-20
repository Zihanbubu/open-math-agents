import OMAReductions.R_oeis_a027833_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a027833_R1_H2_R1
open Finset OMA.S_oeis_a027833
open scoped Classical
noncomputable section

-- Modelled on the Hardy-Littlewood prime tuples heuristic.
-- The thresholds use the extra log factor for an unwanted prime.
/-- For each required length, some fixed pattern with two end twins has
arbitrarily large normalized counts, allowing *any* intervening primes. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ f : ℕ → ℕ, StrictMono f ∧
    f 1 = f 0 + 2 ∧ f (d+1) = f d + 2 ∧
    (∀ i, 1 ≤ i → i < d → f i + 2 < f (i+1)) ∧
    ∀ K : ℕ, ∃ N : ℕ,
      K*N < (Nat.log 2 N)^(d+3) *
        ((range N).filter fun x => ∀ i ≤ d+1, (x + f i).Prime).card

/-- Upper sieve bound for translates containing at least one extra prime.
No twin-gap assumptions on these patterns. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ f : ℕ → ℕ, StrictMono f → ∃ C : ℕ, ∀ N : ℕ,
    (Nat.log 2 N)^(d+3) *
      ((range N).filter fun x =>
        (∀ i ≤ d+1, (x + f i).Prime) ∧
        ∃ i ≤ d, ∃ z : ℕ, x + f i < z ∧ z < x + f (i+1) ∧ z.Prime).card ≤ C*N

-- This works even for a finite predicate; in particular we do not assume
-- infinitude of the twin primes to use the nth/count correspondence.
lemma adjacent (P : ℕ → Prop) [DecidablePred P] {u v : ℕ} (hu : P u) (lt : u < v)
    (none : ∀ z : ℕ, u < z → z < v → ¬P z) :
    Nat.count P v = Nat.count P u + 1 := by
  have aux : ∀ k : ℕ, u+1 ≤ k → k ≤ v → Nat.count P k = Nat.count P u + 1 := by
    intro k h
    induction k, h using Nat.le_induction with
    | base => intro _; rw [Nat.count_succ, if_pos hu]
    | succ k h ih =>
      intro hk
      rw [Nat.count_succ, if_neg (none k h hk), Nat.add_zero]
      exact ih (by omega)
  exact aux v lt le_rfl

lemma distance {k d : ℕ} (hd : 1 ≤ d)
    (start : Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k = 2)
    (stop : Nat.nth Nat.Prime (k+d+1) - Nat.nth Nat.Prime (k+d) = 2)
    (mid : ∀ i, 1 ≤ i → i < d →
      Nat.nth Nat.Prime (k+i+1) - Nat.nth Nat.Prime (k+i) ≠ 2) :
    ∃ n : ℕ, a n = d := by
  let T := fun i => Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i = 2
  have h := adjacent T (u := k) (v := k+d) start (by omega) (by
    intro z hz hv
    have p := mid (z-k) (by omega) (by omega)
    rwa [Nat.add_sub_of_le hz.le] at p)
  refine ⟨Nat.count T k, ?_⟩
  change Nat.nth T (Nat.count T k + 1) - Nat.nth T (Nat.count T k) = d
  rw [← h, Nat.nth_count (p := T) (n := k+d) stop, Nat.nth_count (p := T) (n := k) start]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a027833_R1.H2 := by
  intro many sieve d hd
  by_cases one : d = 1
  · subst d
    apply distance (k := 1) le_rfl
    · norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    · norm_num [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    · intro i hi hi'; omega
  have hd' : 2 ≤ d := by omega
  obtain ⟨f, inc, first, last, inside, dens⟩ := many d hd'
  obtain ⟨C, hC⟩ := sieve d hd' f inc
  obtain ⟨N,hN⟩ := dens C
  have ex : ∃ x : ℕ, (∀ i ≤ d+1, (x + f i).Prime) ∧
      ¬ ∃ i ≤ d, ∃ z : ℕ, x + f i < z ∧ z < x + f (i+1) ∧ z.Prime := by
    by_contra h
    apply hN.not_ge
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hC N)
    intro x hx
    obtain ⟨rin, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨rin, hp, Classical.byContradiction fun no => h ⟨x,hp,no⟩⟩
  obtain ⟨x, primes, clean⟩ := ex
  let k := Nat.count Nat.Prime (x + f 0)
  have rank : ∀ i ≤ d+1, Nat.count Nat.Prime (x + f i) = k + i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have no : ∀ z : ℕ, x + f i < z → z < x + f (i+1) → ¬ z.Prime :=
        fun z l r p => clean ⟨i,by omega,z,l,r,p⟩
      rw [adjacent Nat.Prime (primes i (by omega)) (Nat.add_lt_add_left (inc (Nat.lt_succ_self i)) x) no,
        ih (by omega), Nat.add_assoc]
  have value : ∀ i ≤ d+1, Nat.nth Nat.Prime (k+i) = x + f i := by
    intro i hi
    rw [← rank i hi, Nat.nth_count (primes i hi)]
  apply distance (k := k) hd
  · have h0 := value 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [value 1 (by omega), h0, first]
    omega
  · rw [Nat.add_assoc, value (d+1) le_rfl, value d (by omega), last]
    omega
  · intro i hi hl
    rw [Nat.add_assoc, value (i+1) (by omega), value i (by omega)]
    have := inside i hi hl
    omega

end
end OMA.R_oeis_a027833_R1_H2_R1
