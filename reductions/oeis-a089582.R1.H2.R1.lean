import OMAReductions.R_oeis_a089582_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a089582_R1_H2_R1
open Finset OMA.S_oeis_a089582
open scoped Classical
noncomputable section


-- Parity argument adapted from @lukisp2's A089582 board note.
private lemma prime_tail (j : ℕ) (hj : 1 ≤ j) :
    Nat.nth Nat.Prime j % 2 = 1 := by
  have inf := Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime
  have hp : Nat.Prime (Nat.nth Nat.Prime j) := Nat.nth_mem_of_infinite inf j
  have lt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime j := Nat.nth_strictMono inf hj
  rw [Nat.nth_prime_zero_eq_two] at lt
  exact hp.eq_two_or_odd.resolve_left lt.ne'

private lemma tail (k j : ℕ) (hj : 1 ≤ j) : d (k+1) j % 2 = 0 := by
  induction k generalizing j with
  | zero =>
    have a := prime_tail j hj
    have b := prime_tail (j+1) (by omega)
    simp only [d, differences]
    omega
  | succ k ih =>
    have a := ih j hj
    have b := ih (j+1) (by omega)
    rw [d, differences]
    omega

/-- Small starting columns are controlled at a single finite checkpoint. -/
def H1 : Prop :=
  d 100 0 = 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 100 → d 100 j ≤ 2

/-- An upper bound for the initial gaps. -/
def H2 : Prop :=
  ∀ m : ℕ, 100 < m → d 1 m ≤ 3*m.sqrt

/-- On a path of large entries, the smaller parents must collectively
contribute this much. Only the first half of the distance to the edge is used.
No maximality or primality test on the path is required. -/
def H3 : Prop :=
  ∀ (m : ℕ) (f : ℕ → ℕ), 100 < m → f 0 = m →
    (∀ t < m/2, (f t = f (t+1) ∨ f t = f (t+1)+1) ∧ 2 < d (t+1) (f t)) →
    3*m.sqrt ≤ 2 + ∑ t ∈ range (m/2),
      min (d (t+1) (f (t+1))) (d (t+1) (f (t+1)+1))

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a089582_R1.H2 := by
  intro base gap charge
  have bounded (k : ℕ) (hk : 100 ≤ k) : d k 1 ≤ 2 := by
    by_contra! bad
    -- f t is the column in row t+1. Build this path from the bottom up.
    have trace (n : ℕ) (j : ℕ) (hj : 1 ≤ j) (h : 2 < d (n+1) j) :
        ∃ f : ℕ → ℕ, f n = j ∧ (∀ t ≤ n, 1 ≤ f t ∧ 2 < d (t+1) (f t)) ∧
          ∀ t < n, (f t = f (t+1) ∨ f t = f (t+1)+1) ∧
            d (t+1) (f t) = d (t+2) (f (t+1)) +
              min (d (t+1) (f (t+1))) (d (t+1) (f (t+1)+1)) := by
      induction n generalizing j with
      | zero =>
        exact ⟨fun _ => j,rfl,fun _ ht => by obtain rfl := Nat.eq_zero_of_le_zero ht; exact ⟨hj,h⟩,
          fun _ ht => by omega⟩
      | succ n ih =>
        obtain ⟨u,hu,eq⟩ : ∃ u : ℕ, (u = j ∨ u = j+1) ∧
            d (n+1) u = d (n+2) j + min (d (n+1) j) (d (n+1) (j+1)) := by
          rw [show d (n+2) j = Int.natAbs ((d (n+1) (j+1) : ℤ) - d (n+1) j) by rfl]
          by_cases le : d (n+1) j ≤ d (n+1) (j+1)
          · exact ⟨j+1,Or.inr rfl,by omega⟩
          · exact ⟨j,Or.inl rfl,by omega⟩
        change 2 < d (n+2) j at h
        obtain ⟨g,endg,good,step⟩ := ih u (by omega) (by omega)
        let f := fun t : ℕ => if t ≤ n then g t else j
        have fin : f (n+1) = j := if_neg (by omega)
        refine ⟨f,fin,?_,?_⟩
        · intro t ht
          by_cases lo : t ≤ n
          · simpa [f,lo] using good t lo
          · obtain rfl : t = n+1 := by omega
            rw [fin]
            exact ⟨hj,h⟩
        · intro t ht
          by_cases lo : t < n
          · simpa [f,lo.le,show t+1 ≤ n by omega] using step t lo
          · have et : t = n := by omega
            subst t
            rw [fin,show f n = u by simpa [f] using endg]
            exact ⟨hu,eq⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨f,fin,good,step⟩ := trace n 1 (by decide) bad
    have loc (t : ℕ) (ht : t ≤ n) : f t ≤ f 0 ∧ f 0 ≤ f t + t := by
      induction t with
      | zero => simp
      | succ t ih =>
        have := ih (by omega)
        have := (step t (by omega)).1
        omega
    let m := f 0
    have lg : 100 < m := by
      have := loc 99 (by omega)
      obtain ⟨lo,hi⟩ := good 99 (by omega)
      by_contra! small
      exact hi.not_ge (base.2 _ lo (by change f 0 ≤ 100 at small; omega))
    have far : m/2 ≤ n := by
      have := loc n le_rfl
      dsimp [m]
      omega
    let w := fun t : ℕ => min (d (t+1) (f (t+1))) (d (t+1) (f (t+1)+1))
    have cost (t : ℕ) (ht : t ≤ n) :
        d 1 m = d (t+1) (f t) + ∑ u ∈ range t, w u := by
      induction t with
      | zero => simp [m]
      | succ t ih =>
        have eq := (step t (by omega)).2
        change d (t+1) (f t) = d (t+2) (f (t+1)) + w t at eq
        rw [sum_range_succ, ih (by omega),eq]
        change d (t+2) (f (t+1)) + w t + _ = d (t+2) (f (t+1)) + _
        ac_rfl
    have lower : 3*m.sqrt ≤ 2 + ∑ t ∈ range (m/2), w t :=
      charge m f lg rfl fun t ht => ⟨(step t (by omega)).1,(good t (by omega)).2⟩
    have := gap m lg
    have := cost _ far
    have := (good _ far).2
    omega
  have edge (k : ℕ) (hk : 100 ≤ k) : d k 0 = 1 := by
    induction k, hk using Nat.le_induction with
    | base => exact base.1
    | succ k hk ih =>
      have b := bounded k hk
      have e : d k 1 % 2 = 0 := by
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact tail l 1 le_rfl
      rw [d,differences,ih]
      change Int.natAbs ((d k 1 : ℤ) - 1) = 1
      rcases (show d k 1 = 0 ∨ d k 1 = 2 by omega) with h|h <;> rw [h] <;> decide
  exact fun k hk => edge k (by omega)

end
end OMA.R_oeis_a089582_R1_H2_R1
