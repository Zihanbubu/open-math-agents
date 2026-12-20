import OMAReductions.R_oeis_a303595_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a303595_R1_H1_R1
open Finset OMA.S_oeis_a303595
open scoped Classical
noncomputable section

/- Separate the arithmetic of sparse bit flips from coverage of
   thin sets. H2 permits exceptions for every fixed weight, and
   infinitely many exceptions in all. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Prime ∧ hamming p q ≤ 2

def H2 : Prop :=
  ∀ w : ℕ, ∃ B : ℕ, ∀ q : ℕ, B < q → q.Prime →
    (Nat.digits 2 q).sum ≤ w → ∃ n : ℕ, (terms n).headD 0 = q

lemma weight_xor (x y : ℕ) :
    (Nat.digits 2 (x ^^^ y)).sum ≤ (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : x ^^^ y = 0
    · simp [hz]
    have h := ih (x/2) (Nat.div_lt_self (by omega) (by decide)) (y/2)
    rw [Nat.digits_def' one_lt_two (Nat.pos_of_ne_zero hz),
        Nat.digits_def' one_lt_two (Nat.pos_of_ne_zero hx),
        Nat.digits_def' one_lt_two (Nat.pos_of_ne_zero hy),
        List.sum_cons, List.sum_cons, List.sum_cons, Nat.xor_div_two, Nat.xor_mod_two_eq]
    omega

lemma keep {x n m : ℕ} (hn : n ≤ m) (hx : x ∈ terms n) : x ∈ terms m := by
  induction hn with
  | refl => exact hx
  | step _ ih => exact List.mem_cons_of_mem _ ih

-- Every bounded part of the visited set stabilizes in finite time.
lemma stable (p : ℕ) :
    ∃ N : ℕ, ∀ x : ℕ, x ≤ p → ∀ n, x ∈ terms n → x ∈ terms N := by
  suffices ∀ k : ℕ, ∃ N : ℕ, ∀ x : ℕ, x < k → ∀ n, x ∈ terms n → x ∈ terms N by
    obtain ⟨N,hN⟩ := this (p+1)
    exact ⟨N, fun x hx => hN x (Nat.lt_succ_of_le hx)⟩
  intro k
  induction k with
  | zero => exact ⟨0,fun x h => by omega⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases hk : ∃ n, k ∈ terms n
    · obtain ⟨m,hm⟩ := hk
      refine ⟨max N m, ?_⟩
      intro x hx n hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | rfl
      · exact keep (le_max_left _ _) (hN x h n hn)
      · exact keep (le_max_right _ _) hm
    · refine ⟨N, ?_⟩
      intro x hx n hn
      exact hN x (lt_of_le_of_ne (by omega) (by rintro rfl; exact hk ⟨n,hn⟩)) n hn

-- Even a walk that sometimes has an empty choice set satisfies this:
-- an omitted prime itself certifies nonemptiness at every neighbor.
lemma omitted (p : ℕ) (hp : p.Prime) (miss : ∀ n, p ∉ terms n) :
    ∃ B : ℕ, ∀ n, hamming p ((terms n).headD 0) ≤ 2 → (terms n).headD 0 ≤ B := by
  obtain ⟨N,hN⟩ := stable p
  refine ⟨(terms N).sum, ?_⟩
  intro n near
  by_cases h : n ≤ N
  · apply List.le_sum_of_mem
    apply keep h
    cases n <;> simp [terms]
  let S := {x : ℕ | x.Prime ∧ x ∉ terms n ∧ hamming x ((terms n).headD 0) ≤ 2}
  have hS : p ∈ S := ⟨hp,miss n,near⟩
  have hv : sInf S ∈ S := Nat.sInf_mem ⟨p,hS⟩
  have ht : sInf S ∈ terms (n+1) := List.mem_cons.mpr (Or.inl rfl)
  exact False.elim (hv.2.1 (keep (by omega : N ≤ n) (hN _ (Nat.sInf_le hS) _ ht)))

theorem main : H1 → H2 → OMA.R_oeis_a303595_R1.H1 := by
  intro h1 h2 n _
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hit : ∃ i, 1 ≤ i ∧ A294994 i = prime n := by
    by_contra bad
    have miss : ∀ m, prime n ∉ terms m := by
      intro m
      induction m with
      | zero =>
        intro hm
        have he : prime n = 2 := by simpa [terms] using hm
        exact bad ⟨1,le_rfl,he.symm⟩
      | succ m ih =>
        intro hm
        rcases List.mem_cons.mp hm with e | h
        · exact bad ⟨m+2,by omega,e.symm⟩
        · exact ih h
    have gt : 2 < prime n := lt_of_le_of_ne hp.two_le
      (fun h => miss 0 (by simp [terms,← h]))
    obtain ⟨B,hB⟩ := omitted _ hp miss
    obtain ⟨C,hC⟩ := h2 ((Nat.digits 2 (prime n)).sum + 2)
    obtain ⟨q,hq,pr,near⟩ := h1 _ hp gt (max B C)
    have hw := weight_xor (prime n) (prime n ^^^ q)
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hw
    obtain ⟨m,rfl⟩ := hC q (by omega) pr (hw.trans (by unfold hamming at near; omega))
    exact (not_lt_of_ge (hB m near)) (lt_of_le_of_lt (le_max_left _ _) hq)
  change (1 : ℤ) ≤ a n
  rw [a, dif_pos hit]
  exact_mod_cast (Nat.find_spec hit).1

end
end OMA.R_oeis_a303595_R1_H1_R1
