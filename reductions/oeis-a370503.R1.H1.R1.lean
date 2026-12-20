import OMAReductions.R_oeis_a370503_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a370503_R1_H1_R1
open Finset OMA.S_oeis_a370503
open scoped Classical
noncomputable section

-- 6867 = 9 * 7 * 109 and 6868 = 4 * 101 * 17.
-- Keeping 4p-9r = 341 fixed produces two linear and two quadratic forms.
/-- The product of the two separate counts grows faster than N on a subsequence. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, K < N ∧
    let A := (range N).filter fun t => (101 + 6138*t).Prime ∧ (7 + 2728*t).Prime
    let B := (range N).filter fun t =>
      (17 + 7254*t + 245520*t^2).Prime ∧ (109 + 10664*t + 245520*t^2).Prime
    K*N < A.card * B.card

/-- A lower correlation bound for the two pairs of primality events. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ N : ℕ,
    let A := (range N).filter fun t => (101 + 6138*t).Prime ∧ (7 + 2728*t).Prime
    let B := (range N).filter fun t =>
      (17 + 7254*t + 245520*t^2).Prime ∧ (109 + 10664*t + 245520*t^2).Prime
    A.card * B.card ≤ D * N * (A ∩ B).card

lemma joint (h₁ : H1) (h₂ : H2) (M : ℕ) :
    ∃ t ≥ M, (101 + 6138*t).Prime ∧ (7 + 2728*t).Prime ∧
      (17 + 7254*t + 245520*t^2).Prime ∧ (109 + 10664*t + 245520*t^2).Prime := by
  obtain ⟨D, hD⟩ := h₂
  obtain ⟨N, _, hN⟩ := h₁ (D*M)
  let A := (range N).filter fun t => (101 + 6138*t).Prime ∧ (7 + 2728*t).Prime
  let B := (range N).filter fun t =>
    (17 + 7254*t + 245520*t^2).Prime ∧ (109 + 10664*t + 245520*t^2).Prime
  have h : D*M*N < D*N*(A ∩ B).card := lt_of_lt_of_le hN (hD N)
  by_contra hn
  have sub : A ∩ B ⊆ range M := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    exact mem_range.mpr (lt_of_not_ge fun e =>
      hn ⟨t,e,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,(mem_filter.mp hb).2⟩)
  have le : (A ∩ B).card ≤ M := (card_le_card sub).trans (card_range M).le
  exact h.not_ge ((Nat.mul_le_mul_left _ le).trans_eq (by ring))

lemma add_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sopfr (a*b) = sopfr a + sopfr b ∧ Omega (a*b) = Omega a + Omega b := by
  have h := Nat.perm_primeFactorsList_mul ha.ne' hb.ne'
  exact ⟨by simpa [sopfr] using h.sum_eq, by simpa [Omega] using h.length_eq⟩

lemma eval_pair {a p q : ℕ} (ha : 0 < a) (hp : p.Prime) (hq : q.Prime) :
    sopfr (a*p*q) = sopfr a + p + q ∧ Omega (a*p*q) = Omega a + 1 + 1 := by
  obtain ⟨e,f⟩ := add_pair (Nat.mul_pos ha hp.pos) hq.pos
  obtain ⟨g,h⟩ := add_pair ha hp.pos
  rw [g] at e
  rw [h] at f
  simpa only [sopfr, Omega, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq,
    List.sum_singleton, List.length_singleton] using And.intro e f

lemma neighbours (h₁ : H1) (h₂ : H2) (M : ℕ) :
    ∃ u v : ℕ, M < u ∧ u + 1 = v ∧ sopfr u = sopfr v ∧ Omega u = Omega v := by
  obtain ⟨t, ht, hp, hr, hq, hs⟩ := joint h₁ h₂ M
  let u := 9 * (7 + 2728*t) * (109 + 10664*t + 245520*t^2)
  let v := 4 * (101 + 6138*t) * (17 + 7254*t + 245520*t^2)
  obtain ⟨eu, fu⟩ := eval_pair (show 0 < 9 by decide) hr hs
  obtain ⟨ev, fv⟩ := eval_pair (show 0 < 4 by decide) hp hq
  have h9 : Nat.primeFactorsList 9 = [3, 3] := Nat.prime_three.primeFactorsList_pow 2
  have h4 : Nat.primeFactorsList 4 = [2, 2] := Nat.prime_two.primeFactorsList_pow 2
  refine ⟨u, v, ?_, by dsimp [u,v]; ring, ?_, ?_⟩
  · exact lt_of_lt_of_le (by omega : M < 9 * (7 + 2728*t))
      (Nat.le_mul_of_pos_right _ hs.pos)
  · unfold u v
    rw [eu, ev]
    simp only [sopfr, h9, h4, List.sum_cons, List.sum_nil]
    ring
  · unfold u v
    rw [fu, fv]
    simp [Omega, h9, h4]

lemma positive_next (h₁ : H1) (h₂ : H2) (l : List ℕ) (h : 0 < l.headD 0) :
    0 < OMA.S_oeis_a370503.next l := by
  obtain ⟨u,v,hu,he,e,f⟩ := neighbours h₁ h₂ l.sum
  let a := l.headD 0
  let x := (u+v)*a
  have ha : 0 < a := h
  have large : l.sum < x := lt_of_lt_of_le (by omega : l.sum < u+v)
    (Nat.le_mul_of_pos_right _ ha)
  have hp : a ≤ x := Nat.le_mul_of_pos_left a (by omega : 0 < u+v)
  have d : Nat.dist x a = u * (2*a) := by
    rw [Nat.dist_eq_sub_of_le_right hp]
    apply Nat.sub_eq_of_eq_add
    dsimp [x]
    rw [← he]
    ring
  have s : x + a = v * (2*a) := by dsimp [x]; rw [← he]; ring
  obtain ⟨eu,fu⟩ := add_pair (show 0 < u by omega) (show 0 < 2*a by omega)
  obtain ⟨ev,fv⟩ := add_pair (show 0 < v by omega) (show 0 < 2*a by omega)
  unfold OMA.S_oeis_a370503.next
  refine (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧
    sopfr (Nat.dist m a) = sopfr (m + a) ∧ Omega (Nat.dist m a) = Omega (m + a)}) ?_).1
  refine ⟨x, by omega, fun hn => large.not_ge (List.le_sum_of_mem hn), ?_, ?_⟩
  · rw [d, s, eu, ev, e]
  · rw [d, s, fu, fv, f]

theorem main : H1 → H2 → OMA.R_oeis_a370503_R1.H1 := by
  intro h₁ h₂
  have heads : ∀ k : ℕ, 0 < (terms k).headD 0 := by
    intro k
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact positive_next h₁ h₂ _ ih
  intro n hn
  change 1 ≤ n at hn
  change 0 < a n
  rw [a, if_neg (by omega : n ≠ 0)]
  exact heads _

end
end OMA.R_oeis_a370503_R1_H1_R1
