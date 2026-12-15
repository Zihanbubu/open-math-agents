import OMAReductions.R_OeisA218585_conjecture_1_R1

-- Reduction OeisA218585.conjecture_1.R1.H2.R2 of step OeisA218585.conjecture_1.R1.H2
-- Credit: @Zihanbubu

/-!
# A rough-value count versus a semiprime discriminant count

Compare the values of the norm F at two sieve levels, normalizing
by the observed small-prime survival count A rather than a constant
density. Write k for the bit length of n and l for that of k.
H1 asks for at least l A / k values surviving to the cube-root
level. H2 bounds a different sum over products of two primes subject
to a square condition. The identical benchmark allows comparison
without assuming a uniform singular series. The two estimates were
tested by an integer sieve on 301..3200, not proved in general.

Cf. the square identity in @para1lel's board #1074786. We apply it
to composite values, not to seek a prime with square discriminant.
-/
namespace OMA.R_OeisA218585_conjecture_1_R1_H2_R2
open Finset
open scoped Classical

def H1 : Prop := ∀ n : ℕ, 300 < n →
  let F (x : ℕ) := x^2 + x*(n-x) + (n-x)^2
  let I := Icc 1 (n/2)
  let k := Nat.log 2 n + 1
  (Nat.log 2 k + 1) * (I.filter (fun x => k < (F x).minFac)).card ≤
    k * (I.filter (fun x => n^2 < (F x).minFac ^ 3)).card

def H2 : Prop := ∀ n : ℕ, 300 < n →
  let F (x : ℕ) := x^2 + x*(n-x) + (n-x)^2
  let k := Nat.log 2 n + 1
  k * ((Ico 1 (n^2)).filter (fun m => 3*n^2 ≤ 4*m ∧ IsSquare (4*m - 3*n^2) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n^2 < p^3 ∧ m = p*q)).card <
    (Nat.log 2 k + 1) * ((Icc 1 (n/2)).filter (fun x => k < (F x).minFac)).card

theorem two_factors (m b : ℕ) (hm : 1 < m) (hu : m ≤ b) (hh : b < m.minFac ^ 3)
    (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ b < p^3 ∧ m = p*q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,eq⟩ := Nat.minFac_dvd m
  change m = p*q at eq
  have hq : 2 ≤ q := by
    by_contra! h
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · simp at eq
      omega
    · rw [mul_one] at eq
      exact hc (eq.symm ▸ hp)
  have hqm : q ∣ m := by rw [eq]; exact dvd_mul_left q p
  have le : p ≤ q := Nat.minFac_le_of_dvd hq hqm
  refine ⟨p,q,hp,?_,le,hh,eq⟩
  by_contra fail
  have h1 : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans hqm)
  have h2 := (Nat.pow_le_pow_left h1 2).trans (Nat.minFac_sq_le_self (by omega) fail)
  exact hh.not_ge (calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ p*q := Nat.mul_le_mul_left _ h2
    _ ≤ b := eq ▸ hu)

theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_1_R1.H2 := by
  intro supply losses n hn
  let F (x : ℕ) := x^2 + x*(n-x) + (n-x)^2
  let k := Nat.log 2 n + 1
  let S := (Icc 1 (n/2)).filter (fun x => n^2 < (F x).minFac ^ 3)
  let T := (Ico 1 (n^2)).filter (fun m => 3*n^2 ≤ 4*m ∧ IsSquare (4*m - 3*n^2) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n^2 < p^3 ∧ m = p*q)
  have lt : k*T.card < k*S.card := (losses n hn).trans_le (supply n hn)
  have formula (x : ℕ) (hx : x ∈ S) :
      F x + x*(n-x) = n^2 ∧ 4 * F x = 3*n^2 + (n-2*x)^2 := by
    obtain ⟨a,c⟩ := mem_Icc.mp (mem_filter.mp hx).1
    have e : n = (n-2*x) + x + x := by omega
    have e' : n-x = n-2*x+x := by omega
    dsimp only [F]
    rw [e']
    generalize n-2*x = y at e ⊢
    rw [e]
    constructor <;> ring
  by_contra bad
  apply lt.not_ge
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn F
  · intro x hx
    obtain ⟨hxI,rough⟩ := mem_filter.mp (show x ∈ S from hx)
    obtain ⟨a,c⟩ := mem_Icc.mp hxI
    have no : ¬ (F x).Prime := by
      intro pr
      apply bad
      unfold OeisA218585.a
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨x, hxI, ?_⟩
      change 0 < if (F x).Prime then (1:ℕ) else 0
      rw [if_pos pr]
      decide
    obtain ⟨u,v⟩ := formula x hx
    have h1 : 1 < F x := by nlinarith [Nat.zero_le ((n-2*x)^2)]
    have h2 : F x < n^2 := by
      have hpos := Nat.mul_pos (by omega : 0 < x) (by omega : 0 < n-x)
      omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,h2⟩,by omega,?_,
      two_factors _ _ h1 h2.le rough no⟩
    exact ⟨n - 2*x, by rw [v, Nat.add_sub_cancel_left, pow_two (n-2*x)]⟩
  · intro x hx y hy hxy
    change F x = F y at hxy
    have u := (formula x hx).2
    have v := (formula y hy).2
    have c := (mem_Icc.mp (mem_filter.mp (show x ∈ S from hx)).1).2
    have d := (mem_Icc.mp (mem_filter.mp (show y ∈ S from hy)).1).2
    have eq : (n-2*x)^2 = (n-2*y)^2 := by omega
    have : n-2*x = n-2*y := by
      rcases lt_trichotomy (n-2*x) (n-2*y) with h|h|h
      · nlinarith
      · exact h
      · nlinarith
    omega


end OMA.R_OeisA218585_conjecture_1_R1_H2_R2
