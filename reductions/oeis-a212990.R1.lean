import OMAStatements.S_oeis_a212990
import Mathlib

-- Credit: @Zihanbubu
-- H2 is the mod-4 specialization of Shiu, Strings of congruent primes,
-- https://doi.org/10.1112/S0024610799007863 (not assumed as a Lean theorem).
namespace OMA.R_oeis_a212990_R1
open Finset OMA.S_oeis_a212990

/-- A flat block of primes prevents the second column from dying out. -/
def H1 : Prop := ∀ n K b : ℕ, 2 ≤ n → 0 < b →
  (∀ j : ℕ, j ≤ K → row n 0 (b+j) % 4 = 1) →
  ∃ i : ℕ, K ≤ i ∧ 0 < row n i 1

def H2 : Prop := ∀ B K : ℕ, ∃ c : ℕ, B ≤ c ∧
  ∀ j : ℕ, j ≤ K → Nat.nth Nat.Prime (c+j) % 4 = 1

/-- A large right neighbor is allowed only before spending the initial surplus.
    This uses only the ordinary prime-difference triangle, not column zero. -/
def H3 : Prop := ∀ n t : ℕ, 2 ≤ n → 2 < row n (t+1) 1 →
  (∑ j ∈ range t, row n (j+1) 1) + 3 < Nat.nth Nat.Prime (n-1)

theorem revive : H1 := by
  intro n K b hn hb block
  by_contra! dry
  have zero (j : ℕ) (hj : 0 < j) (i : ℕ) (hi : K ≤ i) : row n i j = 0 := by
    induction j, hj using Nat.le_induction generalizing i with
    | base => exact Nat.eq_zero_of_le_zero (dry i hi)
    | succ j _ ih =>
      have e := ih (i+1) (by omega)
      rw [row, ih i hi] at e
      omega
  have uniform (r : ℕ) (hr : r ≤ K) :
      ∀ j : ℕ, j + r ≤ K → row n r (b+j) % 4 = row n r b % 4 := by
    induction r with
    | zero =>
      intro j hj
      rw [block j (by omega)]
      simpa using (block 0 (by omega)).symm
    | succ r ih =>
      intro j hj
      have e := ih (by omega)
      have e0 := e 1 (by omega)
      have e1 := e j (by omega)
      have e2 := e (j+1) (by omega)
      simp only [row, Nat.add_assoc]
      omega
  have flat (r : ℕ) (hr : r ≤ K) :
      ∀ j : ℕ, b ≤ j → row n r j % 4 = row n r b % 4 := by
    induction hr using Nat.decreasingInduction with
    | self =>
      intro j hj
      rw [zero j (by omega) K le_rfl,zero b hb K le_rfl]
    | of_succ r h ih =>
      have short := uniform r (by omega) 1 (by omega)
      have base : row n (r+1) b % 4 = 0 := by
        rw [row]
        omega
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj prev =>
        have t := (ih j hj).trans base
        rw [row] at t
        omega
  obtain ⟨p,gt,pr,mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (Nat.nth Nat.Prime (n+b)) (q:=4) (a:=3) (by decide) (by decide)
  let c := Nat.count Nat.Prime p
  have eq : Nat.nth Nat.Prime c = p := Nat.nth_count pr
  have lower : n+b < c := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    (by rw [eq]; exact gt)
  have one := (flat 0 (by omega) (c+2-n) (by omega)).trans
    (show row n 0 b % 4 = 1 by simpa using block 0 (by omega))
  rw [row,if_neg (by omega),show n-1+(c+2-n-1)=c by omega,eq] at one
  change p % 4 = 3 % 4 at mod
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a212990.main := by
  intro lift runs shield n hn
  let P := Nat.nth Nat.Prime (n-1)
  let a := fun t => row n (t+1) 0
  let d := fun t => row n (t+1) 1
  let w := fun t => ∑ j ∈ range t, d j
  have step (t : ℕ) : a (t+1) = ((d t : ℤ) - (a t : ℤ)).natAbs := by
    dsimp only [a,d]
    rw [row]
  have add (t : ℕ) : w (t+1) = w t + d t := sum_range_succ _ _
  have inc : Monotone w := monotone_nat_of_le_succ fun t => by rw [add]; omega
  have prs (j : ℕ) (hj : 0 < j) : row n 0 j % 2 = 1 ∧ 2 < row n 0 j := by
    rw [row,if_neg (by omega)]
    have f := Nat.add_two_le_nth_prime (n-1+(j-1))
    have h := Nat.prime_nth_prime (n-1+(j-1))
    exact ⟨h.eq_two_or_odd.resolve_left (by omega),by omega⟩
  have ev (t j : ℕ) (hj : 0 < j) : row n (t+1) j % 2 = 0 := by
    induction t generalizing j with
    | zero =>
      have p := (prs j hj).1
      have q := (prs (j+1) (by omega)).1
      rw [row]
      omega
    | succ t ih =>
      have p := ih j hj
      have q := ih (j+1) (by omega)
      rw [row]
      omega
  have invariant (t : ℕ) : a t % 2 = 1 ∧ P ≤ w t + a t + 2 := by
    induction t with
    | zero =>
      have pr := prs 1 (by omega)
      have e : row n 0 1 = P := by simp [row,P]
      have z : a 0 = ((row n 0 1:ℤ)-2).natAbs := by simp [a,row]
      omega
    | succ t ih =>
      have e : d t % 2 = 0 := ev t 1 (by omega)
      rw [step,add]
      omega
  have large (M : ℕ) : ∃ t : ℕ, M ≤ w t := by
    induction M with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨c,hc,h⟩ := runs n (t+1)
      obtain ⟨i,hi,ii⟩ := lift n (t+1) (c+2-n) hn (by omega) (by
        intro j hj
        rw [row,if_neg (by omega),show n-1+(c+2-n+j-1)=c+j by omega]
        exact h j hj)
      have e : 0 < d (i-1) := by
        dsimp only [d]
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]
      have b := inc (show t ≤ i-1 by omega)
      refine ⟨i-1+1,?_⟩
      rw [add]
      omega
  have small (t : ℕ) (h : P ≤ w t + 3) : d t ≤ 2 :=
    le_of_not_gt fun gt => (shield n t hn gt).not_ge h
  constructor
  · by_contra! no
    obtain ⟨k,hk⟩ := large P
    have bound (t : ℕ) (le : k ≤ t) : w t + a t = w k + a k := by
      induction t, le using Nat.le_induction with
      | base => rfl
      | succ t le ih =>
        have f := inc le
        have h := small t (by omega)
        have e : a t ≠ 1 := no (t+1)
        have odd := (invariant t).1
        rw [add,step]
        omega
    obtain ⟨t,ht⟩ := large (w k + a k + 1)
    by_cases le : k ≤ t
    · have := bound t le
      omega
    · have := inc (le_of_not_ge le)
      omega
  · intro i h i' le
    induction i', le using Nat.le_induction with
    | base => exact h
    | succ j hj ih =>
      cases j with
      | zero => simp [row] at ih
      | succ j =>
        change a j = 1 at ih
        change a (j+1) = 1
        have s := (invariant j).2
        have h2 := small j (by omega)
        have e : d j % 2 = 0 := ev j 1 (by omega)
        rw [step]
        omega

end OMA.R_oeis_a212990_R1
