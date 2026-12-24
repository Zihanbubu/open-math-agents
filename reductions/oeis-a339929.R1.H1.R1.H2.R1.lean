import OMAReductions.R_oeis_a339929_R1_H1_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a339929_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a339929
open scoped Classical
noncomputable section

-- List consistency and recurrence from the upstream parent
-- oeis-a339929.R1.H1.R1, adapted there from @RoaringRagnar.
private lemma table_len (n : ℕ) : (table n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+2) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+2) := by
  unfold a
  rw [entry j (j+2) (j+2-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+2-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]


private lemma back (n : ℕ) (hn : 2 ≤ n) : a (n+1) = a (n - 1 - a n ^ 2 - 1 + 1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 2+j-1-a (2+j)^2-1
  have hi : i < j+2 := by dsimp [i]; omega
  have hp : 2 + j - 1 - a (2 + j) ^ 2 - 1 + 1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (2+j+1) (2+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (2+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 2+j+1-1-(j+2)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+2=2+j by omega]

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B ≤ a n →
  let f := fun i => (fun j : ℕ => j-2-a (j-1)^2-1+1)^[i] n
  let c := fun i => f i - f (i+1)
  let v := fun i => (a n-i)^3 - (a n-(i+1))^3
  16 * (∑ i ∈ range (a n), if 6*c i < v i then 1 else 0) ≤ a n

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B ≤ a n →
  let f := fun i => (fun j : ℕ => j-2-a (j-1)^2-1+1)^[i] n
  let c := fun i => f i - f (i+1)
  let v := fun i => (a n-i)^3 - (a n-(i+1))^3
  8 * (∑ i ∈ range (a n), if 3*v i < 4*c i then c i else 0) ≤ (a n)^3

theorem telescope (f : ℕ → ℕ) (d : ℕ) (h : ∀ i < d, f (i+1) ≤ f i) :
    (∑ i ∈ range d, (f i - f (i+1))) + f d = f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have := h d (Nat.lt_succ_self d)
    have q := ih (fun i hi => h i (by omega))
    omega

theorem costs {n : ℕ} (hn : 0 < n) :
    let f := fun i => (fun j : ℕ => j-2-a (j-1)^2-1+1)^[i] n
    let C := ∑ i ∈ range (a n), (f i - f (i+1))
    C ≤ n ∧ n ≤ C+2 := by
  let f := fun i => (fun j : ℕ => j-2-a (j-1)^2-1+1)^[i] n
  have iter (i : ℕ) : f (i+1) = f i-2-a (f i-1)^2-1+1 :=
    Function.iterate_succ_apply' _ _ _
  have pos (i : ℕ) : 1 ≤ f i := by
    cases i with
    | zero => exact hn
    | succ i => rw [iter]; omega
  have dec (i : ℕ) : f (i+1) ≤ f i := by
    rw [iter]
    have := pos i
    omega
  have depth (i : ℕ) (hi : i ≤ a n) : a (f i) + i = a n := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := ih (by omega)
      have g : 3 ≤ f i := by
        have := pos i
        by_contra! e
        have k : f i = 1 ∨ f i = 2 := by omega
        rcases k with k|k <;> rw [k] at h
        · have : a 1 = 0 := by decide
          omega
        · have : a 2 = 0 := by decide
          omega
      have q := back (f i-1) (by omega)
      rw [show f i-1+1=f i by omega, show f i-1-1=f i-2 by omega] at q
      rw [iter]
      omega
  have last : f (a n) ≤ 2 := by
    have h := depth (a n) le_rfl
    by_contra! he
    have q := back (f (a n)-1) (by omega)
    rw [show f (a n)-1+1=f (a n) by omega] at q
    omega
  have e := telescope f (a n) (fun i _ => dec i)
  rw [show f 0 = n from rfl] at e
  change (∑ i ∈ range (a n), (f i - f (i+1))) ≤ n ∧ n ≤ (∑ i ∈ range (a n), (f i - f (i+1))) + 2
  omega

theorem envelope {n : ℕ} (hn : 0 < n) :
    let f := fun i => (fun j : ℕ => j-2-a (j-1)^2-1+1)^[i] n
    let c := fun i => f i - f (i+1)
    let v := fun i => (a n-i)^3 - (a n-(i+1))^3
    (16 * (∑ i ∈ range (a n), if 6*c i < v i then 1 else 0) ≤ a n) →
    (8 * (∑ i ∈ range (a n), if 3*v i < 4*c i then c i else 0) ≤ (a n)^3) →
    13*(a n)^3 ≤ 96*n ∧ 8*n ≤ 7*(a n)^3+16 := by
  intro f c v hl hu
  have tv : (∑ i ∈ range (a n), v i) = (a n)^3 := by
    have h := telescope (fun i => (a n-i)^3) (a n)
      (fun i _ => Nat.pow_le_pow_left (by omega) _)
    simpa [v] using h
  have low : (∑ i ∈ range (a n), v i) ≤
      ∑ i ∈ range (a n), (6*c i + 3*(a n)^2 * (if 6*c i < v i then 1 else 0)) := by
    apply sum_le_sum
    intro i hi
    split
    · have hi' := mem_range.mp hi
      have g := Nat.pow_le_pow_left (show a n-i ≤ a n by omega) 2
      have r : (a n-i)^3 ≤ 3*(a n-i)^2 + (a n-(i+1))^3 := by
        rw [show a n-i = a n-(i+1)+1 by omega]
        generalize a n-(i+1) = z
        nlinarith [Nat.zero_le z]
      unfold v at *
      rw [mul_one]
      omega
    · omega
  have up : ∑ i ∈ range (a n), 4*c i ≤
      ∑ i ∈ range (a n), (3*v i + 4*(if 3*v i < 4*c i then c i else 0)) := by
    apply sum_le_sum
    intro i hi
    split <;> omega
  rw [tv,sum_add_distrib,← mul_sum,← mul_sum] at low
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,tv] at up
  have hc : (∑ i ∈ range (a n), c i) ≤ n ∧ n ≤ (∑ i ∈ range (a n), c i)+2 := costs hn
  constructor
  · linarith only [low,hc.1,Nat.mul_le_mul_left ((a n)^2) hl]
  · linarith only [up,hc.2,hu]

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1_H1_R1.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨A+B+2,?_⟩
  intro n hn hn'
  have pos : 0 < n := by
    by_contra! h
    rw [show n=0 by omega] at hn
    have : a 0 = 0 := by decide
    omega
  have h := (envelope pos (ha n (by omega)) (hb n (by omega))).2
  have g := (envelope (show 0 < n+1 by omega) (ha (n+1) (by omega)) (hb (n+1) (by omega))).1
  by_contra! e
  have l := Nat.pow_le_pow_left (show 2*a n+1 ≤ a (n+1) by omega) 3
  have m := Nat.pow_le_pow_left (show 2 ≤ a n by omega) 3
  nlinarith [Nat.zero_le ((a n)^2)]

end
end OMA.R_oeis_a339929_R1_H1_R1_H2_R1
