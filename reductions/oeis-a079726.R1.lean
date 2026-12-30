import OMAStatements.S_oeis_a079726

-- Reduction oeis-a079726.R1 of A079726: a(1)=1, a(n) is the smallest integer > a(n-1) such that a(n) is even if k(n)=1, a(n) is odd if k(n)=2, where k(n) denotes the n-th
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Two one-sided tests on the Kolakoski read cursor.
We follow the parity convention of the formal statement, i.e. the
worked example in A079726. The connection with the density problem
for A000002 is also noted on the problem board (including #123469).
See Kupin and Rowland, arXiv:0809.2776, for context on frequencies.

In n further run instructions after the seed, let E and O count long
instructions in even and odd slots respectively, and put B = E + O.
We only ask for upper estimates on these counts. No lower bound
or existence of any frequency is required in either input.

At the next scale M = n+1+B the signed excess 2B(M)-M is
1 + O - E - (n mod 2). Thus an upper bound on either count and a
lower bound for the current excess control the next excess, with
a factor of one half on the inherited error. This also handles the
position skipped in a run of length two. The recursion on strictly
shorter prefixes supplies the missing lower bound.
-/

namespace OMA.R_oeis_a079726_R1

open OMA.S_oeis_a079726 Filter Topology Finset

private def long (i : ℕ) : Prop := (kolakoskiPrefix i).getD (i+2) 1 = 2
private instance (i : ℕ) : Decidable (long i) := by unfold long; infer_instance

private def cnt (p n : ℕ) : ℕ :=
  ∑ i ∈ range n, if i % 2 = p ∧ long i then 1 else 0

private def B (n : ℕ) := cnt 0 n + cnt 1 n
private def M (n : ℕ) := n + 1 + B n

private theorem tick (p i : ℕ) :
    cnt p (i+1) = cnt p i + if i % 2 = p ∧ long i then 1 else 0 :=
  sum_range_succ _ _

private theorem bitStep (i : ℕ) : B (i+1) = B i + if long i then 1 else 0 := by
  unfold B
  rw [tick,tick]
  have p : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases p with p|p <;> by_cases h : long i <;> simp [p,h] <;> omega

private theorem nlt (n : ℕ) : n < M n := by unfold M; omega

private theorem mstep (n : ℕ) : M (n+1) = M n + 1 + if long n then 1 else 0 := by
  unfold M
  rw [bitStep]
  omega

private theorem cover (m : ℕ) (hm : 0 < m) :
    ∃ n < m, m = M n ∨ m = M n + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m; exact ⟨0,by decide,Or.inl (by decide)⟩
    obtain ⟨n,hn,he⟩ := ih (by omega)
    rcases he with rfl|rfl
    · exact ⟨n,by omega,Or.inr rfl⟩
    · refine ⟨n+1,by omega,?_⟩
      rw [mstep]
      split <;> omega

private theorem sizeK (n : ℕ) : (kolakoskiPrefix n).length = M n+2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [kolakoskiPrefix, List.length_append, List.length_replicate, ih, mstep]
    change M n + 2 + (if long n then 2 else 1) = _
    split <;> omega

private theorem stableK (n j t : ℕ) (hn : n ≤ t) (hj : j < (kolakoskiPrefix n).length) :
    (kolakoskiPrefix t).getD j 1 = (kolakoskiPrefix n).getD j 0 := by
  induction t, hn using Nat.le_induction with
  | base => simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  | succ t ht ih =>
    have h : j < (kolakoskiPrefix t).length := by
      rw [sizeK] at hj ⊢
      have inc : StrictMono M := strictMono_nat_of_lt_succ fun r => by rw [mstep]; omega
      exact lt_of_lt_of_le hj (Nat.add_le_add_right (inc.monotone ht) _)
    rw [kolakoskiPrefix,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
    exact ih

private theorem emit (n k : ℕ) (hk : k < (if long n then 2 else 1 : ℕ)) :
    kolakoski (M n + k + 3) = (if n%2=0 then 1 else 2) ∧
    (long (M n+k) ↔ n%2=1) := by
  let j := M n + k + 2
  have hn := nlt n
  have hj : j < (kolakoskiPrefix (n+1)).length := by
    rw [sizeK,mstep]
    unfold j
    split_ifs at * <;> omega
  have emitted : (kolakoskiPrefix (n+1)).getD j 0 = (if n%2=0 then 1 else 2) := by
    have le : (kolakoskiPrefix n).length ≤ j := by rw [sizeK]; unfold j; omega
    have eq : j - (kolakoskiPrefix n).length = k := by rw [sizeK]; unfold j; omega
    rw [kolakoskiPrefix,List.getD_eq_getElem?_getD,List.getElem?_append_right le,eq]
    rw [List.getElem?_replicate]
    unfold long at hk
    rw [if_pos hk]
    rfl
  constructor
  · rw [kolakoski]
    have h := stableK (n+1) j j (by unfold j; omega) hj
    have hj' : j < (kolakoskiPrefix j).length := by rw [sizeK]; have := nlt j; omega
    rw [emitted] at h
    change (kolakoskiPrefix j).getD j 0 = _
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',
      Option.getD_some] using h
  · have h := stableK (n+1) j (M n+k) (by omega) hj
    unfold long
    rw [show M n+k+2 = j from rfl, h, emitted]
    split <;> omega

private theorem segment (n : ℕ) :
    (2 * B (M n) + cnt 0 n + n % 2 = M n + 1 + cnt 1 n) ∧
    (a (M n + 2) + n + 2 = 2 * (M n + 2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨f,g⟩ := emit n 0 (by split <;> decide)
    simp only [Nat.add_zero] at f g
    have rel := ih.2
    have u : a (M n+3) = a (M n+2) + 1 := by
      rw [a,f]
      simp only [nextWithParity,Nat.add_assoc,Nat.reduceAdd]
      split_ifs <;> omega
    have w := bitStep (M n)
    have e := tick 0 n
    have o := tick 1 n
    rw [mstep]
    by_cases l : long n
    · obtain ⟨f',g'⟩ := emit n 1 (by rw [if_pos l]; decide)
      have u' : a (M n+4) = a (M n+3) + 2 := by
        rw [a,f']
        simp only [nextWithParity,Nat.add_assoc,Nat.reduceAdd]
        split_ifs <;> omega
      have w' := bitStep (M n+1)
      rw [if_pos l]
      simp only [g'] at w'
      simp only [g] at w
      simp only [l,and_true] at e o
      have p : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases p with p|p <;> simp [p, Nat.add_assoc] at w w' e o ⊢ <;> omega
    · rw [if_neg l]
      simp only [g] at w
      simp only [l,and_false,if_false] at e o
      have p : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases p with p|p <;> simp [p, Nat.add_assoc] at w ⊢ <;> omega


private theorem contract (ε C D : ℝ) (he : 0 < ε) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : ∀ n : ℕ, 4 * (cnt 0 n : ℝ) ≤ n + ε*n + C)
    (g : ∀ n : ℕ, 4 * (cnt 1 n : ℝ) ≤ n + ε*n + D) (m : ℕ) :
    |2 * (B m : ℝ) - m| ≤ ε*m + C + D + 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      rw [show B 0 = 0 by decide]
      simp only [Nat.cast_zero,mul_zero,sub_zero,abs_zero]
      linarith
    obtain ⟨n,hn,close⟩ := cover m (by omega)
    have s := (segment n).1
    have inc := bitStep (M n)
    have u : 2 * B m + cnt 0 n ≤ m + 2 + cnt 1 n ∧
        m + cnt 1 n ≤ 2 * B m + cnt 0 n + 1 := by
      rcases close with rfl|rfl <;> split_ifs at inc <;> omega
    have v : 2 * (B m : ℝ) + cnt 0 n ≤ m + 2 + (cnt 1 n : ℝ) ∧
        (m : ℝ) + cnt 1 n ≤ 2 * (B m : ℝ) + cnt 0 n + 1 := by exact_mod_cast u
    have lo := (abs_le.mp (ih n hn)).1
    simp only [B,Nat.cast_add] at lo
    have mono := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ m by exact_mod_cast hn.le) he.le
    apply abs_le.mpr
    constructor
    · linarith only [v.2,lo,mono,h n,hd]
    · linarith only [v.1,lo,mono,g n,hc]

private theorem endError (m : ℕ) (hm : 0 < m) :
    ∃ n < m, 3*a (m+2) + n ≤ 2*B n + 4*(m+2) + 2 ∧
      2*B n + 4*(m+2) ≤ 3*a (m+2) + n + 2 := by
  obtain ⟨n,hn,close⟩ := cover m hm
  refine ⟨n,hn,?_⟩
  have s := (segment n).2
  have t : M n = n+1+B n := rfl
  rcases close with rfl|rfl
  · omega
  · have w : a (M n+3) = a (M n+2) + 1 ∨ a (M n+3) = a (M n+2) + 2 := by
      rw [a]
      simp only [nextWithParity,Nat.add_assoc,Nat.reduceAdd]
      split <;> omega
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega


def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    4 * ((∑ i ∈ Finset.range n,
      if i % 2 = 0 ∧ (kolakoskiPrefix i).getD (i+2) 1 = 2 then 1 else 0 : ℕ) : ℝ)
      ≤ (n : ℝ) + ε*n + C

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    4 * ((∑ i ∈ Finset.range n,
      if i % 2 = 1 ∧ (kolakoskiPrefix i).getD (i+2) 1 = 2 then 1 else 0 : ℕ) : ℝ)
      ≤ (n : ℝ) + ε*n + C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079726.main := by
  intro h g
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨C,hC,u⟩ := h ε he
  obtain ⟨D,hD,v⟩ := g ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((C+D+6)/ε)
  refine ⟨N+2,?_⟩
  rintro (_|m) hm
  · omega
  have hmn : N ≤ m := by omega
  have hm' : 0 < m := by omega
  obtain ⟨n,hn,up,lo⟩ := endError m hm'
  have hi : 3*(a (m+2) : ℝ) + n ≤ 2*(B n : ℝ) + 4*((m : ℝ)+2) + 2 := by exact_mod_cast up
  have lw : 2*(B n : ℝ) + 4*((m : ℝ)+2) ≤ 3*(a (m+2) : ℝ) + n + 2 := by exact_mod_cast lo
  have small : C+D+6 < (m : ℝ)*ε :=
    lt_of_lt_of_le ((div_lt_iff₀ he).mp hN)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) he.le)
  have scale := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ m by exact_mod_cast hn.le) he.le
  obtain ⟨dm,dp⟩ := abs_le.mp (contract ε C D he hC hD u v n)
  rw [Real.dist_eq,abs_sub_lt_iff]
  have hp : 0 < ((m+1 : ℕ) : ℝ)+1 := by positivity
  constructor
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp,Nat.cast_add,Nat.cast_one]
    change (a (m+2) : ℝ) < _
    nlinarith [show (0 : ℝ) ≤ m by positivity]
  · rw [sub_lt_comm,lt_div_iff₀ hp,Nat.cast_add,Nat.cast_one]
    change _ < (a (m+2) : ℝ)
    nlinarith [show (0 : ℝ) ≤ m by positivity]

end OMA.R_oeis_a079726_R1
