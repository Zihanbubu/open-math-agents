import OMAReductions.R_oeis_a356380_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a356380_R1_H2_R1
open Finset OMA.S_oeis_a356380
open scoped Classical
noncomputable section

/- Track one surviving label. Compare the signed-coordinate approach in
@vavo's notes for A356380. Here we delete whole left-right excursions and
restart at column zero on a visit just to the left of the diagonal. -/

/-- A two-column target on three geometric families of entrance columns. -/
def H1 : Prop :=
  let T := fun q : ℕ × ℕ =>
    if q.2 = q.1 then q else
    (q.1+1, if q.2 < q.1 then 2*(q.1-1-q.2) else 2*(2*q.1-q.2)+1)
  ∀ n p j : ℕ, 4 ≤ n → p ≤ 2*n → n ≤ 4*p+7 →
    (p+3 = 4*4^j ∨ p+3 = 6*4^j ∨ p+3 = 8*4^j) →
    ∃ k : ℕ, let q := T^[k] (n,p); q.2 = q.1 ∨ q.2+1 = q.1

/-- Exact returns from the separate family created by a boundary reset. -/
def H2 : Prop :=
  let T := fun q : ℕ × ℕ =>
    if q.2 = q.1 then q else
    (q.1+1, if q.2 < q.1 then 2*(q.1-1-q.2) else 2*(2*q.1-q.2)+1)
  ∀ n p j : ℕ, 5 ≤ n → p ≤ 2*n → n ≤ 4*p+7 → p+3 = 3*4^j →
    ∃ k : ℕ, let q := T^[k] (n,p); q.2 = q.1

lemma left_step {n p : ℕ} (hp : p < n) : row (n+1) (2*(n-1-p)) = row n p := by
  rw [row, if_pos (by omega), if_pos (by omega)]
  simp only [pick, if_true, Bool.false_eq_true, if_false]
  congr 1
  omega

lemma right_step {n p : ℕ} (lt : n < p) (bp : p ≤ 2*n) :
    row (n+1) (2*(2*n-p)+1) = row n p := by
  rw [row, if_pos (by omega), if_neg (by omega)]
  simp only [pick, if_true, Bool.false_eq_true, if_false]
  congr 1
  omega

-- In the untouched tail the position changes by minus one at each step.
lemma tail_label {n p : ℕ} (h : 2*n ≤ p+2) : row n p = p+n+1 := by
  induction n generalizing p with
  | zero => simp [row]
  | succ n ih =>
    rw [row,if_neg (by omega),ih (p:=p+1) (by omega)]
    omega

-- When n > 4p+7, a left followed by a right sends p+3 to 4(p+3).
-- Descending on n-p terminates this acceleration even though n increases.
lemma strip (n p : ℕ) (bp : p ≤ 2*n) :
    ∃ m r j : ℕ, n ≤ m ∧ r ≤ 2*m ∧ m ≤ 4*r+7 ∧
      r+3 = (p+3)*4^j ∧ row m r = row n p := by
  generalize e : n-p = b
  induction b using Nat.strong_induction_on generalizing n p with
  | h b ih =>
    by_cases h : n ≤ 4*p+7
    · exact ⟨n,p,0,le_rfl,bp,h,by simp,rfl⟩
    have pair : row (n+2) (4*p+9) = row n p := by
      have r := right_step (n:=n+1) (p:=2*(n-1-p)) (by omega) (by omega)
      rw [show 2*(2*(n+1)-2*(n-1-p))+1 = 4*p+9 by omega] at r
      exact r.trans (left_step (by omega))
    obtain ⟨m,r,j,nm,rm,s,w,eq⟩ :=
      ih ((n+2)-(4*p+9)) (by omega) (n+2) (4*p+9) (by omega) rfl
    refine ⟨m,r,j+1,by omega,rm,s,?_,eq.trans pair⟩
    rw [w,pow_succ]
    ring

theorem main : H1 → H2 → OMA.R_oeis_a356380_R1.H2 := by
  intro band reset
  let T := fun q : ℕ × ℕ =>
    if q.2 = q.1 then q else
    (q.1+1, if q.2 < q.1 then 2*(q.1-1-q.2) else 2*(2*q.1-q.2)+1)
  have walk (n p : ℕ) (bp : p ≤ 2*n) (k : ℕ) :
      let q := T^[k] (n,p)
      n ≤ q.1 ∧ q.2 ≤ 2*q.1 ∧ row q.1 q.2 = row n p := by
    induction k with
    | zero => exact ⟨le_rfl,bp,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      generalize T^[k] (n,p) = q at *
      rcases q with ⟨r,s⟩
      change n ≤ r ∧ s ≤ 2*r ∧ row r s = row n p at ih
      rcases lt_trichotomy s r with l|l|l
      · simp only [T, if_neg l.ne, if_pos l]
        exact ⟨by omega,by omega,(left_step l).trans ih.2.2⟩
      · simp only [T,if_pos l]
        exact ih
      · simp only [T,if_neg l.ne',if_neg (not_lt.mpr l.le)]
        exact ⟨by omega,by omega,(right_step l ih.2.1).trans ih.2.2⟩
  have from_zero (u : ℕ) (hu : 5 ≤ u) : ∃ t, d t = row u 0 := by
    obtain ⟨n,p,j,un,bp,small,scale,e⟩ := strip u 0 (by omega)
    obtain ⟨k,hk⟩ := reset n p j (by omega) bp small scale
    let q := T^[k] (n,p)
    change q.2 = q.1 at hk
    have step : row q.1 q.2 = row n p := (walk n p bp k).2.2
    rw [hk] at step
    exact ⟨q.1,step.trans e⟩
  intro a ha
  let v := (a+1)/3
  let w := a-1-v
  have entry : row v w = a := by
    rw [tail_label (by unfold w v; omega)]
    unfold w v
    omega
  let x := 2*(2*v-w)+1
  have hx : x = 1 ∨ x = 3 ∨ x = 5 := by unfold x w v; omega
  have first : row (v+1) x = a :=
    (right_step (n:=v) (p:=w) (by unfold w v; omega) (by unfold w v; omega)).trans entry
  have hv : 4 ≤ v+1 := by unfold v; omega
  obtain ⟨n,p,j,hn,bp,small,scale,e⟩ := strip (v+1) x (by omega)
  have choices : p+3 = 4*4^j ∨ p+3 = 6*4^j ∨ p+3 = 8*4^j := by
    rcases hx with h|h|h
    · exact Or.inl (by rw [scale,h])
    · exact Or.inr (Or.inl (by rw [scale,h]))
    · exact Or.inr (Or.inr (by rw [scale,h]))
  obtain ⟨k,hk⟩ := band n p j (by omega) bp small choices
  let q := T^[k] (n,p)
  change q.2 = q.1 ∨ q.2+1 = q.1 at hk
  have hq : n ≤ q.1 := (walk n p bp k).1
  have value : row q.1 q.2 = a := (walk n p bp k).2.2.trans (e.trans first)
  rcases hk with hit|near
  · rw [hit] at value
    exact ⟨q.1,value⟩
  have r := left_step (n:=q.1) (p:=q.2) (by omega)
  rw [show 2*(q.1-1-q.2)=0 by omega] at r
  obtain ⟨t,ht⟩ := from_zero (q.1+1) (by omega)
  exact ⟨t,ht.trans (r.trans value)⟩

end
end OMA.R_oeis_a356380_R1_H2_R1
