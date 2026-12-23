import OMAStatements.S_oeis_a132947
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a132947_R1
open Finset OMA.S_oeis_a132947
open scoped Classical
noncomputable section

-- The saturation idea for surjectivity was also noted by @perturbedmuffin (note 485175).
private theorem len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

private theorem grow {j k x : ℕ} (h : j ≤ k) (mem : x ∈ terms j) : x ∈ terms k := by
  induction k, h using Nat.le_induction with
  | base => exact mem
  | succ k _ ih => rw [terms];exact List.mem_cons_of_mem _ ih

private theorem initial (r : ℕ) : ∃ j, ∀ x : ℕ, 1 ≤ x → x ≤ r → x ∈ terms j := by
  induction r with
  | zero => exact ⟨0,fun x hx h => by omega⟩
  | succ r ih =>
    obtain ⟨j,old⟩ := ih
    obtain ⟨p,pr,lt,mo⟩ := Nat.exists_prime_gt_modEq_one (Nat.nth Nat.Prime j)
      (Nat.succ_ne_zero r)
    let k := Nat.count Nat.Prime p
    have e : Nat.nth Nat.Prime k = p := Nat.nth_count pr
    have jk : j < k := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (by
      change Nat.nth Nat.Prime j < Nat.nth Nat.Prime k
      rwa [e])
    refine ⟨k+1,fun x pos b => ?_⟩
    by_cases lo : x ≤ r
    · exact grow (by omega : j ≤ k+1) (old x pos lo)
    have eq : x = r+1 := by omega
    subst x
    by_cases present : r+1 ∈ terms k
    · exact grow (by omega : k ≤ k+1) present
    let D := {u : ℕ | 1 ≤ u ∧ u ∉ terms k ∧ u ∣ p-1}
    have m : r+1 ∈ D := ⟨by omega,present,mo.symm.dvd'⟩
    have mn := Nat.sInf_mem (show D.Nonempty from ⟨_,m⟩)
    have take : OMA.S_oeis_a132947.next (terms k) = r+1 := by
      unfold OMA.S_oeis_a132947.next
      rw [len,e]
      change sInf D = r+1
      refine le_antisymm (Nat.sInf_le m) (le_of_not_gt ?_)
      exact fun h => mn.2.1 (grow jk.le (old _ mn.1 (by omega)))
    rw [terms,take]
    simp

def H1 : Prop := ∀ x : ℕ, 0 < x → 1 ≤ finv x ∧ f (finv x) = x

theorem inverse : H1 := by
  intro x hx
  obtain ⟨n,h⟩ := initial x
  have seen := h x hx le_rfl
  apply Nat.sInf_mem (s := {j : ℕ | 1 ≤ j ∧ f j = x})
  clear h
  induction n with
  | zero => simp [terms] at seen
  | succ n ih =>
    rw [terms,List.mem_cons] at seen
    rcases seen with e|s
    · exact ⟨n+1,by omega,by simpa [f,terms] using e.symm⟩
    · exact ih s

def H2 : Prop := ∃ C : ℕ, ∀ N : ℕ,
  3*(∑ i ∈ range N, (Nat.log 2 (f (t (i+1))) - Nat.log 2 (t (i+1)))) ≤ N+C

def H3 : Prop := ∃ D : ℕ, ∀ N : ℕ,
  2*N ≤ 5*(∑ i ∈ range N, (Nat.log 2 (t (i+1)) - Nat.log 2 (f (t (i+1))))) + D

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a132947.main := by
  rintro inv ⟨C,exp⟩ ⟨D,con⟩ ⟨p,hp,cyc⟩
  have pos (i : ℕ) : 0 < t i := by
    induction i with
    | zero => decide
    | succ i ih => rw [t];exact (inv _ ih).1
  let U := fun i => Nat.log 2 (t (i+1)) - Nat.log 2 (f (t (i+1)))
  let V := fun i => Nat.log 2 (f (t (i+1))) - Nat.log 2 (t (i+1))
  have bal (N : ℕ) : Nat.log 2 (t 0) + ∑ i ∈ range N, U i =
      Nat.log 2 (t N) + ∑ i ∈ range N, V i := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      have e : f (t (n+1)) = t n := by rw [t];exact (inv _ (pos n)).2
      unfold U V at *
      rw [e]
      omega
  have repeat0 (k : ℕ) : t (k*p) = t 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,cyc,ih]
  let N := (5*C+3*D+1)*p
  have gt : 5*C+3*D+1 ≤ N := Nat.le_mul_of_pos_right _ hp
  have b := bal N
  rw [show t N = t 0 from repeat0 _] at b
  have s : 3*(∑ i ∈ range N, V i) ≤ N+C := exp N
  have r : 2*N ≤ 5*(∑ i ∈ range N, U i)+D := con N
  omega

end
end OMA.R_oeis_a132947_R1
