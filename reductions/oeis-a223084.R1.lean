import OMAStatements.S_oeis_a223084
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a223084_R1
open Finset OMA.S_oeis_a223084
open scoped Classical
noncomputable section

def H1 : Prop :=
  let g := (fun m : ℕ => if m%2=0 then 3*m/2 else (3*m+1)/4)
  ∀ n : ℕ, g (f n)=n ∧ f (g n)=n ∧ (f n%2=0 ↔ n%3=0)

theorem inverse : H1 := by
  unfold H1
  intro g n
  have m : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  have a : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  dsimp [g,f]
  constructor
  · rcases m with h|h|h <;> split_ifs <;> omega
  constructor
  · rcases a with h|h|h|h <;> split_ifs <;> omega
  · rcases m with h|h|h <;> split_ifs <;> omega

def H2 : Prop := ∃ C : ℕ, ∀ N : ℕ,
  5*((range N).filter fun i => (f^[i] 80)%3=0).card ≤ 2*N+C

def H3 : Prop :=
  let g := (fun m : ℕ => if m%2=0 then 3*m/2 else (3*m+1)/4)
  ∃ D : ℕ, ∀ N : ℕ, 9*N ≤ 20*((range N).filter fun i => (g^[i] 80)%2=0).card+D

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a223084.main := by
  rintro inv ⟨C,up⟩ ⟨D,low⟩ n hn ret
  let g := (fun m : ℕ => if m%2=0 then 3*m/2 else (3*m+1)/4)
  let d := n-1
  have cycle : f^[d] 80 = 80 := ret
  have iter (k : ℕ) : f^[k*d] 80 = 80 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,Function.iterate_add_apply,cycle,ih]
  let N := (4*C+D+1)*d
  have large : 4*C+D+1 ≤ N := Nat.le_mul_of_pos_right _ (show 0 < d by omega)
  have rev (i : ℕ) (hi : i ≤ N) : g^[i] 80 = f^[N-i] 80 := by
    induction i with
    | zero => simpa using (iter (4*C+D+1)).symm
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),
        show N-i=(N-(i+1))+1 by omega,Function.iterate_succ_apply']
      exact (inv _).1
  let A := (range N).filter fun i => (f^[i] 80)%3=0
  let B := (range N).filter fun i => (g^[i] 80)%2=0
  have comp : B.card ≤ A.card := by
    apply card_le_card_of_injOn (fun i => N-1-i)
    · intro i hi
      obtain ⟨m,e⟩ := mem_filter.mp hi
      have lt := mem_range.mp m
      rw [rev i (by omega),show N-i=N-1-i+1 by omega,Function.iterate_succ_apply'] at e
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),(inv _).2.2.mp e⟩
    · intro i hi j hj eq
      have l := mem_range.mp (mem_filter.mp hi).1
      have r := mem_range.mp (mem_filter.mp hj).1
      dsimp at eq
      omega
  have x : 5*A.card ≤ 2*N+C := up N
  have y : 9*N ≤ 20*B.card+D := low N
  omega

end
end OMA.R_oeis_a223084_R1
