import OMAReductions.R_oeis_a262815_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a262815_R2_H1_R1
open Finset OMA.S_oeis_a262815
open scoped Classical
noncomputable section

open OMA.R_oeis_a262815_R2

/-- Norm representation for the cofactor. -/
def H1 : Prop := ∀ q : ℕ, 0 < q → (∀ p : ℕ, p.Prime → p%3 = 2 → Even (q.factorization p)) →
    ∃ a b : ℕ, q = a^2 + 3*b^2

/-- Outside an explicit image of small witnesses, find a cubic shift with
a factor in a narrow sector and even inert valuations on the cofactor. -/
def H2 : Prop := ∀ n : ℕ,
    n ∉ ([
      (0,0,0),(0,1,1),(1,1,1),(0,2,1),(0,2,2),(1,2,2),
      (0,2,3),(1,2,3),(0,3,3),(0,4,3),(0,3,4),(0,0,5),
      (1,6,4),(1,1,6),(1,3,6),(1,7,5),(1,10,4),(2,10,4),
      (0,10,5),(1,10,5),(0,11,6),(0,11,7),(0,9,8),(3,11,6),
      (1,13,7),(1,9,9),(4,11,7),(1,6,11),(1,16,7),(0,11,10),
      (3,9,10),(1,12,10),(2,12,10),(1,2,13),(1,18,8),(0,18,9),
      (0,12,12),(2,18,13),(1,23,13),(2,25,14),(1,17,18),(2,4,21),
      (1,26,15),(1,5,22),(1,5,24),(0,19,22),(0,11,24),(0,6,25),
      (1,18,23),(0,13,26),(1,32,20),(3,20,25),(0,11,28),(2,32,22),
      (2,38,19),(0,37,20),(0,36,22),(0,34,26),(0,13,32),(5,47,18),
      (0,35,32),(1,21,36),(2,23,38),(1,35,36),(0,57,25),(0,39,36),
      (2,64,24),(4,22,43),(0,67,41),(2,73,39),(0,7,60),(1,112,40),
      (4,18,83),(1,161,63)] : List (ℕ × ℕ × ℕ)).map
      (fun t => t.1^3 + t.2.1*(t.2.1+1)/2 + t.2.2*(3*t.2.2+1)/2) →
    ∃ x u v q : ℕ, v < u ∧ u < 3*v ∧ 0 < q ∧
      6*n+1 = 6*x^3 + (u^2+3*v^2)*q ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (q.factorization p)

theorem positive {n x y z : ℕ} (eq : x^3+y*(y+1)/2+z*(3*z+1)/2 = n) :
    0 < OMA.S_oeis_a262815.a n := by
  let h := n+x+y+z+2
  have hx : n < h^3 := by
    have hg : n < h := by unfold h; omega
    exact lt_of_lt_of_le hg (Nat.le_self_pow (by decide : 3 ≠ 0) h)
  have hy : n < h*(h+1)/2 := by
    have : 2*n+2 ≤ h*(h+1) := by unfold h; nlinarith
    omega
  have hz : n < h*(3*h+1)/2 := by
    have : 2*n+2 ≤ h*(3*h+1) := by unfold h; nlinarith
    omega
  rw [a_eq_card hx hy hz]
  apply card_pos.mpr
  refine ⟨(x,y,z),mem_filter.mpr ⟨?_,eq⟩⟩
  simp only [mem_product,mem_range]
  unfold h
  omega

theorem decode {n x r s : ℕ} (hr : r%6 = 1) (hs : s%2 = 1)
    (eq : 24*x^3 + r^2 + 3*s^2 = 24*n+4) :
    0 < OMA.S_oeis_a262815.a n := by
  let z := r/6
  let y := s/2
  rw [show r = 6*z+1 by unfold z; omega,show s = 2*y+1 by unfold y; omega] at eq
  have a : y*(y+1)%2 = 0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one y with t|t <;> rw [t]
  have b : z*(3*z+1)%2 = 0 := by
    rw [Nat.mul_mod,Nat.add_mod,Nat.mul_mod 3 z]
    rcases Nat.mod_two_eq_zero_or_one z with t|t <;> rw [t]
  have c : 2*x^3 + y*(y+1) + z*(3*z+1) = 2*n := by linarith
  apply positive (x := x) (y := y) (z := z)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a262815_R2.H1 := by
  intro forms sector n
  specialize sector n
  by_cases haveSector : ∃ x u v q : ℕ, v < u ∧ u < 3*v ∧ 0 < q ∧
      6*n+1 = 6*x^3 + (u^2+3*v^2)*q ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (q.factorization p)
  · obtain ⟨x,u,v,q,lo,hi,qp,eq,fac⟩ := haveSector
    obtain ⟨a,b,rfl⟩ := forms q qp fac
    let T : ℤ := (u:ℤ)*a-3*v*b
    let A := T.natAbs
    let B := v*a+u*b
    have vp : 0 < v := by omega
    have ang : A < 3*B := by
      have ab : 0 < a ∨ 0 < b := by
        by_contra! h
        simp [show a=0 by omega,show b=0 by omega] at qp
      have up : u*a < 3*v*a + 3*u*b + 3*v*b := by
        rcases ab with h|h <;> nlinarith
      have dn : 3*v*b < 3*v*a + 3*u*b + u*a := by
        rcases ab with h|h <;> nlinarith
      have g : 3*B = 3*v*a+3*u*b := by unfold B; ring
      have t : T = (↑(u*a):ℤ) - ↑(3*v*b) := by unfold T; push_cast; ring
      unfold A
      rcases Int.natAbs_eq T with ha|ha <;> omega
    have id : 6*n+1 = 6*x^3+(A^2+3*B^2) := by
      rw [eq]
      zify
      unfold A B
      rw [Int.natAbs_pow_two]
      unfold T
      push_cast
      ring
    have par : ¬ Even (A^2+3*B^2) := by rw [Nat.even_iff]; omega
    rw [Nat.even_add,Nat.even_pow,Nat.even_mul,Nat.even_pow] at par
    simp only [Nat.even_iff] at par
    have non : ¬ 3 ∣ A := by
      rintro ⟨j,hj⟩
      rw [hj] at id
      have d : 3 ∣ (3*j)^2 := dvd_trans (dvd_mul_right 3 j) (dvd_pow_self _ (by decide))
      omega
    have parity : (3*B+A)%2 = 1 := by omega
    by_cases r : (3*B+A)%6 = 1
    · let s := ((B:ℤ)-A).natAbs
      have hs : s%2=1 := by
        unfold s
        rcases Int.natAbs_eq ((B:ℤ)-A) with h|h <;> omega
      apply decode (x:=x) r hs
      zify
      unfold s
      rw [Int.natAbs_pow_two]
      zify at id
      linarith
    · have rr : (3*B-A)%6=1 := by
        have l : (3*B+A)%6 = 5 := by omega
        omega
      have ss : (A+B)%2=1 := by omega
      apply decode (x:=x) rr ss
      zify [ang.le]
      zify at id
      linarith
  · have mem := not_not.mp (mt sector haveSector)
    obtain ⟨⟨x,y,z⟩,_,eq⟩ := List.mem_map.mp mem
    exact positive (x:=x) (y:=y) (z:=z) eq

end
end OMA.R_oeis_a262815_R2_H1_R1
