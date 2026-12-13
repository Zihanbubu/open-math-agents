import FormalConjectures.OEIS.«238902»

/-!
# Triangular plateaus versus signed boundary displacement
Credit: @Zihanbubu

In the comparison measure, every tenth positive triangular level is
replaced by its predecessor. H1 concerns lengths only, H2 the signed
locations of jumps within blocks. The bounds are conjectural.
-/
namespace OMA.R_OeisA238902_conjecture_2_R2
open Finset

open scoped Classical in
def H1 : Prop := ∀ n : ℕ, 0 < n →
  let f := fun i => Nat.primeCounting (Nat.primeCounting i)
  let shift := fun m : ℕ => m.IsTriangular ∧ m ≠ 0 ∧ (Nat.sqrt (8*m+1)/2)%10 = 0
  let A := fun i => if (f i).IsTriangular then (1 : ℤ) else 0
  let G := fun i => if ((f i).IsTriangular ∧ ¬shift (f i)) ∨ shift (f i + 1)
    then (1 : ℤ) else 0
  let K := (n+1)/2
  let V := ∑ k ∈ range K, ∑ j ∈ range n, G (k*n+j+1)
  2*V ≤ 2*(∑ k ∈ range K, ∑ j ∈ range n, A (k*n+j+1)) + (n : ℤ)

open scoped Classical in
def H2 : Prop := ∀ n : ℕ, 0 < n →
  let f := fun i => Nat.primeCounting (Nat.primeCounting i)
  let shift := fun m : ℕ => m.IsTriangular ∧ m ≠ 0 ∧ (Nat.sqrt (8*m+1)/2)%10 = 0
  let A := fun i => if (f i).IsTriangular then (1 : ℤ) else 0
  let G := fun i => if ((f i).IsTriangular ∧ ¬shift (f i)) ∨ shift (f i + 1)
    then (1 : ℤ) else 0
  let K := (n+1)/2
  let V := ∑ k ∈ range K, ∑ j ∈ range n, G (k*n+j+1)
  let J := ∑ k ∈ range K, ∑ j ∈ range n, (j : ℤ)*(A (k*n+j+1) - A (k*n+j))
  (n : ℤ) < 2*V + 2*J

lemma block (A : ℕ → ℤ) (b l : ℕ) :
    (∑ j ∈ range l, A (b+j+1)) +
      (∑ j ∈ range l, (j : ℤ)*(A (b+j+1)-A (b+j))) = (l : ℤ)*A (b+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ, ← Nat.add_assoc]
    linear_combination ih

theorem main : H1 → H2 → type_of% @OeisA238902.conjecture_2 := by
  classical
  intro h₁ h₂ n hn
  let f := fun i => Nat.primeCounting (Nat.primeCounting i)
  let shift := fun m : ℕ => m.IsTriangular ∧ m ≠ 0 ∧ (Nat.sqrt (8*m+1)/2)%10 = 0
  let A := fun i => if (f i).IsTriangular then (1 : ℤ) else 0
  let G := fun i => if ((f i).IsTriangular ∧ ¬shift (f i)) ∨ shift (f i + 1)
    then (1 : ℤ) else 0
  let K := (n+1)/2
  let V := ∑ k ∈ range K, ∑ j ∈ range n, G (k*n+j+1)
  let J := ∑ k ∈ range K, ∑ j ∈ range n, (j : ℤ)*(A (k*n+j+1) - A (k*n+j))
  let W := ∑ k ∈ range K, ∑ j ∈ range n, A (k*n+j+1)
  have hw : 2*V ≤ 2*W + (n : ℤ) := h₁ n hn
  have hj : (n : ℤ) < 2*V + 2*J := h₂ n hn
  by_contra h
  have hz : W + J = 0 := by
    unfold W J
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro k hk
    rw [block A (k*n) n, ← Nat.succ_mul]
    have hm : ¬ (f ((k+1)*n)).IsTriangular := fun hq =>
      h ⟨k+1, Nat.succ_pos _, Nat.succ_le_of_lt (mem_range.mp hk), hq⟩
    simp [A, hm]
  omega

end OMA.R_OeisA238902_conjecture_2_R2
