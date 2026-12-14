import OMAReductions.R_OeisA87455_conjecture_R1

-- Reduction OeisA87455.conjecture.R1.H1.R2 of step OeisA87455.conjecture.R1.H1
-- Credit: @Zihanbubu

/-!
Shrinking targets instead of exact logarithmic identities. A mixed relation
forces infinitely many common rational approximations at order 1/q^2 with
one fixed loss. H1 is a one-dimensional Dirichlet task. H2 is a genuine
simultaneous Diophantine estimate, stronger than mere independence.
No assumption on transcendence of the individual exponentials is used.
-/
namespace OMA.R_OeisA87455_conjecture_R1_H1_R2

def H1 : Prop :=
  ∀ L : ℕ, ∃ k > L, ∃ u : ℤ,
    (k : ℝ) * |k * Real.logb 10 (Real.sqrt 3) - (u : ℝ)| ≤ 1

def H2 : Prop :=
  ∀ C : ℝ, ∃ L : ℕ, ∀ m > L, ∀ u v : ℤ,
    C < (m : ℝ) * (|m * Real.logb 10 (Real.sqrt 3) - (u : ℝ)| +
      |m * (Real.arctan (Real.sqrt 2) / Real.pi) - (v : ℝ)|)

theorem clearRat (a b : ℚ) (x y : ℝ) (eq : y = a + b*x) :
    ∃ (D : ℕ) (A B : ℤ), 0 < D ∧ D*y = A + B*x := by
  refine ⟨a.den*b.den,a.num*b.den,b.num*a.den,Nat.mul_pos a.den_pos b.den_pos,?_⟩
  have ha : (a.den : ℝ) * a = a.num := by exact_mod_cast Rat.den_mul_eq_num a
  have hb : (b.den : ℝ) * b = b.num := by exact_mod_cast Rat.den_mul_eq_num b
  rw [eq]
  push_cast
  rw [← ha, ← hb]
  ring

theorem transfer (x y : ℝ)
    (ap : ∀ L : ℕ, ∃ k > L, ∃ u : ℤ, (k : ℝ)*|k*x-u| ≤ 1)
    (sep : ∀ C : ℝ, ∃ L : ℕ, ∀ m > L, ∀ u v : ℤ,
      C < (m : ℝ) * (|m*x-u| + |m*y-v|))
    (a b : ℚ) (eq : y = a + b*x) : False := by
  obtain ⟨D,A,B,hD,h⟩ := clearRat a b x y eq
  obtain ⟨L,hL⟩ := sep ((D : ℝ)*(D+|(B : ℝ)|))
  obtain ⟨k,hk,u,hu⟩ := ap L
  have gt : L < D*k := hk.trans_le (Nat.le_mul_of_pos_left k hD)
  have hx := hL (D*k) gt ((D : ℤ)*u) (A*k+B*u)
  push_cast at hx
  have h1 : (D : ℝ)*k*x - D*u = D*(k*x-u) := by ring
  have h2 : (D : ℝ)*k*y - (A*k+B*u) = B*(k*x-u) := by
    linear_combination (k : ℝ) * h
  rw [h1,h2,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (D : ℝ) by positivity)] at hx
  apply hx.not_ge
  convert mul_le_mul_of_nonneg_left hu (show 0 ≤ (D : ℝ)*(D+|(B : ℝ)|) by positivity) using 1 <;> ring

theorem main : H1 → H2 → OMA.R_OeisA87455_conjecture_R1.H1 := by
  intro ha hb a b c _ hc he
  refine transfer _ _ ha hb (-a/c) (-b/c) ?_
  have h : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  push_cast
  generalize Real.arctan (Real.sqrt 2) / Real.pi = z at he ⊢
  field_simp
  linarith



end OMA.R_OeisA87455_conjecture_R1_H1_R2
