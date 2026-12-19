import OMAReductions.R_oeis_a108069_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a108069_R2_H3_R1
open Finset
open scoped Classical
noncomputable section

/- For the upper cut B < C < T, scan only one extra index k < T-B.
   The endpoint of a lower block of length k is uniquely recoverable.
   Each question tests membership in a factorial sequence. -/
def H1 : Prop :=
  ∀ B C T k : ℕ, B+2 ≤ C → C+2 ≤ T → T < 2*B → T-C < k → k < T-B →
  let U := T.descFactorial (T-C)
  let m := ((range (B+1)).filter fun t => t.descFactorial k = U).sup id
  k < m → m.factorial * C.descFactorial (C-B) ∉ (range (B+1)).image Nat.factorial

def H2 : Prop :=
  ∀ B C T k : ℕ, B+2 ≤ C → C+2 ≤ T → T < 2*B → C-B < k → k < T-B →
  let V := C.descFactorial (C-B)
  let r := ((range (B+1)).filter fun t => t.descFactorial k = V).sup id
  k < r → (r-k).factorial ∉ Set.range (fun l : ℕ => l.factorial * T.descFactorial (T-C))

/- The multiplier c permits induction after removing either endpoint. -/
lemma adjacent (n : ℕ) :
    ∀ x y z D c : ℕ, x ≤ y → y ≤ z → z = x+n+1 →
    D ∣ c * y.descFactorial (y-x) →
    D ∣ c * z.descFactorial (z-y) →
    D ∣ c * n.factorial := by
  induction n with
  | zero =>
    intro x y z D c xy yz len L R
    rcases show y = x ∨ y = z by omega with e|e
    · subst y; simpa using L
    · subst y; simpa using R
  | succ n ih =>
    intro x y z D c xy yz len L R
    by_cases h : x = y
    · subst y; simp at L; exact dvd_mul_of_dvd_left L _
    by_cases h' : y = z
    · subst y; simp at R; exact dvd_mul_of_dvd_left R _
    have A : D ∣ (c*(x+1)) * n.factorial := by
      apply ih (x+1) y z D (c*(x+1)) (by omega) yz (by omega)
      · rw [show y-x = (y-(x+1))+1 by omega, Nat.descFactorial_succ,
          show y-(y-(x+1)) = x+1 by omega, ← mul_assoc] at L
        exact L
      · rw [mul_right_comm]
        exact dvd_mul_of_dvd_left R _
    have B : D ∣ (c*z) * n.factorial := by
      apply ih x y (z-1) D (c*z) xy (by omega) (by omega)
      · rw [mul_right_comm]
        exact dvd_mul_of_dvd_left L _
      · cases z with
        | zero => omega
        | succ z =>
          rw [show z+1-y = (z-y)+1 by omega, Nat.succ_descFactorial_succ, ← mul_assoc] at R
          exact R
    have dd := Nat.dvd_sub B A
    rw [← Nat.sub_mul, ← Nat.mul_sub, show z-(x+1) = n+1 by omega,
      mul_assoc, ← Nat.factorial_succ] at dd
    exact dd

lemma strict {k x y : ℕ} (pos : 0 < k) (ok : k ≤ x) (lt : x < y) :
    x.descFactorial k < y.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have h : 0 < x.descFactorial k := Nat.pos_of_ne_zero
      (fun e => by have := Nat.descFactorial_eq_zero_iff_lt.mp e; omega)
    have mono : x.descFactorial k ≤ y.descFactorial k := by
      by_cases zero : k = 0
      · simp [zero]
      exact (ih (by omega) (by omega)).le
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show x-k < y-k by omega) h)
      (Nat.mul_le_mul_left _ mono)

lemma inverse {B k x U : ℕ} (p : 0 < k) (kx : k ≤ x) (xb : x ≤ B)
    (eq : x.descFactorial k = U) :
    ((range (B+1)).filter fun t => t.descFactorial k = U).sup id = x := by
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    change t ≤ x
    by_contra! high
    exact (strict p kx high).ne (eq.trans (mem_filter.mp ht).2.symm)
  · exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega),eq⟩)

theorem main : H1 → H2 → OMA.R_oeis_a108069_R2.H3 := by
  intro h₁ h₂ l m r B C T pl lm mr rb bc ct tb xm yr _ p q _ _ outer inner
  have short : m-l < T-B ∨ r-m < T-B := by
    by_contra! far
    have A := dvd_trans (Nat.factorial_dvd_factorial far.1) p
    have D := dvd_trans (Nat.factorial_dvd_factorial far.2) q
    have div := adjacent (T-B-1) B C T (T-B).factorial 1 (by omega) (by omega)
      (by omega) (by simpa using D) (by simpa using A)
    rw [one_mul] at div
    have bad := Nat.le_of_dvd (Nat.factorial_pos _) div
    exact (not_lt_of_ge bad) ((Nat.factorial_lt (by omega : 0 < T-B-1)).mpr (by omega))
  rcases short with sh | sh
  · have hh := h₁ B C T (m-l) bc ct tb xm sh
    dsimp only at hh
    rw [inverse (B := B) (by omega) (by omega) (by omega) outer] at hh
    apply hh (by omega)
    refine mem_image.mpr ⟨r,mem_range.mpr (by omega),?_⟩
    rw [← inner, ← Nat.factorial_mul_descFactorial (by omega : r-m ≤ r),
      show r-(r-m) = m by omega]
  · have hh := h₂ B C T (r-m) bc ct tb yr sh
    dsimp only at hh
    rw [inverse (B := B) (by omega) (by omega) (by omega) inner] at hh
    apply hh (by omega)
    refine ⟨l,?_⟩
    rw [show r-(r-m) = m by omega, ← outer,
      ← Nat.factorial_mul_descFactorial (by omega : m-l ≤ m),
      show m-(m-l) = l by omega]

end
end OMA.R_oeis_a108069_R2_H3_R1
