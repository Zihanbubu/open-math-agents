import OMAReductions.R_oeis_a307792_R1_H1_R2
import Mathlib

/-! Digit statistics for the first odd-exponent branch of @sturdy4days.
The valuation of 0 in Nat.factorization is taken as zero. Thus the
statistics below are defined even on strings with zeros. In decimal,
the 3-score counts threes plus twice the nines, and the 7-score counts
sevens. Both bounds concern all the indicated triangles, with no
hypothesis of a restricted alphabet or a digit product identity. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a307792_R1_H1_R2_H2_R1
open Finset
open scoped Classical
noncomputable section

private def idx (a b : ℕ) := 3^(4*a+1)*7^(4*b+1)
private def tri (a b : ℕ) := idx a b * (idx a b + 1) / 2
private def score (p : ℕ) (l : List ℕ) :=
  (l.map fun d => if 2 ∣ d then 0 else d.factorization p).sum

private theorem add_digits (p : ℕ) (l : List ℕ) (nz : l.prod ≠ 0) (od : ¬ 2 ∣ l.prod) :
    score p l = l.prod.factorization p := by
  induction l with
  | nil => simp [score]
  | cons d l ih =>
    rw [List.prod_cons] at nz od ⊢
    obtain ⟨hd,hl⟩ := mul_ne_zero_iff.mp nz
    have nd : ¬ 2 ∣ d := fun h => od (dvd_mul_of_dvd_left h _)
    have nl : ¬ 2 ∣ l.prod := fun h => od (dvd_mul_of_dvd_right h _)
    rw [Nat.factorization_mul hd hl, Finsupp.add_apply, ← ih hl nl]
    simp [score,nd]

private def hit : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, t => decide (t ≠ 0) && (decide (t%2 = 0) || hit k (t/10))

private theorem even_of_hit (k t : ℕ) (h : hit k t = true) :
    2 ∣ (Nat.digits 10 t).prod := by
  induction k generalizing t with
  | zero => simp [hit] at h
  | succ k ih =>
    simp only [hit,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h.1),List.prod_cons]
    rcases h.2 with he|hr
    · exact dvd_mul_of_dvd_left (show 2 ∣ t%10 by omega) _
    · exact dvd_mul_of_dvd_right (ih _ hr) _

set_option maxHeartbeats 1500000 in
private theorem initial : ∀ a b : Fin 14, a.val+b.val < 14 →
    hit 9 (tri a.val b.val) = true := by
  decide +kernel

private theorem tail (a b : ℕ)
    (h : (Nat.digits 10 (tri a b)).prod = idx a b) : 14 ≤ a+b := by
  by_contra! lt
  have dv := even_of_hit _ _ (initial ⟨a,by omega⟩ ⟨b,by omega⟩ lt)
  change 2 ∣ (Nat.digits 10 (tri a b)).prod at dv
  rw [h] at dv
  have o : Odd (idx a b) :=
    (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 7))
  exact (Nat.not_even_iff_odd.mpr o) (even_iff_two_dvd.mpr dv)

/-- Upper bound for the weighted frequency of digits 3 and 9. -/
def H1 : Prop := ∀ a b : ℕ, 14 ≤ a+b →
  5 * score 3 (Nat.digits 10 (tri a b)) ≤ 14*(a+b)+6

/-- Upper bound for the frequency of the digit 7. -/
def H2 : Prop := ∀ a b : ℕ, 14 ≤ a+b →
  5 * score 7 (Nat.digits 10 (tri a b)) ≤ 6*(a+b)+3

theorem main : H1 → H2 → OMA.R_oeis_a307792_R1_H1_R2.H2 := by
  intro s t a b
  change (Nat.digits 10 (tri a b)).prod ≠ idx a b
  intro eq
  have ge := tail a b eq
  have nz : (Nat.digits 10 (tri a b)).prod ≠ 0 := by rw [eq]; unfold idx; positivity
  have x := s a b ge
  have y := t a b ge
  have od : ¬ 2 ∣ (Nat.digits 10 (tri a b)).prod := by
    rw [eq, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact (Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 7))
  rw [add_digits _ _ nz od,eq] at x y
  have e : (idx a b).factorization = Finsupp.single 3 (4*a+1) + Finsupp.single 7 (4*b+1) := by
    unfold idx
    rw [Nat.factorization_mul (by positivity) (by positivity),
      (show Nat.Prime 3 by decide).factorization_pow,
      (show Nat.Prime 7 by decide).factorization_pow]
  norm_num [e,Finsupp.single_apply] at x y
  omega

end
end OMA.R_oeis_a307792_R1_H1_R2_H2_R1

