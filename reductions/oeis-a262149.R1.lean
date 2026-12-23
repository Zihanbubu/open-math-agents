import OMAStatements.S_oeis_a262149
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a262149_R1
open Finset OMA.S_oeis_a262149
open scoped Classical
noncomputable section

private theorem rank {P : ℕ → Prop} (inf : (Set.ofPred P).Infinite)
    (pos : ∀ x, P x → 0 < x) (n : ℕ) : n+1 ≤ Nat.nth P n := by
  induction n with
  | zero => exact pos _ (Nat.nth_mem_of_infinite inf _)
  | succ n ih =>
    have lt : Nat.nth P n < Nat.nth P (n+1) := Nat.nth_strictMono inf (by omega)
    omega

private theorem growth (x : ℕ) (hx : 0 < x) :
    2^(if Even x then Nat.log 2 (2 * Nat.nth Nat.Prime (x/2-1) / x) else 0) * x ≤ 2 * f x := by
  unfold f
  split_ifs with e
  · have le := rank (P := Nat.Prime) Nat.infinite_setOfPred_prime (fun _ h => h.pos) (x/2-1)
    obtain ⟨j,hj⟩ := e
    have lower : x ≤ 2 * Nat.nth Nat.Prime (x/2-1) := by omega
    have b := (Nat.le_div_iff_mul_le hx).mpr (show 1*x ≤ 2 * Nat.nth Nat.Prime (x/2-1) by omega)
    exact (Nat.le_div_iff_mul_le hx).mp (Nat.pow_log_le_self 2 (by omega))
  · have inf : (Set.ofPred (fun y : ℕ => 0 < y ∧ ¬ y.Prime)).Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro n
      exact ⟨2*(n+2),⟨by omega,Nat.not_prime_of_dvd_of_ne (dvd_mul_right 2 _) (by decide)
        (by omega)⟩,by omega⟩
    have le := rank inf (fun _ h => h.1) ((x+1)/2-1)
    rw [pow_zero,one_mul]
    omega

private theorem drift (N : ℕ) :
    0 < a N ∧ 2^(∑ i ∈ range N, if Even (a i) then
      Nat.log 2 (2 * Nat.nth Nat.Prime (a i/2-1) / a i) else 0) * 50 ≤ 2^N * a N := by
  induction N with
  | zero => simp [a]
  | succ n ih =>
    have eq : a (n+1) = f (a n) := Function.iterate_succ_apply' _ _ _
    have g := growth _ ih.1
    rw [← eq] at g
    constructor
    · have hp := ih.1
      by_contra! h
      rw [show a (n+1) = 0 by omega,mul_zero] at g
      exact (not_lt_of_ge g) (by positivity)
    · rw [sum_range_succ,pow_add,pow_succ,mul_right_comm _ _ 50]
      apply le_trans (Nat.mul_le_mul_right _ ih.2)
      rw [mul_assoc,mul_comm (a n),mul_assoc]
      exact Nat.mul_le_mul_left _ g

def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ, N ≤ 4 * ((range N).filter fun i => Even (a i)).card + C

def H2 : Prop := ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
  let E := (range N).filter fun i => Even (a i)
  5 * E.card ≤ ∑ i ∈ E, Nat.log 2 (2 * Nat.nth Nat.Prime (a i/2-1) / a i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262149.main := by
  rintro ⟨C,freq⟩ ⟨L,mass⟩ n hn ret
  have rep (k : ℕ) : a (k*n) = 50 := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [Nat.succ_mul, a, Function.iterate_add_apply,show f^[n] 50 = 50 from ret]
      exact ih
  let N := (L+5*C+1)*n
  have large : L+5*C+1 ≤ N := Nat.le_mul_of_pos_right _ hn
  have b := (drift N).2
  rw [show a N = 50 from rep _] at b
  have lim := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (Nat.le_of_mul_le_mul_right b (by decide))
  specialize mass N (by omega)
  let E := (range N).filter fun i => Even (a i)
  have bound : 5 * E.card ≤ N := by
    unfold E
    apply le_trans mass
    rw [sum_filter]
    exact lim
  have f' : N ≤ 4*E.card+C := freq N
  omega

end
end OMA.R_oeis_a262149_R1
