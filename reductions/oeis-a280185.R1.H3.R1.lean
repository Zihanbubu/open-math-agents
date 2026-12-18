import OMAReductions.R_oeis_a280185_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a280185_R1_H3_R1
open Finset OMA.S_oeis_a280185
open scoped Classical
noncomputable section

-- The two tail estimates concern different projections of each decimal digit.
-- Constants are chosen with slack relative to the 21/100 length bound.

/-- The initial segment, including zero. -/
def H1 : Prop := ∀ n : ℕ, n < 6000 → (Nat.digits 10 (Nat.fib n)).sum ≤ n + 92

/-- One-sided discrepancy for odd digits, counted with multiplicity. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 ≤ n →
    let l := Nat.digits 10 (Nat.fib n)
    1000 * (l.map (fun d => d % 2)).sum ≤ 525*l.length + 31000

/-- One-sided discrepancy for the five pairs 01, 23, 45, 67, 89. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 ≤ n →
    let l := Nat.digits 10 (Nat.fib n)
    2000 * (l.map (fun d => d / 2)).sum ≤ 4235*l.length + 50000

theorem growth (n : ℕ) : Nat.fib n < 10^(21*n/100+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 100
    · have b : ∀ i : Fin 101, Nat.fib i.val < 10^(21*i.val/100+1) := by decide +kernel
      exact b ⟨n,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = k+101 := ⟨n-101,by omega⟩
    have r := ih (k+1) (by omega)
    rw [show 21*(k+101)/100+1 = 21*(k+1)/100+1+21 by omega,pow_add]
    have s : Nat.fib 100 + Nat.fib 101 ≤ 10^21 := by decide +kernel
    calc
      _ = Nat.fib k * Nat.fib 100 + Nat.fib (k+1) * Nat.fib 101 := Nat.fib_add k 100
      _ ≤ Nat.fib (k+1) * Nat.fib 100 + Nat.fib (k+1) * Nat.fib 101 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ Nat.fib_le_fib_succ) _
      _ = Nat.fib (k+1) * (Nat.fib 100 + Nat.fib 101) := (Nat.mul_add _ _ _).symm
      _ ≤ Nat.fib (k+1) * 10^21 := Nat.mul_le_mul_left _ s
      _ < _ := Nat.mul_lt_mul_of_pos_right r (by positivity)

theorem length_bound (n : ℕ) :
    (Nat.digits 10 (Nat.fib n)).length ≤ 21*n/100+1 := by
  by_cases z : Nat.fib n = 0
  · simp [z]
  have h := Nat.base_pow_length_digits_le 10 (Nat.fib n) (by decide) z
  have j := h.trans_lt (Nat.mul_lt_mul_of_pos_left (growth n) (by decide : 0 < 10))
  rw [← pow_succ'] at j
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp j)

theorem separate (l : List ℕ) :
    l.sum = (l.map (fun d => d%2)).sum + 2*(l.map (fun d => d/2)).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.sum_cons,List.map_cons]
    omega

theorem low (k n : ℕ) : Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ f n => n%10 + f (n/10)) k n ≤ (Nat.digits 10 n).sum := by
  let F := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ f n => n%10 + f (n/10))
  change F k n ≤ _
  have eq (j n : ℕ) : F (j+1) n = n%10 + F j (n/10) := rfl
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [eq]
    by_cases z : n = 0
    · subst n; simpa using ih 0
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) z,List.sum_cons]
    exact Nat.add_le_add_left (ih _) _

set_option maxRecDepth 4096 in
theorem point : 2711 ≤ (Nat.digits 10 (Nat.fib 2619)).sum := by
  refine le_trans ?_ (low 547 _)
  norm_num
  decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_oeis_a280185_R1.H3 := by
  intro h1 h2 h3 n
  have bound : (Nat.digits 10 (Nat.fib n)).sum ≤ n+92 := by
    by_cases small : n < 6000
    · exact h1 n small
    specialize h2 n (by omega)
    specialize h3 n (by omega)
    dsimp only at h2 h3
    have := length_bound n
    have := separate (Nat.digits 10 (Nat.fib n))
    omega
  unfold a
  have := point
  omega

end
end OMA.R_oeis_a280185_R1_H3_R1
