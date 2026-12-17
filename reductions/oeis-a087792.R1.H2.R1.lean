import OMAReductions.R_oeis_a087792_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a087792_R1_H2_R1
open Finset OMA.S_oeis_a087792
open scoped Classical
noncomputable section

/- The lower and upper envelopes for the ceiling orbit differ by
   2*(3/4)^n. An open interval of length one inside this uncertainty
   window suffices because 1 mod 4 is a forbidden ceiling. -/
private lemma defect (k : ℕ) :
    4*(⌈S^[k] 1⌉ : ℤ) ≤ 3*(⌈S^[k+1] 1⌉ : ℤ) ∧ 3*(⌈S^[k+1] 1⌉ : ℤ) ≤ 4*(⌈S^[k] 1⌉ : ℤ) + 2 := by
  have h : S^[k+1] 1 = (4/3 : ℚ) * (⌈S^[k] 1⌉ : ℤ) := by rw [Function.iterate_succ_apply']; rfl
  have hl : S^[k+1] 1 ≤ ((⌈S^[k+1] 1⌉ : ℤ) : ℚ) := Int.le_ceil _
  have hu : ((⌈S^[k+1] 1⌉ : ℤ) : ℚ) < S^[k+1] 1 + 1 := Int.ceil_lt_add_one _
  have h1 : 4*(⌈S^[k] 1⌉ : ℤ) ≤ 3*(⌈S^[k+1] 1⌉ : ℤ) := by
    exact_mod_cast (show 4*((⌈S^[k] 1⌉ : ℤ):ℚ) ≤ 3*(⌈S^[k+1] 1⌉ : ℤ) by linarith)
  have h2 : 3*(⌈S^[k+1] 1⌉ : ℤ) < 4*(⌈S^[k] 1⌉ : ℤ) + 3 := by
    exact_mod_cast (show 3*((⌈S^[k+1] 1⌉ : ℤ):ℚ) < 4*(⌈S^[k] 1⌉ : ℤ) + 3 by linarith)
  omega

def H1 : Prop :=
  let c (n : ℕ) : ℤ := ⌈S^[n] 1⌉
  let α : ℝ := sSup (Set.range fun n : ℕ => (c n : ℝ)/(4/3 : ℝ)^n)
  ∀ n : ℕ, (c n : ℝ) ≤ α*(4/3 : ℝ)^n ∧ α*(4/3 : ℝ)^n ≤ c n + 2

def H2 : Prop :=
  let c (n : ℕ) : ℤ := ⌈S^[n] 1⌉
  let α : ℝ := sSup (Set.range fun n : ℕ => (c n : ℝ)/(4/3 : ℝ)^n)
  ∀ B : ℕ, ∃ n > B, ∃ t : ℤ,
  4*(t:ℝ)+1 < α*(4/3 : ℝ)^n ∧ α*(4/3 : ℝ)^n < 4*(t:ℝ)+2

theorem main : H1 → H2 → OMA.R_oeis_a087792_R1.H2 := by
  let c (n : ℕ) : ℤ := ⌈S^[n] 1⌉
  let α : ℝ := sSup (Set.range fun n : ℕ => (c n : ℝ)/(4/3 : ℝ)^n)
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨n,hn,t,hl,hu⟩ := h2 b
  refine ⟨n, ?_, hn⟩
  obtain ⟨lo,hi⟩ := h1 n
  have l : 4*t+1 < c n+2 := by exact_mod_cast hl.trans_le hi
  have u : c n < 4*t+2 := by exact_mod_cast lo.trans_lt hu
  cases n with
  | zero => omega
  | succ k =>
    have h : 4*c k ≤ 3*c (k+1) ∧ 3*c (k+1) ≤ 4*c k + 2 := defect k
    have he : 3 ∣ 4*c k := by
      refine ⟨c (k+1), ?_⟩
      have e : c (k+1) = 4*t := by
        have : c (k+1) ≠ 4*t+1 := by
          intro h0
          rw [h0] at h
          have : 3*t < c k ∧ c k < 3*t+1 := by omega
          omega
        omega
      rw [e] at h ⊢
      have : c k = 3*t := by omega
      omega
    -- Denominator calculation adapted from integer_step in oeis-a087792.R1.H3.R1.
    change P (k+1)
    unfold P
    rw [Function.iterate_succ_apply']
    change ((4/3 : ℚ) * c k).den = 1
    have eq : (4/3 : ℚ) * c k = ((4*c k : ℤ) : ℚ) / (3 : ℤ) := by push_cast; ring
    rw [eq, Rat.den_div_intCast_eq_one_iff _ _ (by norm_num)]
    exact he

end
end OMA.R_oeis_a087792_R1_H2_R1

