import OMAStatements.S_oeis_a201051
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a201051_R1
open Finset OMA.S_oeis_a201051
open scoped Classical
noncomputable section

open Real

def H1 : Prop := ∀ x : ℝ, 13 ≤ x → x ≤ exp 20 → x < (1/50:ℝ)*(log x)^8

theorem small_endpoints : H1 := by
  intro x hx ux
  have e : exp (5/2) < 61/5 := by
    by_contra! h
    have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 61/5) h 2
    have hi := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5
    rw [← exp_nat_mul, show (2:ℕ)*(5/2:ℝ) = 5 by norm_num] at lo
    rw [← exp_nat_mul, show (5:ℕ)*(1:ℝ) = 5 by norm_num] at hi
    norm_num at lo hi
    linarith
  have f : exp (5/16) < 3/2 := by
    by_contra! h
    have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) h 8
    rw [← exp_nat_mul, show (8:ℕ)*(5/16:ℝ) = 5/2 by norm_num] at lo
    norm_num at lo
    linarith
  have px : 0 < x := by linarith
  let t := log x
  have ht : 5/2 ≤ t := by
    apply exp_le_exp.mp
    dsimp [t]
    rw [exp_log px]
    linarith
  have ut : t ≤ 20 := (log_le_iff_le_exp px).2 ux
  let a := (20-t)/(20-5/2)
  let b := (t-5/2)/(20-5/2)
  have ha : 0 ≤ a := by dsimp [a];positivity
  have hb : 0 ≤ b := by dsimp [b];positivity
  have hab : a+b = 1 := by unfold a b;ring
  have h := convexOn_exp.2 (Set.mem_univ (5/16:ℝ)) (Set.mem_univ (5/2:ℝ)) ha hb hab
  simp only [smul_eq_mul] at h
  rw [show a*(5/16)+b*(5/2)=t/8 by unfold a b;ring] at h
  have bound : (49/30)*exp (t/8) < t := by
    have r := mul_le_mul_of_nonneg_left e.le hb
    have s := mul_le_mul_of_nonneg_left f.le ha
    have z : 49/30*(a*(3/2)+b*(61/5)) < t := by unfold a b;ring_nf;linarith
    linarith
  have r := pow_lt_pow_left₀ bound (by positivity) (by decide : (8:ℕ) ≠ 0)
  rw [mul_pow, ← exp_nat_mul, show (8:ℕ)*(t/8:ℝ) = t by push_cast;ring] at r
  change (49/30)^8 * exp (log x) < (log x)^8 at r
  rw [exp_log px] at r
  linarith

private def starts (q : ℕ) : Finset ℕ := (range q).filter fun x =>
  (q:ℝ)-x < (1/50:ℝ)*(log q)^8 ∧ x%210 = 11 ∧ x.Prime ∧ (x+2).Prime ∧
    (x+6).Prime ∧ (x+8).Prime ∧ (x+12).Prime ∧ (x+18).Prime

def H2 : Prop := ∀ q : ℕ, IsSeptuplet q → exp 20 < q →
  (log q)^2/100 < ((starts q).card : ℝ)

def H3 : Prop := ∀ q : ℕ, IsSeptuplet q → exp 20 < q →
  ∑ x ∈ starts q, ((1:ℝ) - if (x+20).Prime then log q else 0) ≤ (log q)^2/100

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a201051.main := by
  intro small count err p q hpq
  obtain ⟨sp,sq,lt,next⟩ := hpq
  have low : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num [IsSeptuplet] at sp
  have lq : 13 ≤ q := by
    by_contra! h
    have eq : q = 12 := by omega
    rw [eq] at sq
    norm_num [IsSeptuplet] at sq
  rcases le_or_gt (q:ℝ) (exp 20) with h|h
  · exact lt_of_le_of_lt (sub_le_self _ (by positivity)) (small q (by exact_mod_cast lq) h)
  by_contra! bad
  have eq : (∑ x ∈ starts q, ((1:ℝ) - if (x+20).Prime then log q else 0)) =
      ∑ _x ∈ starts q, (1:ℝ) := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨h1,w,_,a,b,c,d,e,f⟩ := mem_filter.mp hx
    have xp : p < x := by
      by_contra! z
      have : (x:ℝ) ≤ p := by exact_mod_cast z
      linarith
    have miss : ¬(x+20).Prime := fun r =>
      (mem_range.mp h1).not_ge (next x ⟨a,b,c,d,e,f,r⟩ xp)
    simp [miss]
  have h3 := err q sq h
  rw [eq] at h3
  simp only [sum_const,nsmul_eq_mul,mul_one] at h3
  exact (count q sq h).not_ge h3

end
end OMA.R_oeis_a201051_R1
