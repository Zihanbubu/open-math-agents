import OMAReductions.R_oeis_a031924_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a031924_R1_H1_R1
open Finset OMA.S_oeis_a031924
open scoped Classical
noncomputable section

/- Keep the squarefree restriction to remove all higher prime powers.
   The three estimates concern signed divisor sums only. No prime-pair
   estimate is used as an input. -/
open ArithmeticFunction

private def rows (x : ℕ) :=
  (Ico x (2*x)).filter fun m => Squarefree (30*m+23) ∧ Squarefree (30*m+29)

private def term (d : ℕ) : ℝ := (moebius d : ℝ) * ArithmeticFunction.log d
private def lo (x n : ℕ) := ∑ d ∈ n.divisors.filter (fun d => d^3 ≤ x), term d
private def hi (x n : ℕ) := ∑ d ∈ n.divisors.filter (fun d => ¬ d^3 ≤ x), term d

def H1 : Prop := ∃ B : ℕ, ∀ x > B,
  3 * (x : ℝ) ≤ ∑ m ∈ rows x, lo x (30*m+23) * lo x (30*m+29)

def H2 : Prop := ∃ B : ℕ, ∀ x > B,
  -(x : ℝ) ≤ ∑ m ∈ rows x, (lo x (30*m+23) * hi x (30*m+29) +
    hi x (30*m+23) * lo x (30*m+29))

def H3 : Prop := ∃ B : ℕ, ∀ x > B,
  -(x : ℝ) ≤ ∑ m ∈ rows x, hi x (30*m+23) * hi x (30*m+29)

private lemma extract {x n : ℕ} (hs : Squarefree n)
    (hne : lo x n + hi x n ≠ 0) : n.Prime := by
  apply Nat.squarefree_and_prime_pow_iff_prime.mp
  refine ⟨hs, vonMangoldt_ne_zero_iff.mp ?_⟩
  unfold lo hi at hne
  rw [sum_filter_add_sum_filter_not] at hne
  intro hz
  apply hne
  exact sum_moebius_mul_log_eq.trans (by rw [hz, neg_zero])

private lemma gap {m : ℕ} (p : Nat.Prime (30*m+23)) (q : Nat.Prime (30*m+29)) :
    isGap6Prime (30*m+23) := by
  refine ⟨p, q, ?_⟩
  intro k h klt hk
  have a := hk.eq_one_or_self_of_dvd 2
  have b := hk.eq_one_or_self_of_dvd 3
  have c := hk.eq_one_or_self_of_dvd 5
  have cases' : k = 30*m+24 ∨ k = 30*m+25 ∨ k = 30*m+26 ∨
      k = 30*m+27 ∨ k = 30*m+28 := by omega
  rcases cases' with h'|h'|h'|h'|h'
  · have := a ⟨15*m+12, by omega⟩
    omega
  · have := c ⟨6*m+5, by omega⟩
    omega
  · have := a ⟨15*m+13, by omega⟩
    omega
  · have := b ⟨10*m+9, by omega⟩
    omega
  · have := a ⟨15*m+14, by omega⟩
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a031924_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  apply Set.infinite_of_forall_exists_gt
  intro t
  let x := t+A+B+C+1
  have ha := hA x (by unfold x; omega)
  have hb := hB x (by unfold x; omega)
  have hc := hC x (by unfold x; omega)
  by_contra ht
  have hzero : ∀ m ∈ rows x, lo x (30*m+23) * lo x (30*m+29) +
      (lo x (30*m+23) * hi x (30*m+29) + hi x (30*m+23) * lo x (30*m+29)) +
      hi x (30*m+23) * hi x (30*m+29) = 0 := by
    intro m hm
    obtain ⟨hr,hs,hs'⟩ := mem_filter.mp hm
    have hm' := (mem_Ico.mp hr).1
    have hz : (lo x (30*m+23) + hi x (30*m+23)) *
        (lo x (30*m+29) + hi x (30*m+29)) = 0 := by
      by_contra h
      exact ht ⟨30*m+23, gap (extract hs (left_ne_zero_of_mul h))
        (extract hs' (right_ne_zero_of_mul h)), by unfold x at hm'; omega⟩
    linarith only [hz]
  have hsum := sum_eq_zero hzero
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hx : (0 : ℝ) < x := by unfold x; positivity
  linarith

end
end OMA.R_oeis_a031924_R1_H1_R1

