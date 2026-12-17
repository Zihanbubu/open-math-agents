import OMAReductions.R_oeis_a088258_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a088258_R1_H1_R1
open Finset OMA.S_oeis_a088258
open scoped Classical
noncomputable section

private theorem thin : ∃ B : ℕ, ∀ n ≥ B, 4 * (primorial n)^4 < n.factorial := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (256:ℝ)).eventually_lt_const
    (show (0:ℝ) < 1 / 4 by norm_num)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 h
  refine ⟨B,fun n hn => ?_⟩
  have z : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h' := (div_lt_iff₀ z).mp (hB n hn)
  have r : 4 * (256:ℝ)^n < n.factorial := by linarith
  calc
    4 * (primorial n)^4 ≤ 4 * (4^n)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (primorial_le_four_pow _) _)
    _ = 4 * 256^n := by rw [←pow_mul,mul_comm n, pow_mul]; rfl
    _ < n.factorial := by exact_mod_cast r

/-- Unbounded hits with only one distinct prime factor, on either side. -/
def H1 : Prop := ∀ B : ℕ, ∃ n p k : ℕ, B < n ∧ p.Prime ∧ 0 < k ∧
  (n.factorial + 1 = p^k ∨ n.factorial - 1 = p^k)

/-- An abc-type lower bound specialized to consecutive integers at a factorial.
The auxiliary r can be any positive multiple of the radical of m. -/
def H2 : Prop := ∃ B : ℕ, ∀ n m r : ℕ, B < n → 0 < r →
  (n.factorial + 1 = m ∨ n.factorial - 1 = m) →
  (∀ q : ℕ, q.Prime → q ∣ m → q ∣ r) →
  n.factorial^3 ≤ (primorial n)^4 * r^4

theorem main : H1 → H2 → OMA.R_oeis_a088258_R1.H1 := by
  rintro hits ⟨C,rad⟩
  obtain ⟨D,hD⟩ := thin
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,cap⟩
  obtain ⟨n,p,k,large,hp,pos,side⟩ := hits (max B (max C D))
  have hk : k = 1 := by
    by_contra bad
    have hn := Nat.factorial_pos n
    have h : p^2 ≤ 2*n.factorial := by
      refine (Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)).trans ?_
      omega
    have g := rad n (p^k) p (by omega) hp.pos side
      (fun q hq d => hq.dvd_of_dvd_pow d)
    apply g.not_gt
    calc
      (primorial n)^4 * p^4 ≤ (primorial n)^4 * (2*n.factorial)^2 := by
        rw [show (4:ℕ) = 2*2 by rfl, pow_mul p]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = 4 * (primorial n)^4 * n.factorial^2 := by ring
      _ < n.factorial * n.factorial^2 :=
        Nat.mul_lt_mul_of_pos_right (hD n (by omega)) (by positivity)
      _ = n.factorial^3 := by ring
  rw [hk,pow_one] at side
  apply (show B < n by omega).not_ge
  apply cap
  rcases side with h|h
  · exact Or.inl (h.symm ▸ hp : (n.factorial+1).Prime)
  · exact Or.inr (h.symm ▸ hp : (n.factorial-1).Prime)

end
end OMA.R_oeis_a088258_R1_H1_R1
