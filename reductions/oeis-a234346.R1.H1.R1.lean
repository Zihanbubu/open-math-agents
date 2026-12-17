import OMAReductions.R_oeis_a234346_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a234346_R1_H1_R1
open Finset OMA.S_oeis_a234346
open scoped Classical
noncomputable section

/- On the diagonal N = 2 * 3^(k+1) - 1 use the trace of cubing.
   H1 concerns just one integer orbit. H2 is a local order bound,
   independent of N, suggested by the two roots of X^2+3X+1. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k > B, (2*3^(k+1)-1 : ℤ) ∣ (fun x : ℤ => x^3-3*x)^[k] (-3) + 1

def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 3 < p →
    (p : ℤ) ∣ (fun x : ℤ => x^3-3*x)^[k] (-3) + 1 → 3^(k+1) ≤ p+1

theorem main : H1 → H2 → OMA.R_oeis_a234346_R1.H1 := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k,hk,he⟩ := h1 (b+1)
  let m : ℕ := 3^(k+1)
  let n := 2*m-1
  have lo : 9 ≤ m := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 2 ≤ k+1 by omega)
  have big : b < m := by
    have ht : k+1 < (3:ℕ)^(k+1) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    unfold m
    omega
  refine ⟨n, ?_, by unfold n; omega⟩
  refine ⟨?_, k+1, k+1, by omega, by omega, by unfold n m; omega⟩
  by_contra h
  let p := n.minFac
  have hn : 0 < n := by unfold n; omega
  have hp : p.Prime := Nat.minFac_prime (by unfold n; omega)
  have hd : p ∣ n := Nat.minFac_dvd _
  have hs : p^2 ≤ n := Nat.minFac_sq_le_self hn h
  have h3 : 3 < p := by
    have hp2 := hp.two_le
    have hm : 3 ∣ m := ⟨3^k,by unfold m; rw [pow_succ, mul_comm]⟩
    by_contra hc
    unfold n at hd
    rcases (show p=2 ∨ p=3 by omega) with ep|ep <;> rw [ep] at hd <;> omega
  have hc : (p : ℤ) ∣ (2*3^(k+1)-1 : ℤ) := by
    have hcast : (n : ℤ) = 2*3^(k+1)-1 := by
      unfold n
      rw [Nat.cast_sub (by omega)]
      unfold m
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hd
  have lim : m ≤ p+1 := h2 p k hp h3 (dvd_trans hc he)
  unfold n at hs
  have ht : p^2 ≤ 2*p+2 := by omega
  nlinarith [Nat.mul_le_mul (show 4 ≤ p by omega) (show 4 ≤ p by omega), show 4*p ≤ p*p from Nat.mul_le_mul_right p h3]

end
end OMA.R_oeis_a234346_R1_H1_R1

