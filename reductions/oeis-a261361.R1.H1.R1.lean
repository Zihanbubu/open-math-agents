import OMAReductions.R_oeis_a261361_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a261361_R1_H1_R1
open Finset OMA.S_oeis_a261361
open scoped Classical
noncomputable section

/-- Order obstruction for a prime divisor of a repunit in base four. -/
def H1 : Prop := ∀ x r : ℕ, x.Prime → r.Prime → 3 < r → r ∣ 4^x - 1 → x ∣ r-1

/-- A first moment on a rank-filtered set. No primality test on the second value. -/
def H2 : Prop := ∀ K : ℕ, ∃ N : ℕ, K*N <
  ∑ x ∈ (range N).filter (fun x => x.Prime ∧ x % 3 = 2 ∧
      (Nat.count Nat.Prime x + 1).Prime ∧ (Nat.count Nat.Prime (2*x+1) + 1).Prime),
    Nat.gcd (2*x+1) (4^x-1)

theorem main : H1 → H2 → OMA.R_oeis_a261361_R1.H1 := by
  intro ord moment finite
  have detect {x : ℕ} (hx : x.Prime)
      (hm : x % 3 = 2) (ne : Nat.gcd (2*x+1) (4^x-1) ≠ 1) :
      (2*x+1).Prime := by
    let g := Nat.gcd (2*x+1) (4^x-1)
    let r := g.minFac
    have hr : r.Prime := Nat.minFac_prime ne
    have d : r ∣ 2*x+1 := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have big : 3 < r := by
      have := hr.two_le
      by_contra! le
      rcases (show r = 2 ∨ r = 3 by omega) with u|u <;> rw [u] at d <;> omega
    have dv := ord x r hx hr big (dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _))
    have xl := Nat.le_of_dvd (by omega : 0 < r-1) dv
    obtain ⟨a,ha⟩ := d
    have one : a = 1 := by
      by_contra bad
      by_cases z : a = 0
      · rw [z,mul_zero] at ha
        omega
      have large : 2 ≤ a := by omega
      nlinarith [show x < r by omega]
    rwa [ha,one,mul_one]
  obtain ⟨M,cap⟩ := (finite.image prime).bddAbove
  obtain ⟨N,h⟩ := moment (2*M+1)
  let S := (range N).filter (fun x => x.Prime ∧ x % 3 = 2 ∧
      (Nat.count Nat.Prime x + 1).Prime ∧ (Nat.count Nat.Prime (2*x+1) + 1).Prime)
  have rank (n : ℕ) (hn : n.Prime) : prime (Nat.count Nat.Prime n + 1) = n := by
    unfold prime
    rw [Nat.add_sub_cancel,Nat.nth_count hn]
  apply h.not_ge
  calc
    _ ≤ ∑ _x ∈ S, (2*M+1) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨_,px,modx,r1,r2⟩ := mem_filter.mp hx
      by_cases eq : Nat.gcd (2*x+1) (4^x-1) = 1
      · omega
      have py := detect px modx eq
      have rx := rank x px
      have le : x ≤ M := by
        apply cap
        refine ⟨Nat.count Nat.Prime x + 1,⟨r1,Nat.count Nat.Prime (2*x+1)+1,r2,?_⟩,rx⟩
        rw [rx,rank _ py]
      exact (Nat.le_of_dvd (by omega : 0 < 2*x+1) (Nat.gcd_dvd_left _ _)).trans (by omega)
    _ = (2*M+1)*S.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq (card_range N))

end
end OMA.R_oeis_a261361_R1_H1_R1
