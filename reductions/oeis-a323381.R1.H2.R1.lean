import OMAReductions.R_oeis_a323381_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a323381_R1_H2_R1
open Finset OMA.S_oeis_a323381
open scoped Classical
noncomputable section

/-- A shifted sieve problem. The square part is unrestricted. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → Odd n →
  ∃ y s m : ℕ, 0 < m ∧ n = 2*y^2 + s^2*m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → ∃ r : ℤ, (p:ℤ) ∣ r^2+r+5

/-- Prime representation for the norm form of discriminant -19. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (∃ r : ℤ, (p:ℤ) ∣ r^2+r+5) →
  ∃ a b : ℤ, a^2+a*b+5*b^2 = p

theorem main : H1 → H2 → OMA.R_oeis_a323381_R1.H2 := by
  intro sieve localRep n hn no
  obtain ⟨y,s,m,hm,he,roots⟩ := sieve n hn no
  have comp (v : ℕ) (hv : 0 < v) (hd : v ∣ m) :
      ∃ a b : ℤ, a^2+a*b+5*b^2 = v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases h : v = 1
      · exact ⟨1,0,by simp [h]⟩
      let p := v.minFac
      have hp : p.Prime := Nat.minFac_prime h
      have dp : p ∣ v := Nat.minFac_dvd v
      obtain ⟨a,b,hab⟩ := localRep p hp (roots p hp (dp.trans hd))
      obtain ⟨w,hw⟩ := dp
      have wp : 0 < w := by
        by_contra! z
        have : w=0 := by omega
        simp [this] at hw
        omega
      have lt : w < v := by
        calc
          w = 1*w := by ring
          _ < p*w := Nat.mul_lt_mul_of_pos_right hp.one_lt wp
          _ = v := hw.symm
      obtain ⟨c,d,hcd⟩ := ih w lt wp (dvd_trans (show w ∣ v from ⟨p,hw.trans (mul_comm _ _)⟩) hd)
      refine ⟨a*c-5*b*d,a*d+b*c+b*d,?_⟩
      rw [hw,Nat.cast_mul,← hab,← hcd]
      ring
  obtain ⟨a,b,h⟩ := comp m hm (dvd_refl _)
  refine ⟨s*a,y,s*b,?_⟩
  unfold Q
  rw [he]
  push_cast
  rw [← h]
  ring

end
end OMA.R_oeis_a323381_R1_H2_R1

