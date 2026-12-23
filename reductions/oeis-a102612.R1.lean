import OMAStatements.S_oeis_a102612
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a102612_R1
open Finset OMA.S_oeis_a102612
open scoped Classical
noncomputable section

-- A uniform lower bound well inside the classical short-interval range.
def H1 : Prop := ∃ H : ℕ, ∀ x h : ℕ, H ≤ h → h ≤ x → x^2 ≤ h^3 →
  h^3 < ((Ioo x (x+h)).filter Nat.Prime).card ^ 4

-- For each fixed a, this test involves only a finite table.
def H2 : Prop := ∀ A : ℕ, ∃ a > A, ∃ c : ℕ, 0 < c ∧ c ≤ a^3 ∧
  ∃! n : ℕ, 0 < n ∧ n ≤ a^4 ∧ intervalPrimeCount a n = c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102612.main := by
  rintro ⟨H,lower⟩ tables
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨a,ha,c,hc,cap,⟨n,⟨hn,_,eq⟩,unique⟩⟩ := tables (N+H+1)
  refine ⟨a,⟨by omega,c,hc,n,⟨hn,eq⟩,?_⟩,by omega⟩
  rintro m ⟨hm,hval⟩
  apply unique
  refine ⟨hm,?_,hval⟩
  by_contra! far
  have aa : a^2 ≤ m := (Nat.pow_le_pow_right (by omega : 0 < a)
    (by decide : 2 ≤ 4)).trans far.le
  have ha' : a ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans aa
  have size : (a*m)^2 ≤ m^3 := by
    rw [mul_pow,show m^3=m*m^2 by ring]
    exact Nat.mul_le_mul_right _ aa
  have big := lower (a*m) m (by omega) (Nat.le_mul_of_pos_left _ (by omega)) size
  have shape : a*m+m=(a+1)*m := by ring
  rw [shape] at big
  change m^3 < (intervalPrimeCount a m)^4 at big
  rw [hval] at big
  have bound : c^4 ≤ m^3 := calc
    c^4 ≤ (a^3)^4 := Nat.pow_le_pow_left cap _
    _ = (a^4)^3 := by ring
    _ ≤ m^3 := Nat.pow_le_pow_left far.le _
  exact big.not_ge bound

end
end OMA.R_oeis_a102612_R1
