import OMAReductions.R_oeis_a210465_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a210465_R1_H2_R1
open Finset OMA.S_oeis_a210465
open scoped Classical
noncomputable section

private theorem adjacent {p : ℕ} (hp : good p) (h4 : (p+4).Prime)
    (h6 : (p+6).Prime) : nextGood p = p+6 ∧ nextPrime p = p+4 := by
  have lo := hp.1.two_le
  have md := hp.2
  have pp := hp.1.eq_two_or_odd
  have oddp : p%2 = 1 := by omega
  constructor
  · have m : p+6 ∈ {q | p < q ∧ good q} :=
      ⟨by omega,h6,by omega⟩
    apply le_antisymm (Nat.sInf_le m)
    have z := Nat.sInf_mem (Set.nonempty_of_mem m)
    change p < nextGood p ∧ good (nextGood p) at z
    have md' := z.2.2
    have oddq := z.2.1.eq_two_or_odd
    change p+6 ≤ nextGood p
    omega
  · have m : p+4 ∈ {q | p < q ∧ Nat.Prime q} := ⟨by omega,h4⟩
    apply le_antisymm (Nat.sInf_le m)
    have z := Nat.sInf_mem (Set.nonempty_of_mem m)
    change p < nextPrime p ∧ Nat.Prime (nextPrime p) at z
    have oddq := z.2.eq_two_or_odd
    have nd : ¬ 3 ∣ nextPrime p := fun h =>
      (by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) z.2).mp h; omega)
    change p+4 ≤ nextPrime p
    omega

/-- A three-prime pattern and a single scaled interval. There is
no condition on earlier intervals or on the least such p. -/
def H1 : Prop := {n : ℕ | 2 ≤ n ∧ ∃ p : ℕ, good p ∧ (p+4).Prime ∧
    (p+6).Prime ∧ (p:ℝ) ≤ Real.exp (Real.sqrt (3*n)) ∧
    ((Ioo (p*n) ((p+6)*n)).filter good).card = 1}.Infinite

/-- Finitely many scales with an ordered collision in the same
window, the upper singleton having a prime at offset four. -/
def H2 : Prop := {n : ℕ | 2 ≤ n ∧ ∃ p q : ℕ, good q ∧ q < p ∧ good p ∧
    (p+4).Prime ∧ (p:ℝ) ≤ Real.exp (Real.sqrt (3*n)) ∧
    ((Ioo (q*n) (nextGood q*n)).filter good).card = 1 ∧
    ((Ioo (p*n) (nextGood p*n)).filter good).card = 1}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a210465_R1.H2 := by
  intro hits rare
  unfold H1 at hits
  unfold H2 at rare
  apply (hits.diff rare).mono
  rintro n ⟨⟨hn,p,hp,h4,h6,window,count⟩,sep⟩
  obtain ⟨succ,gap⟩ := adjacent hp h4 h6
  rw [← succ] at count
  have m : p ∈ {q : ℕ | good q ∧
      ((Ioo (q*n) (nextGood q*n)).filter good).card = 1} := ⟨hp,count⟩
  have le : a n ≤ p := Nat.sInf_le m
  have z := Nat.sInf_mem (Set.nonempty_of_mem m)
  have eq : a n = p := le.antisymm (le_of_not_gt fun lt =>
    sep ⟨hn,p,a n,z.1,lt,hp,h4,window,z.2,count⟩)
  refine ⟨hn,?_⟩
  rw [eq,gap]

end
end OMA.R_oeis_a210465_R1_H2_R1
