import OMAStatements.S_oeis_a214415
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a214415_R1
open Finset OMA.S_oeis_a214415
open scoped Classical
noncomputable section

private theorem disjoint_bits (n a b : ℕ) (sum : a+b+1 = 2^n) :
    a &&& b = 0 := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero] at sum
    have : a = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [pow_succ] at sum
    have dh : (a &&& b) / 2 = 0 := by
      rw [Nat.and_div_two]
      exact ih _ _ (by omega)
    have nh : (a &&& b) % 2 ≠ 1 := by
      rw [Ne,Nat.and_mod_two_eq_one]
      omega
    omega

private theorem symmetric_bits {n p q : ℕ} (odd : p%2 = 1) (sum : p+q = 2*2^n) :
    p &&& q = 1 := by
  have lo : (p &&& q) % 2 = 1 := Nat.and_mod_two_eq_one.mpr ⟨odd,by omega⟩
  have hi : (p &&& q) / 2 = 0 := by
    rw [Nat.and_div_two]
    exact disjoint_bits n _ _ (by omega)
  omega

def H1 : Prop := ∀ L : ℕ, ∃ N : ℕ, L < N ∧ Nat.log 2 N <
  40 * ((Ioc L N).filter fun n =>
    ∃ d : ℕ, 0 < d ∧ 20*d ≤ n ∧ d < 2^n ∧ (2^n-d)%2 = 1 ∧
    (2^n-d).Prime ∧ (2^n+d).Prime).card

def H2 : Prop := ∃ L : ℕ, ∀ N : ℕ, L < N →
  40 * ((range (N+1)).filter fun n =>
    ∃ d : ℕ, 0 < d ∧ 20*d ≤ n ∧ d < 2^n ∧ (2^n-d)%2 = 1 ∧
    (2^n-d).Prime ∧ (2^n+d).Prime ∧ ∃ r : ℕ, r.Prime ∧ 2^n-d < r ∧ r < 2^n+d).card ≤ Nat.log 2 N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214415.main := by
  intro pairs triples
  obtain ⟨L,triples⟩ := triples
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨N,hN,big⟩ := pairs (L+M)
  specialize triples N (by omega)
  obtain ⟨n,hn,miss⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt triples big))
  obtain ⟨it,d,hd,w,e,odd,hp,hq⟩ := mem_filter.mp hn
  obtain ⟨l,u⟩ := mem_Ioc.mp it
  have no (r : ℕ) (pr : r.Prime) (a : 2^n-d < r) (b : r < 2^n+d) : False := by
    exact miss (mem_filter.mpr ⟨mem_range.mpr (by omega),d,hd,w,e,odd,hp,hq,r,pr,a,b⟩)
  refine ⟨n,⟨2^n-d,2^n+d,hp,by omega,?_,hq,by omega,?_,symmetric_bits (n := n) odd (by omega)⟩,by omega⟩
  · intro r pr le
    exact le_of_not_gt fun lo => no r pr lo (by omega)
  · intro r pr le
    exact le_of_not_gt fun hi => no r pr (by omega) hi

end
end OMA.R_oeis_a214415_R1
