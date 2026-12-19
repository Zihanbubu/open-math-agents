import OMAReductions.R_oeis_a300896_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a300896_R1_H1_R1
open Finset OMA.S_oeis_a300896
open scoped Classical
noncomputable section

/- Neither remaining question has an additive test parameter. The second
   estimate allows a separate loss constant at each fixed bit depth. -/
def H1 : Prop := ∀ B : ℕ, ∃ n : ℕ, B ≤ ((range n).filter fun k => IsFibbinary (a (k+1) + a (k+2))).card

def H2 : Prop := ∀ r : ℕ, ∃ C : ℕ, ∀ n : ℕ,
  ((range n).filter fun k => 2^(r) ∣ (a (k+1) + a (k+2)) ∧ IsFibbinary (a (k+1) + a (k+2))).card ≤
    C * (1 + ((range n).filter fun k => 2^(r+1) ∣ (a (k+1) + a (k+2)) ∧ IsFibbinary (a (k+1) + a (k+2))).card)

lemma deep (ha : H1) (hb : H2) (r : ℕ) :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ ((range n).filter fun k => 2^(r) ∣ (a (k+1) + a (k+2)) ∧ IsFibbinary (a (k+1) + a (k+2))).card := by
  induction r with
  | zero => simpa [H1] using ha
  | succ r ih =>
    intro B
    obtain ⟨C,hC⟩ := hb r
    obtain ⟨n,hn⟩ := ih (C*(1+B)+1)
    refine ⟨n,?_⟩
    have h := hn.trans (hC n)
    by_contra! low
    exact (Nat.not_succ_le_self _) (h.trans (Nat.mul_le_mul_left C
      (Nat.add_le_add_left low.le 1)))

lemma splice (r x m : ℕ) (dv : 2^(r+1) ∣ x) (b : m < 2^r)
    (hx : IsFibbinary x) (hm : IsFibbinary m) : IsFibbinary (x+m) := by
  have low (i : ℕ) (hi : i ≤ r) : (x+m).testBit i = m.testBit i := by
    have eq : (x+m) % 2^(r+1) = m := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by rw [pow_succ]; omega)
    have h := congrArg (fun z : ℕ => z.testBit i) eq
    simpa [Nat.testBit_mod_two_pow, show i < r+1 by omega] using h
  have high (i : ℕ) (hi : r ≤ i) : (x+m).testBit i = x.testBit i := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj, add_comm r j, Nat.testBit_add, Nat.testBit_add]
    have de : 2^r ∣ x := dvd_trans (pow_dvd_pow _ (by omega : r ≤ r+1)) dv
    obtain ⟨t,rfl⟩ := de
    have p : 0 < (2:ℕ)^r := by positivity
    rw [add_comm, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt b, zero_add,
      Nat.mul_div_cancel_left _ p]
  unfold IsFibbinary at *
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  by_cases h : i < r
  · rw [low i (by omega), low (1+i) (by omega)]
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] using
      congrArg (fun z : ℕ => z.testBit i) hm
  · rw [high i (by omega), high (1+i) (by omega)]
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] using
      congrArg (fun z : ℕ => z.testBit i) hx

theorem main : H1 → H2 → OMA.R_oeis_a300896_R1.H1 := by
  intro ha hb m _ hm N
  obtain ⟨n,hn⟩ := deep ha hb (m+1) (N+1)
  by_contra! none
  have sub : ((range n).filter fun k => 2^(m+1) ∣ (a (k+1) + a (k+2)) ∧ IsFibbinary (a (k+1) + a (k+2))) ⊆ range N := by
    intro k hk
    obtain ⟨_,dv,hx⟩ := mem_filter.mp hk
    rw [mem_range]
    by_contra! late
    exact none k late (splice m _ m dv (Nat.lt_two_pow_self) hx hm)
  have count := card_le_card sub
  rw [card_range] at count
  omega

end
end OMA.R_oeis_a300896_R1_H1_R1
