import OMAStatements.S_oeis_a070991
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a070991_R1
open Finset OMA.S_oeis_a070991
open scoped Classical
noncomputable section

-- Global conditions on arbitrary starts, and a separate inequality
-- on powers. None of the hypotheses concerns near returns.
def H1 : Prop :=
  ∃ C : ℕ, ∀ x j : ℕ, collatz^[j] x ≤ (x+C)^3

def H2 : Prop :=
  ∀ K C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ t : ℕ, collatz^[t] n = 1 ∧ (t+C+2)^K < n

def H3 : Prop :=
  ∃ D : ℕ, ∀ o e : ℕ, 3^o < 2^e →
    2^e ≤ (o+e+2)^D * (2^e-3^o)

-- Bound the additive errors relative to the final scaled value.
lemma product (x m L : ℕ) (low : ∀ i ≤ m, L ≤ collatz^[i] x) :
    ∃ o e : ℕ, o+e = m ∧
      3^o*x ≤ 2^e*collatz^[m] x ∧
      L*(2^e*collatz^[m] x) ≤ L*(3^o*x) + m*(2^e*collatz^[m] x) := by
  induction m with
  | zero => exact ⟨0,0,by simp⟩
  | succ m ih =>
    obtain ⟨o,e,len,h,k⟩ := ih (fun i hi => low i (by omega))
    have top := low (m+1) le_rfl
    rw [Function.iterate_succ_apply'] at top ⊢
    let y := collatz^[m] x
    change L ≤ collatz y at top
    change 3^o*x ≤ 2^e*y at h
    change L*(2^e*y) ≤ L*(3^o*x)+m*(2^e*y) at k
    by_cases even : y%2 = 0
    · have eq : 2^(e+1)*collatz y = 2^e*y := by
        rw [pow_succ,mul_assoc,show 2 * collatz y = y by unfold collatz; split <;> omega]
      refine ⟨o,e+1,by omega,?_,?_⟩
      · exact h.trans_eq eq.symm
      · change L*(2^(e+1)*collatz y) ≤ L*(3^o*x)+(m+1)*(2^(e+1)*collatz y)
        rw [eq]
        exact k.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : m ≤ m+1)) _)
    · have eq : collatz y = 3*y+1 := if_neg even
      rw [eq] at top
      refine ⟨o+1,e,by omega,?_,?_⟩
      · change 3^(o+1)*x ≤ 2^e*collatz y
        rw [pow_succ,eq]
        linarith only [h,show 0 ≤ (2:ℕ)^e by positivity]
      · change L*(2^e*collatz y) ≤ L*(3^(o+1)*x)+(m+1)*(2^e*collatz y)
        rw [pow_succ,eq]
        have pos : 0 ≤ m*2^e := Nat.zero_le _
        linarith only [k,Nat.mul_le_mul_left (2^e) top,pos]

lemma lowPoint (D n m : ℕ) (hn : 1 < n) (hit : collatz^[m] n = n-1)
    (sep : ∀ o e : ℕ, 3^o < 2^e → 2^e ≤ (o+e+2)^D * (2^e-3^o)) :
    ∃ i ≤ m, collatz^[i] n ≤ (m+2)^(D+1) := by
  by_contra! far
  let L := (m+2)^(D+1)+1
  obtain ⟨o,e,len,a,b⟩ := product n m L far
  have add : collatz^[m] n + 1 = n := by omega
  have eq : 2^e*collatz^[m] n + 2^e = 2^e*n := by
    rw [← mul_add_one,add]
  have strict : 3^o < 2^e := by
    by_contra! bad
    have := Nat.mul_le_mul_right n bad
    have : 0 < (2:ℕ)^e := by positivity
    omega
  have bound : L*(2^e-3^o) ≤ 2^e*(m+1) := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < n)
    rw [Nat.mul_sub_left_distrib]
    have hL := far 0 (Nat.zero_le m)
    have ll : L ≤ n := hL
    have diff : L*2^e - L*3^o + L*3^o = L*2^e :=
      Nat.sub_add_cancel (Nat.mul_le_mul_left L strict.le)
    linarith only [b,congrArg (fun t => L*t) eq,congrArg (fun t => m*t) eq,
      congrArg (fun t => t*n) diff,Nat.mul_le_mul_right (2^e) ll,show 0 ≤ m*2^e by omega]
  have sp := sep o e strict
  rw [len] at sp
  have t := bound.trans (Nat.mul_le_mul_right (m+1) sp)
  rw [mul_right_comm _ (2^e-3^o) (m+1)] at t
  have f := le_of_mul_le_mul_right t (Nat.sub_pos_of_lt strict)
  unfold L at f
  rw [pow_succ] at f
  exact (Nat.not_succ_le_self _) (f.trans (Nat.mul_le_mul_left _ (by omega : m+1 ≤ m+2)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a070991.main := by
  rintro ⟨C,cap⟩ stop ⟨D,sep⟩
  obtain ⟨N,hN⟩ := stop ((D+2)*3) C
  apply (Set.finite_Iic (N+1)).subset
  rintro n ⟨_,m,hit⟩
  change n ≤ N+1
  by_contra! large
  obtain ⟨t,ht,short⟩ := hN n (by omega)
  have low : ∃ i ≤ m, collatz^[i] n ≤ (t+2)^(D+1) := by
    rcases le_total t m with le|le
    · exact ⟨t,le,ht.le.trans (one_le_pow₀ (by omega))⟩
    obtain ⟨i,hi,b⟩ := lowPoint D n m (by omega) hit sep
    exact ⟨i,hi,b.trans (Nat.pow_le_pow_left (by omega) _)⟩
  obtain ⟨i,hi,b⟩ := low
  have rebound := cap (collatz^[i] n) (m-i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, hit] at rebound
  let z := t+C+2
  have p : 1 ≤ z^(D+1) := one_le_pow₀ (by unfold z; omega)
  have small := b.trans (Nat.pow_le_pow_left (show t+2 ≤ z by unfold z; omega) _)
  rw [pow_mul] at short
  change (z^(D+2))^3 < n at short
  have sharper : collatz^[i] n + C + 1 ≤ z^(D+2) := by
    rw [pow_succ]
    have hz : C+2 ≤ z := by unfold z; omega
    nlinarith
  have strong : (collatz^[i] n + C)^3 < (z^(D+2))^3 :=
    Nat.pow_lt_pow_left sharper (by decide)
  omega

end
end OMA.R_oeis_a070991_R1
