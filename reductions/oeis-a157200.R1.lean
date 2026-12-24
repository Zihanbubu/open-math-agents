import OMAStatements.S_oeis_a157200
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a157200_R1
open Finset OMA.S_oeis_a157200
open scoped Classical
noncomputable section

def H1 : Prop := ∀ K : ℕ, ∃ k > K, ∃ p e : ℕ,
  p.Prime ∧ 0 < e ∧ k*(2*k)^k = p^e+1

def H2 : Prop := ∃ K : ℕ, ∀ k > K, ∀ e : ℕ, 3 ≤ e → e < k → Odd e →
  ∀ t : ℕ, t^e < k*(2*k)^k → k*(2*k)^k < (t+1)^e → ¬ 2^k ∣ t+1

theorem oddQuotient (p : ℕ) (hp : Odd p) (m : ℕ) :
    ∃ t : ℕ, p^(2*m+1)+1 = (p+1)*(2*t+1) := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨a,rfl⟩ := hp
    refine ⟨(2*a+1)^2*t+(2*a+1)*a,?_⟩
    rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add]
    linarith only [congrArg (fun x : ℕ => x*(2*a+1)^2) ht]

theorem scale {k : ℕ} (hk : 6 ≤ k) : 4*k+1 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

theorem restrictPower {k p e : ℕ} (hk : 6 ≤ k) (hp : p.Prime) (he : 0 < e)
    (eq : k*(2*k)^k = p^e+1) : Odd e ∧ 2^k ∣ p+1 ∧ e < k := by
  have dvd : 2^k ∣ p^e+1 := by
    rw [← eq,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have four : 4 ∣ p^e+1 :=
    (show 2^2 ∣ 2^k from pow_dvd_pow 2 (by omega)).trans dvd
  have oddp : Odd p := by
    rcases hp.eq_two_or_odd with h|h
    · have even : 2 ∣ p^e := by rw [h]; exact dvd_pow_self 2 (by omega : e ≠ 0)
      omega
    · exact Nat.odd_iff.mpr h
  have odde : Odd e := by
    rcases Nat.even_or_odd e with ⟨m,r⟩|h
    · rw [r,pow_add,← pow_two] at four
      have t : ((p^m)^2+1)%4=0 := Nat.dvd_iff_mod_eq_zero.mp four
      rw [Nat.add_mod,Nat.pow_mod] at t
      have := Nat.mod_lt (p^m) (by decide : 0 < 4)
      interval_cases (p^m)%4 <;> norm_num at t
    · exact h
  have d : 2^k ∣ p+1 := by
    obtain ⟨m,r⟩ := odde
    obtain ⟨t,ht⟩ := oddQuotient p oddp m
    rw [r,ht] at dvd
    have co : Nat.Coprime 2 (2*t+1) := Nat.coprime_two_left.mpr ⟨t,rfl⟩
    exact (co.pow_left k).dvd_of_dvd_mul_right dvd
  refine ⟨odde,d,?_⟩
  have g := Nat.le_of_dvd (show 0 < p+1 by omega) d
  have big : 4*k ≤ p := by have := scale hk; omega
  by_contra! bad
  have h := (Nat.pow_le_pow_left big k).trans (Nat.pow_le_pow_right hp.pos bad)
  rw [show 4*k=2*(2*k) by ring,mul_pow] at h
  have l := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n:=k)) (show 0 < (2*k)^k by positivity)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157200.main := by
  rintro many ⟨K,bad⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,p,e,hp,he,eq⟩ := many (K+N+6)
  obtain ⟨odd,d,small⟩ := restrictPower (by omega : 6 ≤ k) hp he eq
  have one : e = 1 := by
    by_contra h
    have ge : 3 ≤ e := by obtain ⟨m,hm⟩ := odd; omega
    have u : p^e+1 < (p+1)^e := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ e)
      rw [pow_add,pow_add,pow_one,pow_one]
      have l := Nat.pow_le_pow_left (Nat.le_succ p) a
      have g := Nat.pow_le_pow_right (show 0 < p by exact hp.pos) (by omega : 1 ≤ a)
      rw [pow_one] at g
      nlinarith [hp.two_le]
    exact bad k (by omega) e ge small odd p (by omega) (by omega) d
  rw [one,pow_one] at eq
  have s := scale (by omega : 6 ≤ k)
  have g := Nat.le_of_dvd (show 0 < p+1 by omega) d
  exact ⟨p,⟨hp,k,by omega,by omega⟩,by omega⟩

end
end OMA.R_oeis_a157200_R1
