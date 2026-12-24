import OMAStatements.S_oeis_a129962
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a129962_R1
open Finset OMA.S_oeis_a129962
open scoped Classical
noncomputable section





def H1 : Prop := ∀ k : ℕ, 0 < k → 2^(k/3+1) ≤ ((2^k+k)).minFac →
  ¬ ((2^k+k)).Prime → ((-1:ℤ)^((2^k+k)).primeFactorsList.length) = 1

def H2 : Prop := ∀ J : ℕ, ∃ j > J, j < (((Ico j (2^j)).filter fun k => 2^(k/3+1) ≤ ((2^k+k)).minFac)).card

def H3 : Prop := ∃ J : ℕ, ∀ j > J, 2 * (∑ k ∈ ((Ico j (2^j)).filter fun k => 2^(k/3+1) ≤ ((2^k+k)).minFac), ((-1:ℤ)^((2^k+k)).primeFactorsList.length)) ≤ (j : ℤ)

theorem parity : H1 := by
  intro k hk hm hn
  let a := (2^k+k)
  have ha : 1 < a := by unfold a; have := Nat.lt_two_pow_self (n:=k); omega
  have small : a < (2^(k/3+1))^3 := by
    rw [← pow_mul]
    have s := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ (k/3+1)*3 by omega)
    rw [pow_succ] at s
    unfold a
    have := Nat.lt_two_pow_self (n:=k)
    omega
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd a
  have qq : q ≠ 1 := by
    intro e
    have he : a = a.minFac := by simpa [e] using hq
    exact hn (show a.Prime from he.symm ▸ hp)
  have pr : q.Prime := by
    by_contra h
    have hpos : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hq; omega)
    have dvd : q ∣ a := ⟨a.minFac,by rw [mul_comm q]; exact hq⟩
    have low := hm.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime qq).two_le
      ((Nat.minFac_dvd q).trans dvd))
    have t := (Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self hpos h)
    exact small.not_ge (calc
      (2^(k/3+1))^3 = 2^(k/3+1) * (2^(k/3+1))^2 := by ring
      _ ≤ a.minFac*q := Nat.mul_le_mul hm t
      _ = a := hq.symm)
  change ((-1:ℤ)^a.primeFactorsList.length) = _
  rw [hq,(Nat.perm_primeFactorsList_mul hp.ne_zero pr.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime pr]
  norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a129962.main := by
  intro eq many bias
  obtain ⟨J,hJ⟩ := bias
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j,hj,sz⟩ := many (N+J)
  have lim := hJ j (by omega)
  by_contra! none
  have allOne : ∀ k ∈ ((Ico j (2^j)).filter fun k => 2^(k/3+1) ≤ ((2^k+k)).minFac), ((-1:ℤ)^((2^k+k)).primeFactorsList.length) = 1 := by
    intro k hk
    obtain ⟨h,r⟩ := mem_filter.mp hk
    have lo := (mem_Ico.mp h).1
    refine eq k (by omega) r ?_
    intro pp
    have bound := none ((2^k+k)) ⟨pp,k,rfl⟩
    have g : N < j := by omega
    exact (g.trans_le (lo.trans (Nat.le_add_left k (2^k)))).not_ge bound
  rw [sum_congr rfl allOne] at lim
  simp only [sum_const,nsmul_eq_mul,mul_one] at lim
  omega

end
end OMA.R_oeis_a129962_R1
