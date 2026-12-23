import OMAStatements.S_oeis_a088502
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a088502_R1
open Finset OMA.S_oeis_a088502
open scoped Classical
noncomputable section

private theorem parity {m T : ℕ} (hm : 1 < m) (ht : m < T^3)
    (rough : ∀ p : ℕ, p.Prime → p ∣ m → T < p) (np : ¬m.Prime) :
    (-1:ℤ)^m.primeFactorsList.length = 1 := by
  obtain ⟨q,eq⟩ := Nat.minFac_dvd m
  have pr := Nat.minFac_prime (by omega : m ≠ 1)
  have lt := rough _ pr (Nat.minFac_dvd m)
  have pq : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eq; omega
  have nq : q ≠ 1 := by
    intro h
    rw [h,mul_one] at eq
    exact np (eq.symm ▸ pr)
  have hq : q.Prime := by
    by_contra h
    have sub : q ∣ m := ⟨m.minFac,eq.trans (mul_comm _ _)⟩
    have b := rough _ (Nat.minFac_prime nq) ((Nat.minFac_dvd q).trans sub)
    have bound := (Nat.pow_le_pow_left b.le 2).trans (Nat.minFac_sq_le_self pq h)
    have := Nat.mul_le_mul lt.le bound
    rw [← eq,show T*T^2=T^3 by ring] at this
    omega
  have len := (Nat.perm_primeFactorsList_mul pr.ne_zero hq.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime pr,Nat.primeFactorsList_prime hq] at len
  conv_lhs => arg 2; rw [eq,len]
  norm_num

private theorem top {n k : ℕ} (lt : n < 2*(2^(3*k))) :
    n^2+n-1 < (2^(2*k+1))^3 := by
  rw [← pow_mul, show (2*k+1)*3=3*k*2+3 by omega, pow_add (2:ℕ) (3*k*2) 3, pow_mul (2:ℕ) (3*k) 2]
  have hb := Nat.pow_le_pow_left (show n+1 ≤ 2*2^(3*k) from lt) 2
  have he : n^2+n-1 ≤ n^2+n := Nat.sub_le _ _
  linarith only [hb,he,Nat.zero_le n,Nat.zero_le ((2^(3*k):ℕ)^2)]

private theorem recover (n : ℕ) (hn : 2 < n) (hp : (n^2+n-1).Prime) :
    2*n+1 ∈ a088502Set := by
  refine ⟨n^2+n-1,hp,?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem extract (W : Finset ℕ) (k X : ℕ) (cnt : X ≤ 4*k*W.card)
    (bias : 4*(k:ℤ) * (∑ n ∈ W, (-1:ℤ)^((n^2+n-1).primeFactorsList.length)) < (X:ℤ))
    (all : ∀ n ∈ W, (-1:ℤ)^((n^2+n-1).primeFactorsList.length) = 1) : False := by
  rw [sum_congr rfl all,sum_const,nsmul_eq_mul,mul_one] at bias
  exact bias.not_ge (by exact_mod_cast cnt)

def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let X := 2^(3*k)
  let W := (Ico X (2*X)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n^2+n-1 → 2^(2*k+1) < p
  X ≤ 4*k*W.card

def H2 : Prop := ∀ K : ℕ, ∃ k > K,
  let X := 2^(3*k)
  let W := (Ico X (2*X)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n^2+n-1 → 2^(2*k+1) < p
  4*(k:ℤ) * (∑ n ∈ W, (-1:ℤ)^((n^2+n-1).primeFactorsList.length)) < (X:ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088502.main := by
  intro h₁ h₂
  obtain ⟨K,h⟩ := h₁
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,bias⟩ := h₂ (N+K+2)
  let X := 2^(3*k)
  let W := (Ico X (2*X)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n^2+n-1 → 2^(2*k+1) < p
  have cnt : X ≤ 4*k*W.card := h k (by omega)
  by_contra! none
  apply extract W k X cnt bias
  intro n hW
  obtain ⟨hi,hr⟩ := mem_filter.mp hW
  obtain ⟨lo,lt⟩ := mem_Ico.mp hi
  have g : 3*k < n := lt_of_lt_of_le Nat.lt_two_pow_self lo
  apply parity (by omega) (top (k:=k) lt) hr
  intro hp
  exact (show N < 2*n+1 by omega).not_ge (none _ (recover n (by omega) hp))

end
end OMA.R_oeis_a088502_R1
