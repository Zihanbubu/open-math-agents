import OMAStatements.S_oeis_a182332
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a182332_R1
open Finset OMA.S_oeis_a182332
open scoped Classical
noncomputable section

open ArithmeticFunction

private def f (k : ℕ) := k^3 + k - 1
private def weight (N : ℕ) : ℤ := 200 * ((Nat.log 2 N : ℤ) + 1)

private theorem signPrime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp,pow_one]

private theorem pair {k n : ℕ} (hn : 2 ≤ n) (up : n < (k+1)^3)
    (rough : k < n.minFac) (bad : ¬n.Prime) : (n / n.minFac).Prime := by
  let a := n.minFac
  let b := n / a
  have eq : a*b = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have big : 2 ≤ b := by
    by_contra! h
    rcases (show ∀ x : ℕ, x < 2 → x = 0 ∨ x = 1 by omega) b h with h0|h1
    · rw [h0,mul_zero] at eq
      omega
    · rw [h1,mul_one] at eq
      exact bad ((Nat.prime_def_minFac).mpr ⟨hn,eq⟩)
  change b.Prime
  rw [Nat.prime_def_lt']
  refine ⟨big,?_⟩
  rintro x hx xb ⟨y,e⟩
  have hy : 2 ≤ y := by
    by_contra! h
    rcases show y = 0 ∨ y = 1 by omega with h0|h1
    · rw [h0,mul_zero] at e
      omega
    · rw [h1,mul_one] at e
      omega
  have prod : n = a*(x*y) := by rw [← e,eq]
  have xd : x ∣ n := ⟨a*y,by rw [prod]; ring⟩
  have yd : y ∣ n := ⟨a*x,by rw [prod]; ring⟩
  have xx : k+1 ≤ x := le_trans rough (Nat.minFac_le_of_dvd hx xd)
  have yy : k+1 ≤ y := le_trans rough (Nat.minFac_le_of_dvd hy yd)
  have bound := Nat.mul_le_mul (show k+1 ≤ a from rough) (Nat.mul_le_mul xx yy)
  rw [← prod] at bound
  exact (not_le.mpr up) (by simpa [pow_succ,mul_assoc] using bound)

private theorem parity {k : ℕ} (hk : 2 ≤ k) (bad : ¬(f k).Prime) :
    (if k < (f k).minFac then (1:ℤ) else 0) =
    liouville (f k) + (if k < (f k).minFac then 0 else liouville (f k / (f k).minFac)) := by
  have hn : 2 ≤ f k := by unfold f; have := Nat.pow_le_pow_left hk 3; omega
  have up : f k < (k+1)^3 := by unfold f; exact lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith)
  have e := liouville_apply_mul (f k).minFac (f k / (f k).minFac)
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd _),signPrime (Nat.minFac_prime (by omega))] at e
  split_ifs with h
  · rw [e,signPrime (pair hn up h bad)]
    norm_num
  · rw [e]
    ring

-- The first hypothesis ignores parity. The next two concern
-- unrestricted values and quotients of values with small factors.
def H1 : Prop := ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
  2 * (N:ℤ) < weight N * ∑ k ∈ Ioc N (2*N), (if k < (f k).minFac then (1:ℤ) else 0)

def H2 : Prop := ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
  weight N * ∑ k ∈ Ioc N (2*N), liouville (f k) ≤ (N:ℤ)

def H3 : Prop := ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
  weight N * ∑ k ∈ Ioc N (2*N),
    (if k < (f k).minFac then 0 else liouville (f k / (f k).minFac)) ≤ (N:ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a182332.main := by
  rintro ⟨A,sift⟩ ⟨B,full⟩ quot
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨N,lo,r⟩ := quot (M+A+B+1)
  have p := sift N (by omega)
  have q := full N (by omega)
  by_contra! none
  have e : ∀ k ∈ Ioc N (2*N), ¬ (f k).Prime := by
    intro k hk prime
    have h := (mem_Ioc.mp hk).1
    have m := none (f k) (show f k ∈ S from ⟨prime,k,by omega,rfl⟩)
    unfold f at m
    have := Nat.pow_le_pow_left (show 2 ≤ k by omega) 3
    omega
  have s := sum_congr (s₁ := Ioc N (2*N)) rfl
    (fun k hk => parity (show 2 ≤ k by have := (mem_Ioc.mp hk).1; omega) (e k hk))
  rw [s,sum_add_distrib,mul_add] at p
  omega

end
end OMA.R_oeis_a182332_R1
