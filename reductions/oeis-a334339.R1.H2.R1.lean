import OMAReductions.R_oeis_a334339_R1
import Mathlib

/-! Two primes suffice conditionally for the cube multiplier in
@gblacher2's tail. The first absorbs the square of the desired
divisor sum and leaves a single prime parameter. The second absorbs
the square of that parameter. No hypothesis mentions the divisor sum.
The linear pair has no fixed prime obstruction (use input 1 modulo 2,
and avoid at most two classes at odd primes). The cubic has constant
term -1 and no rational root for prime p. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a334339_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

open ArithmeticFunction

private theorem at_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp

/-- One simultaneous prime value of the linear pair X and 8t²X−1,
past a threshold depending only on the coefficient. -/
def H1 : Prop := ∀ t : ℕ, 0 < t →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 8*t^2 < p ∧ q+1 = 8*t^2*p

/-- One prime value of p²X³−1 for each odd prime parameter. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p →
  ∃ v r : ℕ, 0 < v ∧ r.Prime ∧ r+1 = p^2*v^3

theorem main : H1 → H2 → OMA.R_oeis_a334339_R1.H2 := by
  intro lin cub n _ hn
  let t := sigma 1 n
  have low : n ≤ t := by
    unfold t
    rw [sigma_one_apply]
    exact single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors_self n hn.ne')
  have ht : 0 < t := hn.trans_le low
  obtain ⟨p,q,hp,hq,large,e⟩ := lin t ht
  have tt : t ≤ t^2 := by nlinarith
  obtain ⟨v,r,hv,hr,d⟩ := cub p hp (by omega)
  have nq : n < q := by
    have h := Nat.mul_le_mul_right p (show 2 ≤ 8*t^2 by omega)
    omega
  have qr : q < r := by
    have h := Nat.mul_lt_mul_of_pos_right large hp.pos
    have k := Nat.mul_le_mul_left (p^2) (Nat.one_le_pow 3 v hv)
    rw [mul_one] at k
    rw [← sq] at h
    omega
  have a := Nat.coprime_of_lt_prime hn.ne' nq hq
  have b := Nat.coprime_of_lt_prime hn.ne' (nq.trans qr) hr
  have c := Nat.coprime_of_lt_prime hq.ne_zero qr hr
  refine ⟨q*r,Nat.mul_pos hq.pos hr.pos,2*t*p*v,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (a.mul_left b),
    isMultiplicative_sigma.map_mul_of_coprime c.symm, at_prime hq, at_prime hr,e,d]
  change 8*t^2*p * (p^2*v^3) * t = _
  ring

end
end OMA.R_oeis_a334339_R1_H2_R1

