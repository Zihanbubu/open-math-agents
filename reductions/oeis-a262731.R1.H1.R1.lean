import OMAReductions.R_oeis_a262731_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a262731_R1_H1_R1
open Finset OMA.S_oeis_a262731
open scoped Classical
noncomputable section

/- Write P(j) for the zero-based j-th prime. To get p=2+pi(r²),
   seek a prime r in (sqrt(P(p-3)-1), sqrt(P(p-2)-1)].
   H1 counts available indices, H2 measures lattice coverage, and
   H3 is a one-sided prime sampling estimate on the union. -/
def H1 : Prop := ∀ B : ℕ, ∃ t > B, 8*t^6 ≤ (Nat.primeCounting (2*t^8)).primeCounting

def H2 : Prop :=
  let U := fun j => Nat.sqrt (Nat.nth Nat.Prime j - 1)
  ∃ M : ℕ, ∀ t ≥ M,
    let C := Nat.primeCounting (2*t^8)
    let A := (Ioc (t+2) C).filter Nat.Prime
    C.primeCounting ≤ 4*t^4*(∑ p ∈ A, (U (p-2) - U (p-3))) + 2*t^6

def H3 : Prop :=
  let U := fun j => Nat.sqrt (Nat.nth Nat.Prime j - 1)
  ∃ M : ℕ, ∀ t ≥ M,
    let A := (Ioc (t+2) (Nat.primeCounting (2*t^8))).filter Nat.Prime
    (∑ p ∈ A, (U (p-2) - U (p-3))) ≤
      t*(∑ p ∈ A, ((U (p-2)).primeCounting - (U (p-3)).primeCounting)) + t^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262731_R1.H1 := by
  rintro h1 ⟨M,hm⟩ ⟨N,hn⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,ht,h⟩ := h1 (B+M+N)
  let C := Nat.primeCounting (2*t^8)
  let A := (Ioc (t+2) C).filter Nat.Prime
  let U := fun j => Nat.sqrt (Nat.nth Nat.Prime j - 1)
  let L := ∑ p ∈ A, (U (p-2) - U (p-3))
  let F (p : ℕ) := (U (p-2)).primeCounting - (U (p-3)).primeCounting
  have hL : 8*t^6 ≤ 4*t^4*L + 2*t^6 := h.trans (hm t (by omega))
  have hF : L ≤ t*(∑ p ∈ A, F p) + t^2 := hn t (by omega)
  have hw : ∃ p ∈ A, (U (p-3)).primeCounting < (U (p-2)).primeCounting := by
    by_contra! hn'
    have he : (∑ p ∈ A, F p) = 0 := sum_eq_zero fun p hp => Nat.sub_eq_zero_of_le (hn' p hp)
    rw [he,mul_zero,zero_add] at hF
    have ht' : 0 < t := by omega
    nlinarith [Nat.mul_le_mul_left (4*t^4) hF,show 0<t^6 by positivity]
  obtain ⟨p,hp,hlt⟩ := hw
  obtain ⟨hp',pp⟩ := mem_filter.mp hp
  have low := (mem_Ioc.mp hp').1
  let r := Nat.nth Nat.Prime (U (p-3)).primeCounting
  have hr : U (p-3) + 1 ≤ r := Nat.le_nth_count Nat.infinite_setOfPred_prime _
  have hr' : r < U (p-2)+1 := Nat.nth_lt_of_lt_count hlt
  have a : Nat.nth Nat.Prime (p-3)-1 < r^2 := by rw [pow_two]; exact Nat.sqrt_lt.mp (by omega : U (p-3) < r)
  have b : r^2 ≤ Nat.nth Nat.Prime (p-2)-1 := by rw [pow_two]; exact Nat.le_sqrt.mp (by omega : r ≤ U (p-2))
  have lo : p-3 < Nat.primeCounting (r^2) := by
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr
    change Nat.nth Nat.Prime (p-3) < r^2+1
    omega
  have hi : Nat.primeCounting (r^2) ≤ p-2 := by
    apply Nat.le_nth_of_count_le
    have hz := Nat.add_two_le_nth_prime (p-2)
    omega
  refine ⟨p,⟨pp,2,r,Nat.prime_two,Nat.prime_nth_prime _,?_⟩,by omega⟩
  rw [show Nat.primeCounting (2^2)=2 by decide]
  omega

end
end OMA.R_oeis_a262731_R1_H1_R1

