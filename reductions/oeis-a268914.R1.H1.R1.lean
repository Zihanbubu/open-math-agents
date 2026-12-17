import OMAReductions.R_oeis_a268914_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a268914_R1_H1_R1
open Finset OMA.S_oeis_a268914
open scoped Classical
noncomputable section

open ArithmeticFunction

private lemma sign (n : ℕ) (r : n%6=5) (h : n^2 < n.minFac^5) :
    moebius n = if n.Prime then -1 else 1 := by
  split
  · exact moebius_apply_prime (by assumption)
  rename_i np
  let a := n.minFac
  have ap : a.Prime := Nat.minFac_prime (by omega)
  have hr : n < a^3 := by
    by_contra! bad
    have h₁ : a^5 ≤ a^(3*2) := Nat.pow_le_pow_right ap.pos (by decide)
    rw [pow_mul] at h₁
    exact h.not_ge (h₁.trans (Nat.pow_le_pow_left bad 2))
  obtain ⟨b,hb⟩ : ∃ b, n = a*b := Nat.minFac_dvd n
  have bb : 2 ≤ b := by
    by_contra! hh
    interval_cases b
    · simp at hb;omega
    · rw [mul_one] at hb
      apply np
      rw [hb];exact ap
  have bp : b.Prime := by
    by_contra no
    have db : b ∣ n := ⟨a,hb.trans (mul_comm _ _)⟩
    have lb : a ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega)).two_le ((Nat.minFac_dvd b).trans db)
    have sq := (Nat.pow_le_pow_left lb 2).trans (Nat.minFac_sq_le_self (by omega) no)
    apply hr.not_ge
    calc
      a^3 = a * a^2 := by ring
      _ ≤ a*b := Nat.mul_le_mul_left _ sq
      _ = n := hb.symm
  have ne : a ≠ b := by
    intro he
    have mm : n%3=2 := by omega
    rw [hb,←he,Nat.mul_mod] at mm
    have : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    rcases this with w|w|w <;> norm_num [w] at mm
  rw [hb,isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes ap bp).mpr ne),
    moebius_apply_prime ap,moebius_apply_prime bp]
  norm_num

/-- Simultaneous roughness at exponent 2/5 in arbitrarily late windows. -/
def H1 : Prop :=
  let rough := fun n : ℕ => n^2 < n.minFac^5
  let S := fun t : ℕ => (Ioc t (2*t)).filter fun n =>
    n%6=5 ∧ rough n ∧ rough (n+6) ∧ rough (n+12)
  ∀ B : ℕ, ∃ t > B, (S t).Nonempty

/-- An aggregate parity bias, vacuous on empty windows. -/
def H2 : Prop :=
  let rough := fun n : ℕ => n^2 < n.minFac^5
  let S := fun t : ℕ => (Ioc t (2*t)).filter fun n =>
    n%6=5 ∧ rough n ∧ rough (n+6) ∧ rough (n+12)
  ∃ B : ℕ, ∀ t > B,
    10 * (∑ n ∈ S t, (moebius n + moebius (n+6) + moebius (n+12))) ≤
      -11 * ((S t).card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a268914_R1.H1 := by
  rintro h ⟨T,hb⟩
  let rough := fun n : ℕ => n^2 < n.minFac^5
  let S := fun t : ℕ => (Ioc t (2*t)).filter fun n =>
    n%6=5 ∧ rough n ∧ rough (n+6) ∧ rough (n+12)
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,ht,hs⟩ := h (B+T)
  have hu := hb t (by omega)
  change 10 * (∑ n ∈ S t, (moebius n + moebius (n+6) + moebius (n+12))) ≤
    -11 * ((S t).card : ℤ) at hu
  by_contra no
  have low : (∑ _n ∈ S t, (-1:ℤ)) ≤
      ∑ n ∈ S t, (moebius n + moebius (n+6) + moebius (n+12)) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hi,hr,h₀,h₁,h₂⟩ := mem_filter.mp hn
    have lt := (mem_Ioc.mp hi).1
    have nt : ¬ (n.Prime ∧ (n+6).Prime ∧ (n+12).Prime) := by
      rintro ⟨p,q,u⟩
      exact no ⟨n+6,⟨q,by simpa using p,u⟩,by omega⟩
    rw [sign _ hr h₀, sign (n+6) (by omega) h₁, sign (n+12) (by omega) h₂]
    split_ifs <;> norm_num <;> tauto
  rw [sum_const,nsmul_eq_mul] at low
  have hpos : 0 < (S t).card := card_pos.mpr hs
  omega

end
end OMA.R_oeis_a268914_R1_H1_R1

