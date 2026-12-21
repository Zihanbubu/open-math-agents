import OMAReductions.R_oeis_a248516_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a248516_R1_H1_R1
open Finset OMA.S_oeis_a248516
open scoped Classical
noncomputable section

-- Combine the Cassini identity with a discriminant -4 instance
-- of the Bunyakovsky conjecture. No prime-value assertion is assumed
-- in the Fibonacci input.

/-- Cassini at even subscripts. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k →
    Nat.fib (2*k+1) * Nat.fib (2*k-1) = Nat.fib (2*k)^2 + 1

/-- Prime values of positive quadratics of discriminant -4 with
no fixed prime divisor, at arbitrarily large arguments. -/
def H2 : Prop :=
  ∀ F u v : ℕ, 0 < F → F*v = u^2 + 1 →
    (∀ r : ℕ, r.Prime → ∃ t : ℕ, ¬ r ∣ F*t^2 + 2*u*t + v) →
    ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧ (F*t^2 + 2*u*t + v).Prime

lemma primitive (k : ℕ) (hk : 0 < k) :
    (Nat.fib (2*k+1)).Coprime (Nat.fib (2*k-1)) := by
  let d := Nat.gcd (2*k+1) (2*k-1)
  have a : d ∣ 2*k+1 := Nat.gcd_dvd_left _ _
  have b : d ∣ 2*k-1 := Nat.gcd_dvd_right _ _
  have c : d ∣ 2 := by
    have h := Nat.dvd_sub a b
    rwa [show 2*k+1-(2*k-1) = 2 by omega] at h
  have hd : d = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp c with e | e
    · exact e
    · rw [e] at a; omega
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.fib_gcd, show Nat.gcd (2*k+1) (2*k-1) = 1 from hd]
  rfl

lemma no_fixed {F v : ℕ} (hc : F.Coprime v) (u r : ℕ) (hr : r.Prime) :
    ∃ t : ℕ, ¬ r ∣ F*t^2 + 2*u*t + v := by
  by_contra! h
  have hv : r ∣ v := by simpa using h 0
  have ha : r ∣ F + 2*u := by
    have hx : r ∣ F + 2*u + v := by simpa using h 1
    exact (Nat.dvd_add_iff_left hv).mpr hx
  have hb : r ∣ 2*F := by
    have hx : r ∣ 2*F + (2*(F + 2*u) + v) := by
      rw [show 2*F + (2*(F + 2*u) + v) = F*2^2 + 2*u*2 + v by ring]
      exact h 2
    exact (Nat.dvd_add_iff_left (Nat.dvd_add (dvd_mul_of_dvd_right ha 2) hv)).mpr hx
  have hf : r ∣ F := by
    rcases hr.dvd_mul.mp hb with h2 | hf
    · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h2 u)).mpr ha
    · exact hf
  have e := Nat.dvd_gcd hf hv
  rw [hc.gcd_eq_one] at e
  exact hr.not_dvd_one e

theorem main : H1 → H2 → OMA.R_oeis_a248516_R1.H1 := by
  intro cassini bunya k hk _
  let F := Nat.fib (2*k+1)
  let u := Nat.fib (2*k)
  let v := Nat.fib (2*k-1)
  have hf : 0 < F := Nat.fib_pos.mpr (by omega)
  have hs : F*v = u^2 + 1 := cassini k (by omega)
  obtain ⟨t, ht, hp⟩ := bunya F u v hf hs (no_fixed (primitive k (by omega)) u) 1
  have he : (F*t+u)^2 + 1 = F * (F*t^2 + 2*u*t + v) := by
    calc
      _ = F * (F * t^2 + 2*u*t) + (u^2 + 1) := by ring
      _ = _ := by rw [← hs]; ring
  have hq : F ≤ F*t^2 + 2*u*t + v := by
    have hle : F*1 ≤ F*t^2 := Nat.mul_le_mul_left _ (by exact one_le_pow₀ ht)
    omega
  refine ⟨F*t+u, by have := Nat.mul_pos hf ht; omega, ?_⟩
  exact OMA.R_oeis_a248516_R1.a_of he hf.ne' hq hp

end
end OMA.R_oeis_a248516_R1_H1_R1
