import FormalConjectures.OEIS.«219838»

/-!
# A cyclotomic descent and a two-stage sieve
Credit: @Zihanbubu

Transfer a balanced prime factor p of Phi_3(t) to Phi_3(t-p).
H1 is a relative rough-number estimate. H2 counts shifted divisors
with a cofactor restriction, not primes of the original polynomial.
-/
namespace OMA.R_OeisA219838_conjecture_1_R2
open Finset

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≠ 16 → n ≠ 31 → n ≠ 35 →
  let I := Icc 1 (n/2)
  let v := fun x => x*(n-x)
  let rough := fun x => v x < 2 * Nat.minFac ((v x)^2+v x+1)
  (I.filter rough).card < 2 * (I.filter fun x =>
    7*v x < 10 * Nat.minFac ((v x)^2+v x+1)).card

open scoped Classical in
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≠ 16 → n ≠ 31 → n ≠ 35 →
  let I := Icc 1 (n/2)
  let v := fun x => x*(n-x)
  let rough := fun x => v x < 2 * Nat.minFac ((v x)^2+v x+1)
  2 * (I.filter fun x => ∃ r p z : ℕ, v x = p+r ∧ 10*r < 3*v x ∧ p.Prime ∧
    r^2+r+1 = p*z ∧ p ≤ (p+2*r+1+z).minFac).card ≤ (I.filter rough).card

lemma descend (t : ℕ) (ht : 0 < t)
    (hs : 7*t < 10 * Nat.minFac (t^2+t+1)) (hc : ¬ Nat.Prime (t^2+t+1)) :
    ∃ r p z : ℕ, t = p+r ∧ 10*r < 3*t ∧ p.Prime ∧
      r^2+r+1 = p*z ∧ p ≤ (p+2*r+1+z).minFac := by
  let p := (t^2+t+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hle : p ≤ t := by
    have hh : p^2 ≤ t^2+t+1 := Nat.minFac_sq_le_self (by omega) hc
    by_contra! h
    nlinarith
  let r := t-p
  have eq : t = p+r := by omega
  have hdiv : p ∣ r^2+r+1 := by
    have h : p ∣ t^2+t+1 := Nat.minFac_dvd _
    have he : t^2+t+1 = p*(p+2*r+1) + (r^2+r+1) := by rw [eq]; ring
    rw [he] at h
    exact (Nat.dvd_add_right (dvd_mul_right p _)).mp h
  obtain ⟨z,hz⟩ := hdiv
  have he : t^2+t+1 = p*(p+2*r+1+z) := by rw [eq]; nlinarith
  refine ⟨r,p,z,eq,by omega,hp,hz,?_⟩
  have hq := Nat.minFac_prime (n := p+2*r+1+z) (by have := hp.two_le; omega)
  exact Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd _).trans
    (show p+2*r+1+z ∣ t^2+t+1 by rw [he]; exact dvd_mul_left _ _))

theorem main : H1 → H2 → type_of% @OeisA219838.conjecture_1 := by
  classical
  intro h₁ h₂ n hn
  unfold OeisA219838.a
  apply card_pos.mpr
  by_cases h16 : n = 16
  · subst n; exact ⟨1, mem_filter.mpr ⟨by decide, by norm_num⟩⟩
  by_cases h31 : n = 31
  · subst n; exact ⟨6, mem_filter.mpr ⟨by decide, by norm_num⟩⟩
  by_cases h35 : n = 35
  · subst n; exact ⟨2, mem_filter.mpr ⟨by decide, by norm_num⟩⟩
  specialize h₁ n hn h16 h31 h35
  specialize h₂ n hn h16 h31 h35
  by_contra he
  apply (not_le.mpr (lt_of_le_of_lt h₂ h₁))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have hj := mem_Icc.mp hi
  refine mem_filter.mpr ⟨hi, descend (x*(n-x)) (Nat.mul_pos (by omega) (by omega)) hr ?_⟩
  exact fun h => he ⟨x, mem_filter.mpr ⟨hi,h⟩⟩

end OMA.R_OeisA219838_conjecture_1_R2
