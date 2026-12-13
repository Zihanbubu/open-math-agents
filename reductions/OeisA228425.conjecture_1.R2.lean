import FormalConjectures.OEIS.«228425»

/-!
# Triangular primes via a rough sieve and a balanced bilinear surface
The two hypotheses are estimates, not consequences of a generic sieve.
The incidence equation is (6x+1-4n)^2 + 8n(n+1) = 24pq+1.
Credit: @Zihanbubu
-/
namespace OMA.R_OeisA228425_conjecture_1_R2
open Finset OeisA228425

def H1 : Prop := ∀ n : ℕ, 1 < n →
  n / ((Nat.log 2 n + 1)^2 + 1) <
    ((Ico 1 n).filter fun x => 4*n < 5*Nat.minFac (x*(x+1)/2+(n-x)^2)).card

open scoped Classical in
def H2 : Prop := ∀ n : ℕ, 1 < n →
  ((Ico 1 n).filter fun x => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    4*n < 5*p ∧ p ≤ q ∧ 4*q < 5*n ∧
    24*p*q + 1 + 48*n*x = (6*x+1)^2 + 24*n^2).card ≤
    n / ((Nat.log 2 n + 1)^2 + 1)

lemma splitProd {n v : ℕ} (lo : 1 < v) (hi : v < n^2)
    (hs : 4*n < 5*v.minFac) (hc : ¬ v.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 4*n < 5*p ∧ p ≤ q ∧ 4*q < 5*n ∧ v = p*q := by
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd v
  change v = p*q at hq
  change 4*n < 5*p at hs
  have qt : 2 ≤ q := by
    by_contra! h
    interval_cases q
    · simp at hq; omega
    · simp at hq
      exact hc (by rw [hq]; exact hp)
  have qd : q ∣ v := by rw [hq]; exact dvd_mul_left q p
  have pq : p ≤ q := Nat.minFac_le_of_dvd qt qd
  have qu : 4*q < 5*n := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul (le_of_lt hs) hh]
  refine ⟨p,q,hp,?_,hs,pq,qu,hq⟩
  by_contra bad
  have lr : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans qd)
  have hsq := Nat.minFac_sq_le_self (show 0 < q by omega) bad
  nlinarith [hp.two_le]

theorem main : H1 → H2 → type_of% @OeisA228425.conjecture_1 := by
  classical
  intro h₁ h₂ n hn
  by_contra bad
  apply (not_le_of_gt (h₁ n hn))
  refine le_trans (card_le_card ?_) (h₂ n hn)
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_Ico.mp h
  let v := x*(x+1)/2+(n-x)^2
  have hc : ¬ v.Prime := by
    intro hp
    exact bad (card_pos.mpr ⟨x,mem_filter.mpr ⟨h,hp⟩⟩)
  have even : 2 ∣ x*(x+1) := by
    rcases Nat.even_or_odd x with he|⟨u,hu⟩
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ x+1) _
  have he := Nat.mul_div_cancel' even
  have hsub : n = x+(n-x) := by omega
  have lo : 1 < v := by
    unfold v
    nlinarith [show 1 ≤ n-x by omega]
  have hi : v < n^2 := by
    unfold v
    nlinarith [show 1 ≤ n-x by omega, congrArg (fun i : ℕ => i^2) hsub]
  obtain ⟨p,q,hp,hq,h₃,h₄,h₅,hv⟩ := splitProd lo hi hx hc
  refine mem_filter.mpr ⟨h,p,q,hp,hq,h₃,h₄,h₅,?_⟩
  unfold v at hv
  nlinarith [congrArg (fun i : ℕ => i^2) hsub, congrArg (fun i : ℕ => i*x) hsub]

end OMA.R_OeisA228425_conjecture_1_R2
