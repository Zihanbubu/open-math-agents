import OMAReductions.R_oeis_a066435_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a066435_R1_H2_R1
open Finset OMA.S_oeis_a066435
open scoped Classical
noncomputable section

open ArithmeticFunction

/- For odd exponent 2r+1 the local divisor sum contains p+1 as a factor.
   Thus an offset forces a common divisor obstruction and one endpoint
   with very few odd primes of odd multiplicity, irrespective of size. -/
private lemma pairs (p r : ℕ) : p+1 ∣ ∑ i ∈ range (2*r+2), p^i := by
  induction r with
  | zero => simp [geom_sum_two]
  | succ r ih =>
    rw [show 2*(r+1)+2=2*r+2+1+1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    apply dvd_add ih
    rw [pow_succ p (2*r+2)] 
    exact ⟨p^(2*r+2),by ring⟩

private lemma localProd (m : ℕ) (hm : 0 < m) :
    (∏ p ∈ m.primeFactors.filter (fun p => p%2=1 ∧ m.factorization p%2=1), (p+1)) ∣
      sigma 1 m := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne']
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ (filter_subset (fun p => p%2=1 ∧ m.factorization p%2=1) m.primeFactors))
  apply prod_dvd_prod_of_dvd
  intro p hp
  have he := (mem_filter.mp hp).2.2
  simp only [mul_one]
  rw [show m.factorization p+1=2*(m.factorization p/2)+2 by omega]
  exact pairs p _

private lemma twos (m : ℕ) :
    2^(m.primeFactors.filter (fun p => p%2=1 ∧ m.factorization p%2=1)).card ∣
      ∏ p ∈ m.primeFactors.filter (fun p => p%2=1 ∧ m.factorization p%2=1), (p+1) := by
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  have ho := (mem_filter.mp hp).2.1
  omega

def H1 : Prop :=
  let S (m : ℕ) := m.primeFactors.filter (fun p => p%2=1 ∧ m.factorization p%2=1)
  let D (m : ℕ) := ∏ p ∈ S m, (p+1)
  ∀ n e o : ℕ, n ∈ ({3,9,15,21} : Finset ℕ) → 3000 < e → 3000 < o →
    2∣e → o%2=1 → 3∣e → 2 < (sigma 1 o : ℚ)/(o : ℚ) →
    Nat.gcd (D e) (D o) ∣ sigma 1 n →
    (S e).card ≤ (if n=9 then 0 else if n=3 then 2 else if n=15 then 3 else 5) →
    ¬ ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
       (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))

def H2 : Prop :=
  let S (m : ℕ) := m.primeFactors.filter (fun p => p%2=1 ∧ m.factorization p%2=1)
  let D (m : ℕ) := ∏ p ∈ S m, (p+1)
  ∀ n e o : ℕ, n ∈ ({3,9,15,21} : Finset ℕ) → 3000 < e → 3000 < o →
    2∣e → o%2=1 → 3∣e → 2 < (sigma 1 o : ℚ)/(o : ℚ) →
    Nat.gcd (D e) (D o) ∣ sigma 1 n →
    (S o).card ≤ (if n=9 then 0 else if n=3 then 2 else if n=15 then 3 else 5) →
    ¬ ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
       (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))

theorem main : H1 → H2 → OMA.R_oeis_a066435_R1.H2 := by
  intro h1 h2 n e o hn he ho ev od ht hr _ hoff
  change n ∈ ({3,9,15,21} : Finset ℕ) at hn
  change (e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
       (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n) at hoff
  let S (m : ℕ) := m.primeFactors.filter (fun p => p%2=1 ∧ m.factorization p%2=1)
  let D (m : ℕ) := ∏ p ∈ S m, (p+1)
  let b := if n=9 then 0 else if n=3 then 2 else if n=15 then 3 else 5
  have ge : Nat.gcd (D e) (D o) ∣ sigma 1 e :=
    dvd_trans (Nat.gcd_dvd_left _ _) (localProd e (by omega))
  have go : Nat.gcd (D e) (D o) ∣ sigma 1 o :=
    dvd_trans (Nat.gcd_dvd_right _ _) (localProd o (by omega))
  have g : Nat.gcd (D e) (D o) ∣ sigma 1 n := by
    rcases hoff with h|h
    · rw [h.2] at ge
      exact (Nat.dvd_add_right go).mp ge
    · rw [h.2] at go
      exact (Nat.dvd_add_right ge).mp go
  by_cases le : (S e).card ≤ b
  · exact h1 n e o hn he ho ev od ht hr g le hoff
  by_cases lo : (S o).card ≤ b
  · exact h2 n e o hn he ho ev od ht hr g lo hoff
  have de : 2^(b+1) ∣ D e := dvd_trans (Nat.pow_dvd_pow 2 (Nat.lt_of_not_ge le)) (twos e)
  have do' : 2^(b+1) ∣ D o := dvd_trans (Nat.pow_dvd_pow 2 (Nat.lt_of_not_ge lo)) (twos o)
  have bad : ¬ 2^(b+1) ∣ sigma 1 n := by
    unfold b
    simp at hn
    rcases hn with rfl|rfl|rfl|rfl <;> decide +kernel
  exact bad (dvd_trans (Nat.dvd_gcd de do') g)

end
end OMA.R_oeis_a066435_R1_H2_R1

