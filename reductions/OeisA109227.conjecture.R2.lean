import FormalConjectures.OEIS.«109227»

-- Reduction OeisA109227.conjecture.R2 of Conjectures associated with A109227
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Decimal prefix search via the large prime part of the predecessor
N-1. One need not know the complete factorization or prove a modular
gcd condition at each prime factor of N. Separate a Fermat search with
a large factor from exclusion of a short period of 2 modulo the full
prefix. Both are new obligations, not verified by prefix experiments.
-/
namespace OMA.R_OeisA109227_conjecture_R2
open OeisA109227

def H1 : Prop :=
  ∃ n > 121, ∃ q m : ℕ, q.Prime ∧ 0 < m ∧ a n = q*m+1 ∧ a n < q^2 ∧
    ∃ x : (ZMod (a n))ˣ, (x : ZMod (a n)) = 2 ∧ x^(q*m) = 1

def H2 : Prop :=
  ∀ n > 121, ∀ q m : ℕ, q.Prime → 0 < m → a n = q*m+1 → a n < q^2 →
    (2 : ZMod (a n))^m ≠ 1

theorem large_order (N q m : ℕ) (hq : q.Prime) (hm : 0 < m)
    (eq : N = q*m+1) (lt : N < q^2) (x : (ZMod N)ˣ)
    (pow : x^(q*m) = 1) (short : x^m ≠ 1) : N.Prime := by
  have ord : q ∣ orderOf x := by
    by_contra hn
    exact short (orderOf_dvd_iff_pow_eq_one.mp
      ((hq.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left
        (orderOf_dvd_iff_pow_eq_one.mpr pow)))
  have ht : q ∣ N.totient :=
    ord.trans (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_totient x))
  have hnq : ¬ q ∣ N := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q m)).mp (eq ▸ h : q ∣ q*m+1))
  have h := dvd_mul_of_dvd_left ht (∏ p ∈ N.primeFactors, p)
  rw [Nat.totient_mul_prod_primeFactors] at h
  obtain ⟨p,hp,he⟩ := (Prime.dvd_finsetProd_iff hq.prime (fun p : ℕ => p-1)).mp
    ((hq.dvd_mul.mp h).resolve_left hnq)
  have pr := Nat.prime_of_mem_primeFactors hp
  have pl := pr.two_le
  have lb : q ≤ p-1 := Nat.le_of_dvd (by omega) he
  obtain ⟨r,hr⟩ := Nat.dvd_of_mem_primeFactors hp
  have hr1 : 0 < r := by
    by_contra! h0
    rw [show r = 0 by omega, mul_zero] at hr
    omega
  have heq : p*r = (p-1)*r + r := by rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  have hd : q ∣ r-1 := by
    have hd' : q ∣ (p-1)*r + (r-1) := by
      rw [show (p-1)*r + (r-1) = q*m by omega]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left he r)).mp hd'
  have hr2 : r = 1 := by
    by_contra ne
    have lb' : q ≤ r-1 := Nat.le_of_dvd (by omega) hd
    have hq2 := Nat.mul_le_mul (show q ≤ p by omega) (show q ≤ r by omega)
    rw [← sq] at hq2
    omega
  rw [hr, hr2, mul_one]
  exact pr

theorem main : H1 → H2 → type_of% @OeisA109227.conjecture := by
  rintro ⟨n,hn,q,m,hq,hm,e,lt,x,hx,hpow⟩ hs
  refine ⟨n,by omega,by omega,by omega,large_order _ q m hq hm e lt x hpow ?_⟩
  intro h
  apply hs n hn q m hq hm e lt
  simpa only [Units.val_pow_eq_pow_val, hx, Units.val_one] using congrArg Units.val h




end OMA.R_OeisA109227_conjecture_R2
