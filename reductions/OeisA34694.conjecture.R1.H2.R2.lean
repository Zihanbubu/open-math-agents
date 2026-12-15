import OMAReductions.R_OeisA34694_conjecture_R1

-- Reduction OeisA34694.conjecture.R1.H2.R2 of step OeisA34694.conjecture.R1.H2
-- Credit: @Zihanbubu

/-!
# From prime powers in a progression to the least prime

H1 is a lower bound on the *unweighted prime power* analogue
of the progression count. H2 only involves primes below n: up
to a cube-root cutoff and roots of unity of order dividing two.
It can be studied using elementary prime-count bounds and CRT.
No factor of log n for the multiplicity of exponents is necessary:
two different powers of one prime in this progression would have
a quotient greater than n, impossible below n squared.
This is independent of the odd-modulus argument in #971158.
-/
namespace OMA.R_OeisA34694_conjecture_R1_H2_R2
open Finset OeisA34694
open scoped Classical

def H1 : Prop := ∀ n : ℕ, 10000 < n →
  n < 4*(Nat.log 2 n + 1) *
    ((Ico 2 (n^2)).filter fun m => IsPrimePow m ∧ n ∣ m-1).card

def H2 : Prop := ∀ n : ℕ, 10000 < n →
  4*(Nat.log 2 n + 1) *
    ((Ico 2 n).filter fun p => p.Prime ∧ (p^3 < n^2 ∨ n ∣ p^2-1)).card ≤ n

theorem no_chain {n x y : ℕ} (hn : 1 < n) (hx : 2 ≤ x)
    (hy : y < n^2) (dx : n ∣ x-1) (dy : n ∣ y-1)
    (dvd : x ∣ y) : y ≤ x := by
  by_contra! gt
  have le := Nat.le_of_dvd (by omega : 0 < x-1) dx
  obtain ⟨c,rfl⟩ := dvd
  have hc : 1 < c := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    omega
  have mod1 (a : ℕ) (ha : 1 < a) (h : n ∣ a-1) : a % n = 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a)]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn]
  have h := mod1 (x*c) (by omega) dy
  rw [Nat.mul_mod, mod1 x (by omega) dx, one_mul, Nat.mod_mod] at h
  have cn : n ≤ c := by
    by_contra! sm
    rw [Nat.mod_eq_of_lt sm] at h
    omega
  exact hy.not_ge (by rw [pow_two]; exact Nat.mul_le_mul (by omega) cn)

theorem main : H1 → H2 → OMA.R_OeisA34694_conjecture_R1.H2 := by
  intro h1 h2 n hn
  let S := (Ico 2 (n^2)).filter fun m => IsPrimePow m ∧ n ∣ m-1
  let T := (Ico 2 n).filter fun p => p.Prime ∧ (p^3 < n^2 ∨ n ∣ p^2-1)
  have gap : 4*(Nat.log 2 n + 1)*T.card < 4*(Nat.log 2 n + 1)*S.card :=
    (h2 n hn).trans_lt (h1 n hn)
  by_contra bad
  apply gap.not_ge
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn Nat.minFac
  · intro m hm
    obtain ⟨hi,pw,dv⟩ := mem_filter.mp (show m ∈ S from hm)
    obtain ⟨low,high⟩ := mem_Ico.mp hi
    have pr := Nat.minFac_prime (show m ≠ 1 by omega)
    have np : ¬m.Prime := by
      intro prime
      apply bad
      apply lt_of_le_of_lt _ high
      apply Nat.sInf_le
      exact ⟨prime,dv⟩
    have sm := Nat.minFac_sq_le_self (by omega : 0 < m) np
    have mn : m.minFac < n := by nlinarith
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨pr.two_le,mn⟩,pr,?_⟩
    let e := m.factorization m.minFac
    have eq : m.minFac ^ e = m := pw.minFac_pow_factorization_eq
    by_cases he : 3 ≤ e
    · left
      exact lt_of_le_of_lt (Nat.pow_le_pow_right pr.pos he) (eq.trans_lt high)
    right
    have he2 : e = 2 := by
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with h|h|h
      · rw [h,pow_zero] at eq
        omega
      · rw [h,pow_one] at eq
        exact (np (eq ▸ pr : m.Prime)).elim
      · exact h
    rw [← he2,eq]
    exact dv
  · intro x hx y hy he
    obtain ⟨ix,px,dx⟩ := mem_filter.mp (show x ∈ S from hx)
    obtain ⟨iy,py,dy⟩ := mem_filter.mp (show y ∈ S from hy)
    obtain ⟨lx,ux⟩ := mem_Ico.mp ix
    obtain ⟨ly,uy⟩ := mem_Ico.mp iy
    have chain : x ∣ y ∨ y ∣ x := by
      have ex := px.minFac_pow_factorization_eq
      have ey := py.minFac_pow_factorization_eq
      rw [he] at ex
      rcases le_total (x.factorization y.minFac) (y.factorization y.minFac) with h|h
      · left
        simpa only [ex,ey] using pow_dvd_pow y.minFac h
      · right
        simpa only [ex,ey] using pow_dvd_pow y.minFac h
    rcases chain with h|h
    · exact Nat.le_antisymm (Nat.le_of_dvd (by omega) h) (no_chain (by omega) lx uy dx dy h)
    · exact Nat.le_antisymm (no_chain (by omega) ly ux dy dx h) (Nat.le_of_dvd (by omega) h)


end OMA.R_OeisA34694_conjecture_R1_H2_R2
