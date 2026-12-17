import OMAReductions.R_oeis_a004062_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a004062_R1_H1_R1
open Finset OMA.S_oeis_a004062
open scoped Classical
noncomputable section

-- Partial Pocklington criterion, specialized to the half-exponent factor.
-- See https://t5k.org/prove/prove3_1.html for the N-1 method.
/-- Only primes dividing 2*(6^j+1) are tested, always at base two. -/
def H1 : Prop := ∀ B : ℕ, ∃ j > B,
  let N : ℕ := (6^(2*j+1)-1)/5
  N ∣ 2^(N-1)-1 ∧ ∀ q : ℕ, q.Prime → q ∣ 2*(6^j+1) →
    Nat.Coprime N (2^((N-1)/q)-1)

/-- Recovering a prescribed factor from prime-index order tests. -/
def H2 : Prop := ∀ m f d : ℕ, f ∣ m → d ∣ m →
  (∀ q : ℕ, q.Prime → q ∣ f → ¬ d ∣ m/q) → f ∣ d

theorem main : H1 → H2 → OMA.R_oeis_a004062_R1.H1 := by
  intro cert liftD
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨j,hj,fer,tests⟩ := cert B
  let x := 6^j
  let N := (6^(2*j+1)-1)/5
  let f := 2*(x+1)
  refine ⟨2*j+1,?_,by omega⟩
  change N.Prime
  have big : 6 ≤ x := Nat.pow_le_pow_right (show 0 < (6:ℕ) by decide) (show 1 ≤ j by omega)
  have hx : x % 5 = 1 := by
    have h := (show 6 ≡ 1 [MOD 5] by decide).pow j
    simpa [Nat.ModEq,x] using h
  have hn : 5*N+1 = x^2*6 := by
    have h : 6^(2*j+1) = x^2*6 := by unfold x;rw [pow_succ,mul_comm 2 j,pow_mul]
    have he : x^2*6 % 5 = 1 := by rw [Nat.mul_mod,Nat.pow_mod,hx]
    unfold N
    rw [h]
    omega
  have ng : 1 < N := by nlinarith
  have hf : f ∣ N-1 := by
    obtain ⟨t,ht⟩ : ∃ t : ℕ, x = 5*t+1 := ⟨x/5,by omega⟩
    refine ⟨3*t,?_⟩
    unfold f
    rw [ht] at hn ⊢
    apply Nat.sub_eq_of_eq_add
    nlinarith
  have large : N < f^2 := by unfold f;nlinarith
  let p := N.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ N := Nat.minFac_dvd N
  let : Fact p.Prime := ⟨pp⟩
  have ord (e : ℕ) : orderOf (2:ZMod p) ∣ e ↔ p ∣ 2^e-1 := by
    rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_zero_iff]
    have h : 1 ≤ (2:ℕ)^e := by have : e < 2^e := Nat.lt_two_pow_self;omega
    rw [Nat.cast_sub h,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero]
  have dd := (ord (N-1)).mpr (pd.trans fer)
  have nz : (2:ZMod p) ≠ 0 := by
    intro h
    have g := orderOf_dvd_iff_pow_eq_one.mp dd
    rw [h,zero_pow (by omega)] at g
    exact zero_ne_one g
  have dv : f ∣ orderOf (2:ZMod p) := by
    apply liftD _ _ _ hf dd
    intro q qp qd d
    have cc := tests q qp qd
    have bad := Nat.dvd_gcd pd ((ord _).mp d)
    rw [cc.gcd_eq_one] at bad
    exact pp.not_dvd_one bad
  have pf : f ≤ p-1 := Nat.le_of_dvd (by have := pp.two_le;omega)
    (dv.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)))
  by_contra hc
  exact large.not_ge ((Nat.pow_le_pow_left (show f ≤ p by omega) 2).trans
    (Nat.minFac_sq_le_self (by omega) hc))

end
end OMA.R_oeis_a004062_R1_H1_R1

