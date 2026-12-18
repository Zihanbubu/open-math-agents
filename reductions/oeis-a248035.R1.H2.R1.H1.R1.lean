import OMAReductions.R_oeis_a248035_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a248035_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a248035
open scoped Classical
noncomputable section

/-- For small odd cores, 1 and 179 are allowed to miss the extra factor two.
The first is below the threshold at level one. For the second we use 1531. -/
def H1 : Prop :=
  ∀ r : ℕ, r ≤ 199 → Odd r →
    ∃ s : ℕ, 0 < s ∧ s ≤ 2*r^2 ∧
      s+r ∣ (2*s).totient^2+r.totient^2 ∧
      (r=1 ∨ r=179 ∨ 2*(s+r) ∣ (2*s).totient^2+r.totient^2)

/-- One witness for the entire tower with odd core r, starting at 4r. -/
def H2 : Prop :=
  ∀ r : ℕ, 199 < r → Odd r →
    ∃ s : ℕ, 0 < s ∧ s ≤ 2*r^2 ∧ s+r ∣ (2*s).totient^2+r.totient^2

/-- Only needed when every admissible weak quotient is odd. Search for
a divisor D of a sum of squares, with D = 2r + tp. The last congruence
retains the factors shared by t and D. The unit case is t = p = 1. -/
def H3 : Prop :=
  ∀ r : ℕ, 199 < r → Odd r →
    (∀ s q : ℕ, 0 < s → s ≤ 2*r^2 → (2*s).totient^2+r.totient^2 = (s+r)*q → Odd q) →
    ∃ t p : ℕ, 0 < t ∧ (p.Prime ∨ (p = 1 ∧ t = 1)) ∧ Odd (p*t) ∧ p*t ≤ 4*r^2 ∧
      let A := 2*r + t*(if p ∣ t then 0 else 1)
      let D := p*t + 2*r
      ∃ Q : ℕ, (A*t.totient)^2 + (t*r.totient)^2 = D*Q ∧
        Q + D*t.totient^2 ≡ 2*A*t.totient^2 [MOD t^2]

theorem liftFour (small : H1) (large : H2) (r : ℕ) (hr : 0 < r) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ m ≤ (4*r)^2 ∧ m + 4*r ∣ m.totient^2 + (4*r).totient^2 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases Nat.even_or_odd r with even|odd
    · obtain ⟨w,hw⟩ := even
      obtain ⟨m,hm,em,bd,dv⟩ := ih w (by omega) (by omega)
      rw [show 4*r = 2*(4*w) by omega]
      refine ⟨2*m,by omega,even_two_mul _,by nlinarith,?_⟩
      rw [Nat.totient_two_mul_of_even em,
        Nat.totient_two_mul_of_even (show Even (4*w) from ⟨2*w,by omega⟩),
        ← Nat.left_distrib,mul_pow,mul_pow,← Nat.left_distrib]
      exact mul_dvd_mul (by decide : 2 ∣ (2:ℕ)^2) dv
    have core : ∃ s : ℕ, 0 < s ∧ s ≤ 2*r^2 ∧ s+r ∣ (2*s).totient^2+r.totient^2 := by
      by_cases a : r ≤ 199
      · obtain ⟨s,u,v,w,_⟩ := small r a odd
        exact ⟨s,u,v,w⟩
      exact large r (by omega) odd
    obtain ⟨s,u,v,w⟩ := core
    refine ⟨4*s,by omega,⟨2*s,by omega⟩,by nlinarith,?_⟩
    rw [← Nat.left_distrib, show 4*s = 2*(2*s) by omega,show 4*r = 2*(2*r) by omega,
      Nat.totient_two_mul_of_even (even_two_mul s),
      Nat.totient_two_mul_of_even (even_two_mul r),Nat.totient_two_mul_of_odd odd,
      mul_pow,mul_pow,← Nat.left_distrib]
    exact mul_dvd_mul_left 4 w

theorem expand {A D t u v z Q : ℕ} (ht : 0 < t) (hd : 0 < D)
    (hz : t*z+A*u = D*u) (hn : (A*u)^2+(t*v)^2 = D*Q)
    (hc : Q + D*u^2 ≡ 2*A*u^2 [MOD t^2]) : D ∣ z^2+v^2 := by
  have he : t^2*(z^2+v^2)+D*(2*A*u^2) = D*(Q+D*u^2) := by
    have hh := congrArg (fun x : ℕ => x^2) hz
    have hx := congrArg (fun x : ℕ => 2*A*u*x) hz
    linear_combination hh - hx + hn
  have hg : D*(2*A*u^2) ≤ D*(Q+D*u^2) := by omega
  have le := Nat.le_of_mul_le_mul_left hg (by omega : D > 0)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' le).mp hc.symm
  have eq : Q+D*u^2 = t^2*j+2*A*u^2 := by omega
  rw [eq,Nat.left_distrib D (t^2*j),Nat.add_right_cancel_iff] at he
  exact ⟨j,Nat.eq_of_mul_eq_mul_left (by positivity : 0<t^2) (he.trans (by ring))⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a248035_R1_H2_R1.H1 := by
  intro small large exceptional n big _ ev p _ _ _ _
  obtain ⟨r,hr⟩ := ev
  rw [show n = 2*r by omega]
  rcases Nat.even_or_odd r with even|odd
  · obtain ⟨w,hw⟩ := even
    rw [show 2*r = 4*w by omega]
    obtain ⟨m,a,_,b,c⟩ := liftFour small large w (by omega)
    exact ⟨m,a,b,c⟩
  by_cases hit : ∃ s : ℕ, 0 < s ∧ s ≤ 2*r^2 ∧ 2*(s+r) ∣ (2*s).totient^2+r.totient^2
  · obtain ⟨s,u,v,w⟩ := hit
    refine ⟨2*s,by omega,by nlinarith,?_⟩
    rw [Nat.totient_two_mul_of_odd odd,← Nat.left_distrib]
    exact w
  have hi : 199 < r ∨ r = 179 := by
    by_cases h : r ≤ 199
    · obtain ⟨s,u,v,_,a|b|c⟩ := small r h odd
      · omega
      · exact Or.inr b
      · exact (hit ⟨s,u,v,c⟩).elim
    omega
  rcases hi with hi|eq
  · have oddq : ∀ s q : ℕ, 0 < s → s ≤ 2*r^2 →
        (2*s).totient^2+r.totient^2 = (s+r)*q → Odd q := by
      intro s q hs bd eq
      rcases Nat.even_or_odd q with e|o
      · obtain ⟨w,hw⟩ := e
        exact (hit ⟨s,hs,bd,w,by rw [eq,hw];ring⟩).elim
      exact o
    obtain ⟨b,x,hb,hx,_,bd,Q,hQ,cong⟩ := exceptional r hi odd oddq
    have pos : 0 < x := hx.elim Nat.Prime.pos (fun h => by omega)
    refine ⟨x*b,by positivity,by nlinarith,?_⟩
    rw [Nat.totient_two_mul_of_odd odd]
    refine expand hb (by positivity : 0 < x*b+2*r) ?_ hQ cong
    rcases hx with h|⟨rfl,rfl⟩
    · by_cases dv : x ∣ b
      · rw [if_pos dv,Nat.totient_mul_of_prime_of_dvd h dv]
        ring
      rw [if_neg dv,Nat.totient_mul_of_prime_of_not_dvd h dv]
      have z : x = x-1+1 := by omega
      linear_combination b*b.totient*z.symm
    simp
    <;> ring
  · subst r
    refine ⟨1531,by decide,by decide,?_⟩
    rw [Nat.totient_prime (by decide +kernel : Nat.Prime 1531),
      Nat.totient_two_mul_of_odd (by decide : Odd 179),
      Nat.totient_prime (by norm_num : Nat.Prime 179)]
    decide +kernel

end
end OMA.R_oeis_a248035_R1_H2_R1_H1_R1
