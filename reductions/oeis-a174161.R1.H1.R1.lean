import OMAReductions.R_oeis_a174161_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a174161_R1_H1_R1
open Finset OMA.S_oeis_a174161
open scoped Classical
noncomputable section

/-- Every prime is eventually emitted. This is also necessary by the parent reduction. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ, (terms n).headD 0 = p

/-- Order regularity. If the class -2 modulo an odd d contains arbitrarily
large emitted primes, this still holds at times when all primes up to half
the emitted prime have already been seen. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → Odd d →
    (∀ C : ℕ, ∃ n : ℕ, C < (terms n).headD 0 ∧ d ∣ (terms n).headD 0 + 2) →
    ∀ B : ℕ, ∃ m : ℕ, B < (terms m).headD 0 ∧ d ∣ (terms m).headD 0 + 2 ∧
      ∀ q : ℕ, q.Prime → 2*q ≤ (terms m).headD 0 → q ∈ terms m

lemma necessary (h : OMA.R_oeis_a174161_R1.H1) : H1 := by
  intro p hp
  obtain ⟨n, hn, e⟩ := (OMA.R_oeis_a174161_R1.primes_of_unbounded h).2.2 hp
  exact ⟨n-1,e⟩

lemma moduli (B : ℕ) :
    ∃ d : ℕ, 3 ≤ d ∧ Odd d ∧ ∀ j < B, 4*j+1 ∣ d := by
  induction B with
  | zero => exact ⟨3, le_rfl, by decide, by simp⟩
  | succ B ih =>
    obtain ⟨d,hd,ho,h⟩ := ih
    refine ⟨d*(4*B+1), hd.trans (Nat.le_mul_of_pos_right _ (by omega)),
      ho.mul ⟨2*B,by ring⟩, ?_⟩
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e | lt
    · subst j; exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (h _ lt) _

lemma frequent (h : H1) (d : ℕ) (hd : 3 ≤ d) (ho : Odd d) (C : ℕ) :
    ∃ n : ℕ, C < (terms n).headD 0 ∧ d ∣ (terms n).headD 0 + 2 := by
  have cop : (d - 2).Coprime d :=
    (Nat.coprime_self_sub_left (by omega : 2 ≤ d)).mpr (Nat.coprime_two_left.mpr ho)
  obtain ⟨p,hp,pp,he⟩ := Nat.forall_exists_prime_gt_and_modEq C (by omega : d ≠ 0) cop
  obtain ⟨n,e⟩ := h p pp
  refine ⟨n, by rwa [e], ?_⟩
  rw [e]
  have hm := he.add_right 2
  rw [Nat.sub_add_cancel (by omega : 2 ≤ d)] at hm
  exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d)))

lemma blocked {x j q : ℕ} (hj : 1 ≤ j) (hx : 2*(4*j+1) ≤ x)
    (hd : 4*j+1 ∣ x+2) (hq : q.Prime) (ht : q ∣ 2*j*x-1) : 2*q ≤ x := by
  obtain ⟨r,hr⟩ := hd
  have hr' : 0 < r := by
    by_contra! he
    rw [show r = 0 by omega, mul_zero] at hr
    omega
  have hpos : 1 ≤ 2*j*r := by nlinarith
  have ident : 2*j*x-1 = (4*j+1)*(2*j*r-1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have key : (4*j+1)*(2*j*r) = 2*j*(x+2) := by rw [hr]; ring
    rw [key, Nat.mul_add]
    omega
  rw [ident] at ht
  rcases hq.dvd_mul.mp ht with h|h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have hh : 2 ≤ 2*j*r := by nlinarith
    have := Nat.le_of_dvd (by omega) h
    rw [Nat.add_mul, one_mul] at hr
    nlinarith [Nat.sub_add_cancel hpos]

theorem main : H1 → H2 → OMA.R_oeis_a174161_R1.H1 := by
  intro h₁ h₂ B
  obtain ⟨d,hd,ho,hM⟩ := moduli B
  obtain ⟨n,hn,he,hs⟩ := h₂ d hd ho (frequent h₁ d hd ho) (2*(4*B+1))
  refine ⟨n+2, by omega, ?_⟩
  rw [k, Nat.add_sub_cancel]
  obtain ⟨hj,q,hq,hdiv,miss⟩ := OMA.R_oeis_a174161_R1.multiplier_spec (terms n)
    (OMA.R_oeis_a174161_R1.heads_prime n)
  by_contra! h
  exact miss (hs q hq (blocked hj (by omega) (dvd_trans (hM _ h) he) hq hdiv))

end
end OMA.R_oeis_a174161_R1_H1_R1
