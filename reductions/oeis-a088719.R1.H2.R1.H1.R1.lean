import OMAReductions.R_oeis_a088719_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a088719_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a088719
open scoped Classical
noncomputable section

/- For fixed endpoints and a divisor T of their sum of seventh powers,
there is at most one candidate inner product. Use the first crossing
of a cubic, followed by an exact hit test and a square test. The
straight pairing mod 29 becomes an oriented trace test, lifted to
29^7 when one endpoint vanishes. No inner variables are quantified. -/

def H1 : Prop :=
  ∀ l o e : ℕ, 0 < l → l < o → 0 < e →
    let T := l+o+7*e
    let N := l^7+o^7
    let q := sInf {x : ℕ | T^7 ≤ N+7*T*(x*(T^2-x)^2)}
    let D := T^2-4*q
    T ∣ N → 4*q < T^2 → T^7 = N+7*T*(q*(T^2-q)^2) →
    ((N : ZMod 29) ≠ 0) →
    ((l : ZMod 29) = 0 ∨ (o : ZMod 29) = 0) →
    29 ∣ q →
    (let S : ZMod (29^7) := T
     let Q : ZMod (29^7) := q
     (o : ZMod (29^7))^7 - (l : ZMod (29^7))^7 =
       (Nat.sqrt D : ZMod (29^7)) * (S^6-5*Q*S^4+6*Q^2*S^2-Q^3)) →
    ¬ IsSquare D

def H2 : Prop :=
  ∀ l o e : ℕ, 0 < l → l < o → 0 < e →
    let T := l+o+7*e
    let N := l^7+o^7
    let q := sInf {x : ℕ | T^7 ≤ N+7*T*(x*(T^2-x)^2)}
    let D := T^2-4*q
    T ∣ N → 4*q < T^2 → T^7 = N+7*T*(q*(T^2-q)^2) →
    ((N : ZMod 29) ≠ 0) →
    ((l : ZMod 29) ≠ 0 ∧ (o : ZMod 29) ≠ 0) →
    ((q : ZMod 29)^7 = ((l : ZMod 29)*o)^7) →
    (let S : ZMod (29) := T
     let Q : ZMod (29) := q
     (o : ZMod (29))^7 - (l : ZMod (29))^7 =
       (Nat.sqrt D : ZMod (29)) * (S^6-5*Q*S^4+6*Q^2*S^2-Q^3)) →
    ¬ IsSquare D

lemma rising {T a b : ℕ} (hab : a < b) (hb : 4*b ≤ T^2) :
    a*(T^2-a)^2 < b*(T^2-b)^2 := by
  let L := T^2
  let d := L - 2*(a+b)
  let c := b-a
  have hc : 0 < c := by dsimp [c]; omega
  have bc : b = a+c := by dsimp [c]; omega
  have eq : T^2 = 2*(a+b)+d := by dsimp [d,L]; omega
  have e1 : T^2-a = a+2*b+d := by omega
  have e2 : T^2-b = 2*a+b+d := by omega
  rw [e1,e2,bc]
  have e : (a+c)*(2*a+(a+c)+d)^2 =
      a*(a+2*(a+c)+d)^2 + c*((2*(a+(a+c))+d)*d+a^2+a*(a+c)+(a+c)^2) := by ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by positivity)

lemma recover {m h T N : ℕ} (sum : m+h=T) (eq : N=m^7+h^7) (pos : 0<T) :
    sInf {x : ℕ | T^7 ≤ N+7*T*(x*(T^2-x)^2)} = m*h := by
  have prod : 4*(m*h) ≤ T^2 := by rw [←sum]; zify; nlinarith [sq_nonneg ((m:ℤ)-h)]
  have ident : T^7 = N+7*T*(m*h*(T^2-m*h)^2) := by
    rw [eq,←sum,show (m+h)^2-m*h = m^2+m*h+h^2 by
      apply Nat.sub_eq_of_eq_add
      ring]
    ring
  let C := {x : ℕ | T^7 ≤ N+7*T*(x*(T^2-x)^2)}
  have hit : m*h ∈ C := ident.le
  refine le_antisymm (Nat.sInf_le hit) (le_of_not_gt fun lt => ?_)
  have lo : T^7 ≤ N+7*T*(sInf C*(T^2-sInf C)^2) := Nat.sInf_mem ⟨_,hit⟩
  exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (rising lt prod)
    (show 0 < 7*T by positivity)) N).not_ge (ident.ge.trans lo)


lemma trace_test (r l m h o : ℕ) (a : (l : ZMod r)^7 = (m : ZMod r)^7)
    (b : (o : ZMod r)^7 = (h : ZMod r)^7) (lt : m < h) :
    (o : ZMod r)^7 - (l : ZMod r)^7 =
    ((h-m : ℕ) : ZMod r) * (((m+h : ℕ) : ZMod r)^6 -
      5*((m*h : ℕ) : ZMod r)*((m+h : ℕ) : ZMod r)^4 +
      6*((m*h : ℕ) : ZMod r)^2*((m+h : ℕ) : ZMod r)^2 -
      ((m*h : ℕ) : ZMod r)^3) := by
  rw [a,b,Nat.cast_sub lt.le]
  push_cast
  ring

lemma vanish {n : ℕ} (hn : (n : ZMod 29) = 0) :
    (n : ZMod (29^7))^7 = 0 := by
  rw [←Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr
    (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hn) 7)

theorem main : H1 → H2 → OMA.R_oeis_a088719_R1_H2_R1.H1 := by
  intro singular unit l m h o e pl lm mh ho pe sum _ _ nz a b _ eq
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  change (l : ZMod 29)^7 = (m : ZMod 29)^7 at a
  change (o : ZMod 29)^7 = (h : ZMod 29)^7 at b
  have div : (m+h) ∣ l^7 + o^7 := by
    rw [eq]
    exact Odd.nat_add_dvd_pow_add_pow (x := m) (y := h) (by decide : Odd 7)
  have disc : (m+h)^2 = (h-m)^2 + 4*(m*h) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mh.le
    rw [Nat.add_sub_cancel_left]; ring
  have pd : 4*(m*h) < (m+h)^2 := by
    rw [disc]; exact Nat.lt_add_of_pos_left (pow_pos (Nat.sub_pos_of_lt mh) _)
  have hit : (m+h)^7 = l^7+o^7+7*(m+h)*(m*h*((m+h)^2-m*h)^2) := by
    rw [eq,show (m+h)^2-m*h = m^2+m*h+h^2 by
      apply Nat.sub_eq_of_eq_add
      ring]
    ring
  have nonzero : ((l^7 + o^7 : ℕ) : ZMod 29) ≠ 0 := by push_cast; exact nz
  have root : (m+h)^2-4*(m*h) = (h-m)^2 := by omega
  have sqr : IsSquare ((m+h)^2-4*(m*h)) := ⟨h-m,by rw [root,pow_two]⟩
  have idx := recover sum eq (by omega)
  rw [←sum] at idx
  by_cases z : (l : ZMod 29) = 0 ∨ (o : ZMod 29) = 0
  · have both : (l : ZMod (29^7))^7 + (o : ZMod (29^7))^7 =
        (m : ZMod (29^7))^7 + (h : ZMod (29^7))^7 := by
      simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod (29^7))) eq
    have lifts : 29 ∣ m*h ∧ (l : ZMod (29^7))^7 = (m : ZMod (29^7))^7 ∧
        (o : ZMod (29^7))^7 = (h : ZMod (29^7))^7 := by
      rcases z with zl|zo
      · have zm : (m : ZMod 29) = 0 := by
          by_contra ne
          exact pow_ne_zero 7 ne (a.symm.trans (by rw [zl]; norm_num))
        have L := (vanish zl).trans (vanish zm).symm
        rw [L] at both
        exact ⟨dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp zm) _, L, add_left_cancel both⟩
      · have zh : (h : ZMod 29) = 0 := by
          by_contra ne
          exact pow_ne_zero 7 ne (b.symm.trans (by rw [zo]; norm_num))
        have R := (vanish zo).trans (vanish zh).symm
        rw [R] at both
        exact ⟨dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp zh) _, add_right_cancel both, R⟩
    have bad := singular l o e pl (by omega) pe
    dsimp only at bad
    rw [←sum,idx] at bad
    refine bad div pd hit nonzero z lifts.1 ?_ sqr
    rw [root,pow_two (h-m),Nat.sqrt_eq]
    exact trace_test _ l m h o lifts.2.1 lifts.2.2 mh
  · have bad := unit l o e pl (by omega) pe
    dsimp only at bad
    rw [←sum,idx] at bad
    refine bad div pd hit nonzero (not_or.mp z) ?_ ?_ sqr
    · rw [Nat.cast_mul,mul_pow,mul_pow,a,b]
    · rw [root,pow_two (h-m),Nat.sqrt_eq]
      exact trace_test _ l m h o a b mh

end
end OMA.R_oeis_a088719_R1_H2_R1_H1_R1
