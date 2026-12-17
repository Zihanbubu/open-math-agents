import OMAReductions.R_OeisA212844_conjecture_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_OeisA212844_conjecture_R2_H2_R1
open Finset OeisA212844
open scoped Classical
noncomputable section

private theorem liftHit {b h m : ℕ} (od : Odd m) (lt : h < m)
    (e : 2^(2^b*m+2) ≡ 2^b*h [MOD m]) :
    ∃ s : ℕ, 0 < s ∧ a s = 2^b*h := by
  have mp : 0 < m := by omega
  have bm := Nat.le_mul_of_pos_right (2^b) mp
  have bl := Nat.lt_two_pow_self (n := b)
  refine ⟨2^b*m, by positivity, Nat.mod_eq_of_modEq ?_ (Nat.mul_lt_mul_of_pos_left lt (by positivity))⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (od.coprime_two_left.pow_left b)).mp
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm, e⟩

private theorem flt (c p : ℕ) (hp : p.Prime) :
    2^(c*p+2) ≡ 2^(c+2) [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [pow_add, pow_add, Nat.mul_comm c p, pow_mul, ZMod.pow_card]

private theorem single {b h p : ℕ} (hp : p.Prime) (lt : h < p) (pp : 2 < p)
    (e : 2^(2^b+2) ≡ 2^b*h [MOD p]) :
    ∃ s : ℕ, 0 < s ∧ a s = 2^b*h :=
  liftHit (hp.odd_of_ne_two (by omega)) lt ((flt _ p hp).trans e)

private theorem pure (b : ℕ) : ∃ s : ℕ, 0 < s ∧ a s = 2^b*1 := by
  let D := 2^b+2-b
  have bd := Nat.lt_two_pow_self (n := b)
  have d : 2 ≤ D := by dsimp [D]; omega
  have big : 4 ≤ 2^D := Nat.pow_le_pow_right (by decide : 0 < 2) d
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show 2^D-1 ≠ 1 by omega)
  have e : 2^D ≡ 1 [MOD p] := (Nat.modEq_iff_dvd' (show 1 ≤ 2^D by omega)).mpr div |>.symm
  have pp : 2 < p := by
    have := hp.two_le
    by_contra! h
    have eq : p = 2 := by omega
    rw [eq] at e
    have bad := (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (show D ≠ 0 by omega))).symm.trans e
    exact (by decide : ¬ 0 ≡ 1 [MOD 2]) bad
  apply single hp hp.one_lt pp
  have eq : 2^b+2 = b+D := by dsimp [D]; omega
  rw [eq,pow_add]
  exact e.mul_left _

/-- Arbitrarily late single-prime hits on each odd ray. -/
def H1 : Prop := ∀ h : ℕ, Odd h → 1 < h → ∀ B : ℕ, ∃ v p : ℕ,
  B ≤ v ∧ p.Prime ∧ h < p ∧ 2^(2^v+2) ≡ 2^v*h [MOD p]

/-- A sieve on the gaps 2^(2^b*t+2) - 2^b*h at the foot of a covered block.
The search for p uses an exponent independent of p. The second test on t
only uses a residue r of p. For t prime, Fermat reduces this to two crossed tests.
Compare the one-prime extension in A212844.R1. -/
def H2 : Prop := ∀ h b v : ℕ, Odd h → 1 < h → b < v →
  (∃ q : ℕ, q.Prime ∧ h < q ∧ 2^(2^v+2) ≡ 2^v*h [MOD q]) →
  (∀ j : ℕ, b < j → j ≤ v → ∃ s : ℕ, 0 < s ∧ a s = 2^j*h) →
  (∀ q : ℕ, q.Prime → h < q → ¬ 2^(2^b+2) ≡ 2^b*h [MOD q]) →
  ∃ t p r : ℕ, Odd t ∧ p.Prime ∧ 2 < p ∧ t.Coprime p ∧ h < t*p ∧
    2^(2^b*t+2) ≡ 2^b*h [MOD p] ∧ p ≡ r [MOD t.totient] ∧
    2^(2^b*t*r+2) ≡ 2^b*h [MOD t]

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R2.H2 := by
  intro high sieve n _ _ _
  by_cases z : a n / 2 = 0
  · exact ⟨1, by decide, by rw [z]; decide⟩
  obtain ⟨b,h,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd z
  rw [eq]
  by_cases one : h = 1
  · subst h; exact pure b
  have hh : 1 < h := by obtain ⟨k,hk⟩ := od; omega
  obtain ⟨v,q,bv,hq,lq,eq⟩ := high h od hh b
  suffices ∀ x : ℕ, x ≤ v → ∃ s : ℕ, 0 < s ∧ a s = 2^x*h from this b bv
  intro x le
  generalize hd : v - x = d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases top : x = v
    · subst x; exact single hq lq (by omega) eq
    by_cases good : ∃ p : ℕ, p.Prime ∧ h < p ∧ 2^(2^x+2) ≡ 2^x*h [MOD p]
    · obtain ⟨p,hp,lp,e⟩ := good
      exact single hp lp (by omega) e
    push Not at good
    obtain ⟨t,p,r,ot,hp,pp,cp,lt,u,w,zr⟩ := sieve h x v od hh (by omega)
      ⟨q,hq,lq,eq⟩ (fun j jx jv => ih (v-j) (by omega) j jv rfl) good
    apply liftHit (ot.mul (hp.odd_of_ne_two (by omega))) lt
    rw [← Nat.mul_assoc]
    apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    refine ⟨?_,(flt _ p hp).trans u⟩
    exact (OMA.R_OeisA212844_conjecture_R2.powerCong
      (Nat.ModEq.pow_totient ot.coprime_two_left) ((w.mul_left _).add_right 2)).trans zr

end
end OMA.R_OeisA212844_conjecture_R2_H2_R1

