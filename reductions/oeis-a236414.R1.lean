import OMAStatements.S_oeis_a236414
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a236414_R1
open Finset OMA.S_oeis_a236414
open scoped Classical
noncomputable section

def H1 : Prop := ∀ x y p r : ℕ, p.Prime → r.Prime → x^2+y^2 = p*r → (p*r)%8 = 5 →
    (p%8 = 1 ∧ r%8 = 5) ∨ (p%8 = 5 ∧ r%8 = 1)

def H2 : Prop := ∀ K : ℕ, ∃ X > K, X < (((Ico X (2*X)).filter fun m =>
    X < (pt m ^ 2 + q m ^ 2) ∧ (pt m ^ 2 + q m ^ 2)%8 = 5 ∧ (pt m ^ 2 + q m ^ 2) < (pt m ^ 2 + q m ^ 2).minFac^3).card)^3

def H3 : Prop := ∃ K : ℕ, ∀ X > K,
  let A := (Ico X (2*X)).filter fun m =>
    X < (pt m ^ 2 + q m ^ 2) ∧ (pt m ^ 2 + q m ^ 2)%8 = 5 ∧ (pt m ^ 2 + q m ^ 2) < (pt m ^ 2 + q m ^ 2).minFac^3
  2*(A.filter fun m => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u%8 = 1 ∧ v%8 = 5 ∧ (pt m ^ 2 + q m ^ 2) = u*v).card ≤ A.card

theorem modFour {x y p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (eq : x^2+y^2 = p*r) (ne : p ≠ r) : p%4 ≠ 3 := by
  intro h
  letI : Fact p.Prime := ⟨hp⟩
  have e := Nat.eq_sq_add_sq_iff.mp (show ∃ a b : ℕ, p*r = a^2+b^2 from ⟨x,y,eq.symm⟩)
    p (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,mul_ne_zero hp.ne_zero hr.ne_zero⟩) h
  have nd : ¬ p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp d)
  rw [padicValNat.mul hp.ne_zero hr.ne_zero, padicValNat.self hp.one_lt,
    padicValNat.eq_zero_of_not_dvd nd] at e
  obtain ⟨a,ha⟩ := e
  omega

theorem residues : H1 := by
  intro x y p r hp hr eq h
  have ne : p ≠ r := by
    rintro rfl
    rw [Nat.mul_mod] at h
    have := Nat.mod_lt p (by decide : 0 < 8)
    interval_cases p%8 <;> norm_num at h
  have a := modFour hp hr eq ne
  have b := modFour hr hp (eq.trans (mul_comm _ _)) ne.symm
  rw [Nat.mul_mod] at h
  have ap := Nat.mod_lt p (by decide : 0 < 8)
  have ar := Nat.mod_lt r (by decide : 0 < 8)
  have ax : p%8 ≠ 3 ∧ p%8 ≠ 7 := by omega
  have bx : r%8 ≠ 3 ∧ r%8 ≠ 7 := by omega
  generalize p%8 = i at ax ap h ⊢
  generalize r%8 = j at bx ar h ⊢
  interval_cases i <;> interval_cases j <;> norm_num at h <;> omega

theorem twoLarge : ∀ a z : ℕ, 1 < a → a < z^3 → z ≤ a.minFac → ¬ a.Prime →
  ∃ p q : ℕ, z ≤ p ∧ z ≤ q ∧ p.Prime ∧ q.Prime ∧ a = p*q := by
  intro a z ha hsize hmin hn
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd a
  have qq : q ≠ 1 := by
    intro e
    have he : a = a.minFac := by simpa [e] using hq
    exact hn (show a.Prime from he.symm ▸ hp : Nat.Prime a)
  refine ⟨a.minFac,q,hmin,?_,hp,?_,hq⟩
  · have dvd : q ∣ a := ⟨a.minFac,by rw [mul_comm q]; exact hq⟩
    have n : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hq; omega)
    exact hmin.trans ((Nat.minFac_le_of_dvd (Nat.minFac_prime qq).two_le
      ((Nat.minFac_dvd q).trans dvd)).trans (Nat.minFac_le n))
  by_contra h
  have hpos : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hq; omega)
  have dvd : q ∣ a := ⟨a.minFac,by rw [mul_comm q]; exact hq⟩
  have low : z ≤ q.minFac :=
    hmin.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime qq).two_le
      ((Nat.minFac_dvd q).trans dvd))
  have t := (Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self hpos h)
  exact hsize.not_ge (calc
    z^3 = z * z^2 := by ring
    _ ≤ a.minFac*q := Nat.mul_le_mul hmin t
    _ = a := hq.symm)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236414.main := by
  intro local' many sparse
  obtain ⟨K,hK⟩ := sparse
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨X,hX,lower⟩ := many (K+N+1)
  let A := (Ico X (2*X)).filter fun m =>
    X < (pt m ^ 2 + q m ^ 2) ∧ (pt m ^ 2 + q m ^ 2)%8 = 5 ∧ (pt m ^ 2 + q m ^ 2) < (pt m ^ 2 + q m ^ 2).minFac^3
  have upper := hK X (by omega)
  by_contra! none
  have sub : A ⊆ A.filter (fun m => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u%8 = 1 ∧ v%8 = 5 ∧ (pt m ^ 2 + q m ^ 2) = u*v) := by
    intro m hm
    obtain ⟨hwin,gt,mod8,rough⟩ := mem_filter.mp hm
    have h := (mem_Ico.mp hwin).1
    have np : ¬ Nat.Prime (pt m ^ 2 + q m ^ 2) := by
      intro prime
      have := none _ ⟨prime,m,by omega,rfl⟩
      omega
    obtain ⟨p,r,_,_,hp,hr,eq⟩ := twoLarge _ _ (by omega) rough le_rfl np
    have key := local' _ _ _ _ hp hr eq (eq ▸ mod8)
    refine mem_filter.mpr ⟨hm,?_⟩
    rcases key with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨p,r,hp,hr,a,b,eq⟩
    · exact ⟨r,p,hr,hp,b,a,eq.trans (mul_comm _ _)⟩
  have q1 : 2*A.card ≤ A.card := (Nat.mul_le_mul_left 2 (card_le_card sub)).trans upper
  change X < A.card^3 at lower
  rw [show A.card = 0 by omega] at lower
  simp at lower

end
end OMA.R_oeis_a236414_R1
