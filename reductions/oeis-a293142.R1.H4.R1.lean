import OMAReductions.R_oeis_a293142_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a293142_R1_H4_R1
open Finset OMA.S_oeis_a293142
open scoped Classical
noncomputable section

-- Alphabet observation: @tharunekam, board 1030431.
-- The cutoff is the search length reported by F. Fröhlich in A293142.

/-- Finite binary words through twelve digits. A witness is one rotation
and a proper divisor. -/
def H1 : Prop :=
  ∀ l : List ℕ, 4 ≤ l.length → l.length ≤ 12 →
    (∀ a ∈ l, a = 1 ∨ a = 5) → 5 ∈ l →
    ∃ i d : ℕ, 1 < d ∧ d < Nat.ofDigits 6 (l.rotate i) ∧ d ∣ Nat.ofDigits 6 (l.rotate i)

/-- Cover the multiplicative orbits of units by a short interval and
the multiplication table. No primality or digit predicates are required. -/
def H2 : Prop :=
  ∀ L : ℕ, 13 ≤ L → ∀ x : ℕ, x < 6^L-1 → x.Coprime (6^L-1) →
    ∃ k ≤ L, let y := (6^k*x) % (6^L-1)
             5*y ≤ 6^L-1 ∨ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ y = a*b

theorem turn (l : List ℕ) (i : ℕ) :
    Nat.ofDigits 6 l ≡ 6^i * Nat.ofDigits 6 (l.rotate i) [MOD 6^l.length-1] := by
  induction i generalizing l with
  | zero => simp; exact Nat.ModEq.refl _
  | succ i ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.rotate_cons_succ,pow_succ',mul_assoc]
      have h := (ih (l ++ [a])).mul_left 6
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at h
      refine Nat.ModEq.trans ?_ h
      rw [Nat.ofDigits_append,Nat.ofDigits_cons,Nat.ofDigits_cons,Nat.ofDigits_nil,
          List.length_cons]
      have one : 0 < 6^(l.length+1) := by positivity
      rw [show 6*(Nat.ofDigits 6 l + 6^l.length*(a+6*0)) =
          a+6*Nat.ofDigits 6 l + a*(6^(l.length+1)-1) by
            have eq := Nat.sub_add_cancel one
            rw [pow_succ] at eq ⊢
            nlinarith [congrArg (fun n : ℕ => a*n) eq]]
      exact Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _)

theorem beyond (l : List ℕ) (h : ∀ a ∈ l, a = 1 ∨ a = 5) :
    6^l.length ≤ 5 * Nat.ofDigits 6 l + 1 ∧
    (5 ∈ l → 6^l.length < 5 * Nat.ofDigits 6 l + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v⟩ := ih (fun b hb => h b (by simp [hb]))
    have := h a (by simp)
    rw [List.length_cons,pow_succ,Nat.ofDigits_cons,List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro (rfl | hv)
    · omega
    · specialize v hv
      omega

theorem five (n : ℕ) : ∃ r : ℕ, 6^n = 5*r+1 := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨6*r+1,by rw [pow_succ,hr]; omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a293142_R1.H4 := by
  intro h1 h2
  constructor
  · change Nat.Prime 211 ∧ IsCircPrime 6 211 ∧ ¬ ∀ d ∈ Nat.digits 6 211, d = 1
    refine ⟨by decide +kernel, ?_, ?_⟩
    · unfold IsCircPrime
      rw [show Nat.digits 6 211 = [1,5,5] by decide +kernel]
      intro i hi
      change i < 3 at hi
      interval_cases i <;> decide +kernel
    · intro h
      exact (by decide : (5:ℕ) ≠ 1) (h 5 (by decide +kernel))
  rintro p ⟨hp,rot,non⟩
  by_contra! big
  let l := Nat.digits 6 p
  have pp : Nat.ofDigits 6 l = p := Nat.ofDigits_digits _ _
  have lt : ∀ d ∈ l, d < 6 := fun d hd => Nat.digits_lt_base (by decide) hd
  have bound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 6) lt
  rw [pp] at bound
  have len : 4 ≤ l.length := by
    by_contra! bad
    have v := Nat.pow_le_pow_right (by decide : 0 < 6) (show l.length ≤ 3 by omega)
    have : p < 216 := by omega
    interval_cases p <;> revert hp <;> decide +kernel
  have prime (i : ℕ) : (Nat.ofDigits 6 (l.rotate i)).Prime := by
    rw [← List.rotate_mod]
    exact rot _ (Nat.mod_lt _ (by omega : 0 < l.length))
  have lead (a : ℕ) (ha : a ∈ l) : ∃ s : List ℕ, s.length+1 = l.length ∧
      (∀ b ∈ s, b ∈ l) ∧ (a + 6*Nat.ofDigits 6 s).Prime := by
    obtain ⟨u,v,hu⟩ := List.mem_iff_append.mp ha
    have h := prime u.length
    rw [hu,List.rotate_append_length_eq,List.cons_append,Nat.ofDigits_cons] at h
    exact ⟨v++u,by simp [hu]; omega,by simp [hu]; grind,h⟩
  have nz (a : ℕ) (ha : a ∈ l) : a ≠ 0 := by
    obtain ⟨s,_,_,q⟩ := lead a ha
    rintro rfl
    rw [zero_add] at q
    have e := q.eq_one_or_self_of_dvd 6 (dvd_mul_right _ _)
    have : 6 = 6 * Nat.ofDigits 6 s := by omega
    rw [← this] at q
    exact (by decide : ¬Nat.Prime 6) q
  have letters (a : ℕ) (ha : a ∈ l) : a = 1 ∨ a = 5 := by
    obtain ⟨s,ls,sub,q⟩ := lead a ha
    have pos : 0 < Nat.ofDigits 6 s := by
      cases s with
      | nil => simp at ls; omega
      | cons b s =>
        have := nz b (sub b (by simp))
        rw [Nat.ofDigits_cons]
        omega
    have two := q.eq_one_or_self_of_dvd 2
    have three := q.eq_one_or_self_of_dvd 3
    have := nz a ha
    have := lt a ha
    omega
  have digit : 5 ∈ l := by
    by_contra no
    exact non (fun d hd => (letters d hd).resolve_right (by rintro rfl; contradiction))
  by_cases small : l.length ≤ 12
  · obtain ⟨i,d,hd,hlt,dv⟩ := h1 l len small letters digit
    have := (prime i).eq_one_or_self_of_dvd _ dv
    omega
  obtain ⟨r,hr⟩ := five l.length
  have pow := Nat.pow_le_pow_right (by decide : 0 < 6) len
  have good (i : ℕ) :
      let z := Nat.ofDigits 6 (l.rotate i)
      6^l.length-1 < 5*z ∧ z < 6^l.length-1 ∧ z.Coprime (6^l.length-1) := by
    let z := Nat.ofDigits 6 (l.rotate i)
    have q : z.Prime := prime i
    have gt := (beyond (l.rotate i) (fun a ha => letters a (List.mem_rotate.mp ha))).2
      (List.mem_rotate.mpr digit)
    have low := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 6)
      (show ∀ a ∈ l.rotate i, a < 6 from fun _ ha => lt _ (List.mem_rotate.mp ha))
    rw [List.length_rotate] at gt low
    change 6^l.length < 5*z+1 at gt
    change z < 6^l.length at low
    have bad : ¬z ∣ 6^l.length-1 := by
      rw [show 6^l.length-1 = 5*r by omega, q.dvd_mul]
      rintro (a|a)
      · have := Nat.le_of_dvd (by decide : 0 < 5) a
        omega
      · have := Nat.le_of_dvd (by omega : 0 < r) a
        omega
    have ne : z ≠ 6^l.length-1 := by rintro e; exact bad (dvd_of_eq e)
    exact ⟨by omega,by omega,q.coprime_iff_not_dvd.mpr bad⟩
  have g := good 0
  simp only [List.rotate_zero,pp] at g
  obtain ⟨k,hk,bad⟩ := h2 l.length (by omega) p g.2.1 g.2.2
  let i := l.length-k
  let z := Nat.ofDigits 6 (l.rotate i)
  have rel : 6^k*p ≡ z [MOD 6^l.length-1] := by
    have h := (turn l i).mul_left (6^k)
    rw [pp,← mul_assoc,← pow_add,show k+i = l.length by unfold i; omega] at h
    refine h.trans ?_
    have w : 6^l.length ≡ 1 [MOD 6^l.length-1] := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 6^l.length)] using
        (Nat.modulus_add_modEq_iff.mpr (Nat.ModEq.refl 1) :
          6^l.length-1+1 ≡ 1 [MOD 6^l.length-1])
    simpa only [one_mul] using w.mul_right z
  have eq : (6^k*p)%(6^l.length-1) = z := by
    exact Eq.trans (show (6^k*p)%(6^l.length-1) = z%(6^l.length-1) from rel)
      (Nat.mod_eq_of_lt (good i).2.1)
  dsimp only at bad
  rw [eq] at bad
  rcases bad with le | ⟨a,b,ha,hb,prod⟩
  · exact (not_le.mpr (good i).1) le
  · have pr : z.Prime := prime i
    have v := pr.eq_one_or_self_of_dvd a ⟨b,prod⟩
    have u := Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < a)
    omega

end
end OMA.R_oeis_a293142_R1_H4_R1
