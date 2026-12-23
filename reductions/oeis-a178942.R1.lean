import OMAStatements.S_oeis_a178942
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a178942_R1
open Finset OMA.S_oeis_a178942
open scoped Classical
noncomputable section

-- The empty positions are all covered by proper factors of the progression modulus.
def H1 : Prop := ∀ d : ℕ, 0 < d → ∃ a M : ℕ, 0 < M ∧ a.Coprime M ∧
  (a+6).Coprime M ∧ (a+6+6*d).Coprime M ∧
  ∀ j : ℕ, 0 < j → j < 6+6*d → j ≠ 6 → ¬ (a+j).Coprime M

-- A three-form instance of Dickson's conjecture. No consecutive-prime condition.
def H2 : Prop := ∀ d a M : ℕ, 0 < d → 0 < M → a.Coprime M →
  (a+6).Coprime M → (a+6+6*d).Coprime M → ∀ B : ℕ, ∃ x > B, x ≡ a [MOD M] ∧
  x.Prime ∧ (x+6).Prime ∧ (x+6+6*d).Prime

theorem cover (D : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ D)
    (u : Finset ℕ) (hu : ∀ j ∈ u, j ≤ D ∧ j ∉ s) :
    ∃ a M : ℕ, 0 < M ∧ (∀ i ∈ s, (a+i).Coprime M) ∧
    (∀ j ∈ u, ¬ (a+j).Coprime M) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,fun _ _ => Nat.coprime_one_right _,by simp⟩
  | @insert j u _ ih =>
    obtain ⟨le,dis⟩ := hu j (mem_insert_self ..)
    obtain ⟨a,M,pos,good,bad⟩ := ih (fun v hv => hu v (mem_insert_of_mem hv))
    obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (M+D+1)
    have co : M.Coprime p := (Nat.coprime_of_lt_prime (by omega) (by omega) prime).symm
    obtain ⟨b,e,f⟩ := Nat.chineseRemainder co a (p-j)
    have zero : b+j ≡ 0 [MOD p] := by
      apply (f.add_right j).trans
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    refine ⟨b,M*p,Nat.mul_pos pos prime.pos,?_,?_⟩
    · intro i hi
      apply Nat.Coprime.mul_right
      · rw [Nat.coprime_iff_gcd_eq_one,(e.add_right i).gcd_eq]
        exact good i hi
      · apply Nat.Coprime.symm
        apply prime.coprime_iff_not_dvd.mpr
        intro hd
        have eq := (Nat.modEq_zero_iff_dvd.mpr hd).trans zero.symm
        have same : i ≡ j [MOD p] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) eq
        have := hs i hi
        exact dis ((same.eq_of_lt_of_lt (by omega) (by omega)) ▸ hi)
    · intro i hi
      rcases mem_insert.mp hi with rfl | hu'
      · exact Nat.not_coprime_of_dvd_of_dvd prime.one_lt
          (Nat.modEq_zero_iff_dvd.mp zero) (dvd_mul_left ..)
      · intro h
        apply bad i hu'
        rw [Nat.coprime_iff_gcd_eq_one,← (e.add_right i).gcd_eq]
        exact Nat.Coprime.of_dvd_right (dvd_mul_right M p) h

theorem covered : H1 := by
  intro d hd
  let s : Finset ℕ := {0,6,6+6*d}
  let u := (Ioo 0 (6+6*d)).erase 6
  have hs : ∀ i ∈ s, i ≤ 6+6*d := by simp [s]
  have hu : ∀ j ∈ u, j ≤ 6+6*d ∧ j ∉ s := by
    intro j hj
    simp [u] at hj
    simp only [s,mem_insert,mem_singleton]
    omega
  obtain ⟨a,M,p,g,h⟩ := cover _ s hs u hu
  refine ⟨a,M,p,?_,g 6 (by simp [s]),?_,?_⟩
  · simpa using g 0 (by simp [s])
  · simpa [add_assoc] using g (6+6*d) (by simp [s])
  · intro j l r ne
    exact h j (mem_erase.mpr ⟨ne,mem_Ioo.mpr ⟨l,r⟩⟩)

theorem adj (x y : ℕ) (l : x < y) (p : x.Prime)
    (empty : ∀ z, x < z → z < y → ¬ Nat.Prime z) :
    Nat.count Nat.Prime y = Nat.count Nat.Prime x + 1 := by
  induction y, l using Nat.le_induction with
  | base => rw [Nat.count_succ,if_pos p]
  | succ j hj ih =>
    rw [Nat.count_succ, if_neg (empty j hj (by omega)), Nat.add_zero]
    exact ih fun z a b => empty z a (by omega)

theorem realize {d : ℕ} (hd : 0 < d) (crt : H1) (lin : H2) (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ (((q : ℚ)-prevP q)/((nextP q : ℚ)-q)).den = d := by
  obtain ⟨b,M,pos,h0,h6,hD,holes⟩ := crt d hd
  obtain ⟨x,large,e,p,q,r⟩ := lin d b M hd pos h0 h6 hD (B+M)
  have hole (z : ℕ) (l : x < z) (u : z < x+6+6*d) (out : z ≠ x+6) : ¬ z.Prime := by
    intro h
    apply holes (z-x) (by omega) (by omega) (by omega)
    rw [Nat.coprime_iff_gcd_eq_one,← (e.add_right (z-x)).gcd_eq,
      show x+(z-x) = z by omega]
    exact Nat.coprime_of_lt_prime (by omega) (by omega) h
  have left := adj x (x+6) (by omega) p (fun z l u => hole z l (by omega) (by omega))
  have right := adj (x+6) (x+6+6*d) (by omega) q
    (fun z l u => hole z (by omega) u (by omega))
  refine ⟨x+6,q,by omega,?_⟩
  have prv : prevP (x+6) = x := by
    unfold prevP
    rw [left, Nat.add_sub_cancel, Nat.nth_count p]
  have nxt : nextP (x+6) = x+6+6*d := by
    unfold nextP
    rw [← right,Nat.nth_count r]
  rw [prv,nxt]
  have eq : (((x+6 : ℕ) : ℚ)-x) / (((x+6+6*d : ℕ) : ℚ)-(x+6 : ℕ)) = (d : ℚ)⁻¹ := by
    push_cast
    have hd' : (d : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [eq,Rat.den_inv_of_ne_zero (by positivity)]
  simp

theorem twoApart {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2 < p) (up : p < q) :
    0 < (q-p) / 2 := by
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178942.main := by
  intro crt lin n hn
  match n with
  | 0 => omega
  | 1 => simp [a]
  | k+2 =>
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have up := h (show k+1 < k+2 by omega)
    have lo := h (show 0 < k+1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at lo
    have d : 0 < gap (k+2) / 2 := twoApart (Nat.prime_nth_prime (k+1))
      (Nat.prime_nth_prime (k+2)) lo up
    obtain ⟨q,pr,lt,eq⟩ := realize d crt lin (a (k+1))
    rw [a]
    let S := {t : ℕ | t.Prime ∧ a (k+1) < t ∧
      (((t : ℚ) - prevP t) / ((nextP t : ℚ) - t)).den = gap (k+2) / 2}
    have ne : S.Nonempty := ⟨q,pr,lt,eq⟩
    exact (Nat.sInf_mem ne).1.pos

end
end OMA.R_oeis_a178942_R1
