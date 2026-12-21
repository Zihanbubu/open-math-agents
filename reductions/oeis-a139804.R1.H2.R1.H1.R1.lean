import OMAReductions.R_oeis_a139804_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a139804_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a139804
open scoped Classical
noncomputable section

-- Count offsets, not representations. The two estimates are
-- conjectural and have different types of input. The sieve sees
-- arbitrary small divisors, not the primality of the candidate.

/-- Lower bound for a cuberoot sieve in the factorial interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Even n →
    let N : ℕ := 3^n
    N/n + 3 < ((Ico (N+1) ((N+1)^2)).filter fun j => j.Prime ∧
      ∀ d : ℕ, 2 ≤ d → d^3 ≤ N.factorial+j → ¬ d ∣ N.factorial+j).card

/-- Upper bound for the count of balanced products of two primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Even n →
    let N : ℕ := 3^n
    ((Ico (N+1) ((N+1)^2)).filter fun j => j.Prime ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N.factorial+j = p*q ∧
        N.factorial+j < p^3 ∧ N.factorial+j < q^3).card ≤ N/n + 3

lemma pair_of_rough (x : ℕ) (hx : 2 ≤ x) (hn : ¬ x.Prime)
    (hr : ∀ d : ℕ, 2 ≤ d → d^3 ≤ x → ¬ d ∣ x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x = p*q ∧ x < p^3 ∧ x < q^3 := by
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  obtain ⟨q,he⟩ := hpx
  have hq : 2 ≤ q := by
    by_contra! h
    interval_cases q
    · simp at he
      omega
    · simp at he; exact hn (he.symm ▸ hp)
  have hb (d : ℕ) (hd : 2 ≤ d) (hdx : d ∣ x) : x < d^3 :=
    lt_of_not_ge (fun h => hr d hd h hdx)
  refine ⟨p,q,hp,?_,he,hb p hp.two_le (dvd_of_mul_right_eq q he.symm),
    hb q hq (dvd_of_mul_left_eq p he.symm)⟩
  by_contra hc
  obtain ⟨r,hrp,hrq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  obtain ⟨s,hs⟩ := hrq
  have hs2 : 2 ≤ s := by
    by_contra! h
    interval_cases s
    · simp at hs
      omega
    · simp at hs; exact hc (hs.symm ▸ hrp)
  let d := min p (min r s)
  have hd : 2 ≤ d := le_min hp.two_le (le_min hrp.two_le hs2)
  have hdx : d ∣ x := by
    rw [he,hs]
    unfold d
    simp only [min_def]
    split_ifs <;> first | exact dvd_mul_right _ _ | exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _ | exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h3 : d^3 ≤ x := by
    rw [he,hs,show d^3=d*(d*d) by ring]
    exact Nat.mul_le_mul (min_le_left _ _) (Nat.mul_le_mul
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  exact (hb d hd hdx).not_ge h3
theorem main : H1 → H2 → OMA.R_oeis_a139804_R1_H2_R1.H1 := by
  intro lo hi n hn even _
  by_contra hnop
  refine (not_lt.mpr (le_trans ?_ (hi n hn even))) (lo n hn even)
  apply card_le_card
  intro j hj
  obtain ⟨hj,hprime,hr⟩ := mem_filter.mp hj
  obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1,hj2⟩,hprime,?_⟩
  refine pair_of_rough _ ?_ ?_ hr
  · have := hprime.two_le
    omega
  · exact fun hp => hnop ⟨j,hprime,hj1,hj2,hp⟩

end
end OMA.R_oeis_a139804_R1_H2_R1_H1_R1
