import OMAReductions.R_oeis_a401787_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a401787_R1_H2_R1
open Finset OMA.S_oeis_a401787
open scoped Classical
noncomputable section

/- The index argument follows @Ethant35 (A401787.R2).
Use an asymmetric triple and a sum over divisors of the last translate. -/
private def pool (x : ℕ) := (Ioo x (2*x)).filter fun q =>
  q.Prime ∧ (q+2).Prime ∧ (q+6).Prime ∧ (q+8)^9 < (q+8).minFac^20

private def losses (x : ℕ) (d : ℕ) := (Ioo x (2*x)).filter fun q =>
  q.Prime ∧ (q+2).Prime ∧ (q+6).Prime ∧ d.Prime ∧ d ∣ q+8 ∧
    d^2 ≤ q+8 ∧ (q+8)^9 < d^20 ∧ (q+8)^3 < (q+8).minFac^20

private def factors (x : ℕ) := range ((2*x+8).sqrt+1)

private theorem cover (x : ℕ) (h : ¬ ∃ q ∈ pool x, (q+8).Prime) :
    (pool x).card ≤ ∑ d ∈ factors x, (losses x d).card := by
  refine le_trans (b := ((factors x).biUnion (losses x)).card) ?_ card_biUnion_le
  apply card_le_card
  intro q hq
  have np : ¬ (q+8).Prime := fun hp => h ⟨q,hq,hp⟩
  obtain ⟨hi,h1,h2,h3,h4⟩ := mem_filter.mp hq
  have hd := Nat.minFac_sq_le_self (show 0 < q+8 by omega) np
  refine mem_biUnion.mpr ⟨(q+8).minFac, mem_range.mpr (Nat.lt_succ_of_le ?_),
    mem_filter.mpr ⟨hi,h1,h2,h3,Nat.minFac_prime (by omega),Nat.minFac_dvd _,hd,h4,lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 9)) h4⟩⟩
  have ht := (mem_Ioo.mp hi).2
  exact Nat.le_sqrt.mpr (by nlinarith)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
private theorem bridge (x : ℕ) (lo : 821 ≤ x) (hi : x < 4194304) :
    ∃ q, x < q ∧ q < 2*x ∧ IsPrimeQuadruplet q := by
  by_cases h0 : x < 1481
  · exact ⟨1481, h0, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h1 : x < 2081
  · exact ⟨2081, h1, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h2 : x < 3461
  · exact ⟨3461, h2, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h3 : x < 5651
  · exact ⟨5651, h3, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h4 : x < 9431
  · exact ⟨9431, h4, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h5 : x < 18041
  · exact ⟨18041, h5, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h6 : x < 34841
  · exact ⟨34841, h6, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h7 : x < 69491
  · exact ⟨69491, h7, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h8 : x < 135461
  · exact ⟨135461, h8, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h9 : x < 268811
  · exact ⟨268811, h9, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h10 : x < 536771
  · exact ⟨536771, h10, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h11 : x < 1068701
  · exact ⟨1068701, h11, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h12 : x < 2136131
  · exact ⟨2136131, h12, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  by_cases h13 : x < 4265711
  · exact ⟨4265711, h13, by omega, by simp only [IsPrimeQuadruplet, Nat.prime_def_minFac]; decide +kernel⟩
  omega

private theorem lower (n : ℕ) (hn : 200 < n) : A007530 n = 0 ∨ 821 ≤ A007530 n := by
  unfold A007530
  by_cases hz : Nat.nth IsPrimeQuadruplet (n-1) = 0
  · exact Or.inl hz
  have valid (hf : (Set.ofPred IsPrimeQuadruplet).Finite) : n-1 < hf.toFinset.card :=
    lt_of_not_ge fun he => hz (Nat.nth_of_card_le hf he)
  have h := Nat.nth_count (show IsPrimeQuadruplet 821 by norm_num [IsPrimeQuadruplet])
  have e : Nat.count IsPrimeQuadruplet 821 ≤ 171 := by
    rw [Nat.count_eq_card_filter_range]
    let T := (range 165).image fun i => 5*i+1
    have sub : (range 821).filter IsPrimeQuadruplet ⊆ range 6 ∪ T := by
      intro q hq
      obtain ⟨hq,hp⟩ := mem_filter.mp hq
      rw [mem_range] at hq
      by_cases hv : q < 6
      · exact mem_union_left _ (mem_range.mpr hv)
      have cop (m : ℕ) (hm : m.Prime) (hl : 5 < m) : m%5 ≠ 0 :=
        fun e => (hm.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero e)).elim (by omega) (by omega)
      have a := cop q hp.1 (by omega)
      have b := cop _ hp.2.1 (by omega)
      have c := cop _ hp.2.2.1 (by omega)
      have d := cop _ hp.2.2.2 (by omega)
      rw [Nat.add_mod] at b c d
      have t : q%5 = 1 := by
        have ht := Nat.mod_lt q (by decide : 0 < 5)
        interval_cases q%5 <;> first | rfl | (norm_num at a; done) | (norm_num at b; done) | (norm_num at c; done) | (norm_num at d; done)
      exact mem_union_right _ (mem_image.mpr ⟨q/5,mem_range.mpr (by omega),by omega⟩)
    have hc : T.card ≤ 165 := card_image_le.trans (le_of_eq (card_range _))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_range]; omega))
  exact Or.inr (h.ge.trans (Nat.nth_le_nth' (by omega) valid))

/-- Three prime translates with the last translate rough. -/
def H1 : Prop := ∀ x : ℕ, 4194304 ≤ x →
  10*x ≤ (pool x).card * (Nat.log 2 x)^4

/-- An upper estimate for triple counts in the progressions q = -8 mod d. -/
def H2 : Prop := ∀ x : ℕ, 4194304 ≤ x →
  (∑ d ∈ factors x, (losses x d).card) * (Nat.log 2 x)^4 < 10*x

theorem main : H1 → H2 → OMA.R_oeis_a401787_R1.H2 := by
  intro h1 h2 n hn
  have hf : {q : ℕ | A007530 n + 8 < q ∧ q < 2 * (A007530 n + 8) ∧ IsPrimeQuadruplet q}.Finite :=
    (Set.finite_Iio (2 * (A007530 n + 8))).subset fun _ h => h.2.1
  unfold a
  apply (Set.ncard_pos hf).mpr
  rcases lower n hn with hz|hl
  · change ∃ q, A007530 n+8 < q ∧ q < 2*(A007530 n+8) ∧ IsPrimeQuadruplet q
    rw [hz]
    exact ⟨11, by decide, by decide, by unfold IsPrimeQuadruplet; decide⟩
  let x := A007530 n + 8
  change ∃ q, x < q ∧ q < 2*x ∧ IsPrimeQuadruplet q
  by_cases hx : x < 4194304
  · exact bridge x (by omega) hx
  have ha := h1 x (by omega)
  have hb := h2 x (by omega)
  have hex : ∃ q ∈ pool x, (q+8).Prime := by
    by_contra h
    exact (not_lt_of_ge (ha.trans (Nat.mul_le_mul_right _ (cover x h)))) hb
  obtain ⟨q,hq,h4⟩ := hex
  obtain ⟨hi,hp,h2',h3,_⟩ := mem_filter.mp hq
  exact ⟨q,(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2,hp,h2',h3,h4⟩

end
end OMA.R_oeis_a401787_R1_H2_R1

