import OMAReductions.R_oeis_a164901_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a164901_R1_H2_R1
open OMA.S_oeis_a164901

open OMA.R_oeis_a164901_R1
open Finset

/-- Lower prime mass on the two forced progressions, omitting residue zero. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 29 ≤ p →
    let k := (p + 4 * (Nat.log 2 p + 1) - 1) / (4 * (Nat.log 2 p + 1))
    let c := fun i : ℕ => ((Finset.range (p^2)).filter fun r =>
      r.Prime ∧ (r % 15 = 7 ∨ r % 15 = 14) ∧ r % p = i).card
    let s := Finset.Icc 1 (p - 1)
    3 * (p * k) < 5 * ∑ i ∈ s, c i

/-- At most one sixth of the mass is lost by capping the multiplicities. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 29 ≤ p →
    let k := (p + 4 * (Nat.log 2 p + 1) - 1) / (4 * (Nat.log 2 p + 1))
    let c := fun i : ℕ => ((Finset.range (p^2)).filter fun r =>
      r.Prime ∧ (r % 15 = 7 ∨ r % 15 = 14) ∧ r % p = i).card
    let s := Finset.Icc 1 (p - 1)
    6 * (∑ i ∈ s, (c i - k)) ≤ ∑ i ∈ s, c i

theorem hit {a : ℕ → ℕ} (ha : IsA164901 a) {n p r t : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hd : p ∣ a n)
    (hr : IsTerm a r) (ht : IsTerm a t) (hne : r ≠ t)
    (hrn : r < a n) (htn : t < a n) (hs : p ∣ r + t) : False := by
  obtain ⟨i,hi,rfl⟩ := hr
  obtain ⟨j,hj,rfl⟩ := ht
  have hc : Nat.Coprime (a n) (a i + a j) := by
    rcases lt_trichotomy i j with h|h|h
    · exact cop ha hn hi h (lt_of_not_ge fun e => htn.not_ge (le_of_idx_le ha (by omega) e))
    · exact (hne (congrArg a h)).elim
    · rw [add_comm]
      exact cop ha hn hj h (lt_of_not_ge fun e => hrn.not_ge (le_of_idx_le ha (by omega) e))
  exact (hp.dvd_iff_not_coprime.mp hs) (Nat.Coprime.coprime_dvd_left hd hc)

theorem noFive {a : ℕ → ℕ} (ha : IsA164901 a) (n : ℕ) (hn : 1 ≤ n) : ¬5 ∣ a n := by
  intro h
  have h3 := a_three ha
  by_cases h4 : n ≤ 3
  · have := le_of_idx_le ha hn h4
    have := ge_self ha n hn
    omega
  exact hit ha (by omega) (by norm_num : Nat.Prime 5) h ⟨1,by decide,ha.1⟩
    ⟨3,by decide,h3⟩ (by decide) (by have := lt_of_idx_lt ha (i := 3) (j := n) (by decide) (by omega); omega)
    (by simpa [h3] using lt_of_idx_lt ha (i := 3) (j := n) (by decide) (by omega)) (by decide)

theorem forced {a : ℕ → ℕ} (ha : IsA164901 a) {r : ℕ} (hr : r.Prime)
    (hm : r % 15 = 7 ∨ r % 15 = 14) : IsTerm a r := by
  by_cases h : r = 7
  · subst r
    exact ⟨4,by decide,a_four ha⟩
  by_contra ht
  rcases absent_prime ha r hr (by omega) ht with ⟨n,hn,he⟩ | ⟨n,hn,he⟩ <;>
    have := not_three_dvd ha n hn <;> have := noFive ha n hn <;> omega

theorem large {a : ℕ → ℕ} (ha : IsA164901 a) {n p : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hd : p ∣ a n) (hsq : p^2 ≤ a n)
    (hp29 : 29 ≤ p) (hl : H1) (hu : H2) : False := by
  let k := (p + 4 * (Nat.log 2 p + 1) - 1) / (4 * (Nat.log 2 p + 1))
  let F := fun i : ℕ => (range (p^2)).filter fun r =>
      r.Prime ∧ (r % 15 = 7 ∨ r % 15 = 14) ∧ r % p = i
  let c := fun i => (F i).card
  let s := Icc 1 (p-1)
  have hlo : 3 * (p*k) < 5 * ∑ i ∈ s, c i := hl p hp hp29
  have hup : 6 * (∑ i ∈ s, (c i - k)) ≤ ∑ i ∈ s, c i := hu p hp hp29
  let g := fun i => min (c i) k
  have flip : (∑ i ∈ s, g (p-i)) = ∑ i ∈ s, g i := by
    have reflmem : ∀ i ∈ s, p-i ∈ s := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have twice : ∀ i ∈ s, p-(p-i) = i := by
      intro i hi
      have := (mem_Icc.mp hi).2
      exact Nat.sub_sub_self (by omega)
    exact sum_bij' (fun i _ => p-i) (fun i _ => p-i) reflmem reflmem twice twice (fun i _ => rfl)
  have cap : ∀ i ∈ s, g i + g (p-i) ≤ k := by
    intro i hi
    by_contra! h
    have hr : 0 < (F i).card := by change 0 < c i; unfold g at h; omega
    have ht : 0 < (F (p-i)).card := by change 0 < c (p-i); unfold g at h; omega
    obtain ⟨r,hr⟩ := card_pos.mp hr
    obtain ⟨t,ht⟩ := card_pos.mp ht
    obtain ⟨hr,hrp,hrm,he⟩ := mem_filter.mp hr
    obtain ⟨ht,htp,htm,hf⟩ := mem_filter.mp ht
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    have hodd := hp.eq_two_or_odd
    have hn2 : ¬2 ∣ p := by rcases hodd with h'|h' <;> omega
    refine hit ha hn hp hd (forced ha hrp hrm) (forced ha htp htm) ?_
      ((mem_range.mp hr).trans_le hsq) ((mem_range.mp ht).trans_le hsq) ?_
    · intro e
      rw [e] at he
      omega
    · apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, he, hf, Nat.add_sub_of_le (by omega : i ≤ p), Nat.mod_self]
  have bound := sum_le_sum cap
  rw [sum_add_distrib,flip,sum_const,smul_eq_mul] at bound
  have hcard : s.card ≤ p := by simp only [s,Nat.card_Icc]; omega
  have ident : (∑ i ∈ s, c i) = (∑ i ∈ s, g i) + ∑ i ∈ s, (c i - k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold g; omega
  have := Nat.mul_le_mul_right k hcard
  omega

theorem main : H1 → H2 → OMA.R_oeis_a164901_R1.H2 := by
  intro hl hu a ha t ht hne h4
  obtain ⟨n,hn,rfl⟩ := ht
  by_contra h
  have hpos := ge_self ha n hn
  have hn3 : 3 ≤ n := by
    by_contra! hn3
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · exact hne ha.1
    · rw [ha.2.1] at h
      exact h Nat.prime_two
  let p := (a n).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hd : p ∣ a n := Nat.minFac_dvd _
  have hs : p^2 ≤ a n := Nat.minFac_sq_le_self (by omega) h
  by_cases hbig : 29 ≤ p
  · exact large ha hn3 hp hd hs hbig hl hu
  have h1 : IsTerm a 1 := ⟨1,by decide,ha.1⟩
  have h2 : IsTerm a 2 := ⟨2,by decide,ha.2.1⟩
  have hfour : IsTerm a 4 := ⟨3,by decide,a_three ha⟩
  have h7 : IsTerm a 7 := ⟨4,by decide,a_four ha⟩
  have h13 : IsTerm a 13 := by
    by_contra h13
    rcases absent_prime ha 13 (by norm_num) (by decide) h13 with ⟨j,hj,hj'⟩|⟨j,hj,hj'⟩
    · have hj3 : 3 ≤ j := by
        by_contra! hj3
        have := le_of_idx_le ha hj (by omega : j ≤ 2)
        have := ha.2.1
        omega
      exact hit ha hj3 (by norm_num : Nat.Prime 11) (by omega) hfour h7 (by decide)
        (by omega) (by omega) (by decide)
    · exact not_three_dvd ha j hj (by omega)
  have hp2 := hp.two_le
  have hp28 : p ≤ 28 := by omega
  have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    clear_value p
    interval_cases p <;> first | omega | norm_num at hp
  rcases cases with e | e | e | e | e | e | e | e | e <;> rw [e] at hd hs
  · have := even_term ha n hn hd
    rcases this with e'|e' <;> rw [e'] at h4 <;> norm_num at h4
  · exact not_three_dvd ha n hn hd
  · exact noFive ha n hn hd
  · norm_num at hs
    exact hit ha hn3 (by norm_num : Nat.Prime 7) hd h1 h13
      (by decide) (by omega) (by omega) (by decide)
  · norm_num at hs
    exact hit ha hn3 (by norm_num : Nat.Prime 11) hd hfour h7
      (by decide) (by omega) (by omega) (by decide)
  · norm_num at hs
    exact hit ha hn3 (by norm_num : Nat.Prime 13) hd h2 (forced ha (by norm_num : Nat.Prime 37) (by decide))
      (by decide) (by omega) (by omega) (by decide)
  · norm_num at hs
    exact hit ha hn3 (by norm_num : Nat.Prime 17) hd h1 (forced ha (by norm_num : Nat.Prime 67) (by decide))
      (by decide) (by omega) (by omega) (by decide)
  · norm_num at hs
    exact hit ha hn3 (by norm_num : Nat.Prime 19) hd h1 (forced ha (by norm_num : Nat.Prime 37) (by decide))
      (by decide) (by omega) (by omega) (by decide)
  · norm_num at hs
    exact hit ha hn3 (by norm_num : Nat.Prime 23) hd h1 (forced ha (by norm_num : Nat.Prime 367) (by decide))
      (by decide) (by omega) (by omega) (by decide)

end OMA.R_oeis_a164901_R1_H2_R1

