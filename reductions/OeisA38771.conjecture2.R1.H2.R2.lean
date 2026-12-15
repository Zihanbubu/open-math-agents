import OMAReductions.R_OeisA38771_conjecture2_R1

-- Reduction OeisA38771.conjecture2.R1.H2.R2 of step OeisA38771.conjecture2.R1.H2
-- Credit: @Zihanbubu

/-!
Replace the estimate for simultaneous primality of a shift and
its translate by a one-sided sixth moment over the allowed residues.
At height Q (the primorial), use a window of order p^(5/2), where p
is the next prime. A missing allowed class would exhaust the moment
budget by itself. In particular the zero shift class supplies a composite.

The last minimality step uses the rough-shift argument of the merged
R1.H2.R1 (PR #120209, board #501192), not its counting hypotheses.
-/
namespace OMA.R_OeisA38771_conjecture2_R1_H2_R2
open Finset

def H1 : Prop := ∀ n : ℕ, 133 < n →
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  4*p*Nat.sqrt p <
    ((Ico (p^2) (6*Nat.sqrt p*p^2)).filter fun c => (Q+c).Prime).card

def H2 : Prop := ∀ n : ℕ, 133 < n →
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let S := (Ico (p^2) (6*Nat.sqrt p*p^2)).filter fun c => (Q+c).Prime
  (∑ r ∈ (range p).filter (fun r => ¬ p ∣ Q+r),
    (S.card - (p-1)*(S.filter (fun c => c%p = r)).card)^6) ≤ (4*p*Nat.sqrt p)^6

theorem cover {p Q B : ℕ} {S : Finset ℕ} (h : B < S.card)
    (mom : (∑ r ∈ (range p).filter (fun r => ¬ p ∣ Q+r),
      (S.card - (p-1)*(S.filter (fun c => c%p = r)).card)^6) ≤ B^6)
    {r : ℕ} (hr : r < p) (ha : ¬ p ∣ Q+r) : ∃ c ∈ S, c%p = r := by
  have hi := (single_le_sum (f := fun s => (S.card - (p-1)*
      (S.filter (fun c => c%p = s)).card)^6) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_range.mpr hr,ha⟩)).trans mom
  by_contra! bad
  have hzero : S.filter (fun c => c%p = r) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun c hc => (bad c (mem_filter.mp hc).1) (mem_filter.mp hc).2
  simp only [hzero,card_empty,mul_zero, Nat.sub_zero] at hi
  exact (Nat.pow_lt_pow_left h (by decide : 6 ≠ 0)).not_ge hi

theorem least_shift {n c : ℕ}
    (hc : 1 < c) (hnc : ¬c.Prime) (hbound : c < (Nat.nth Nat.Prime n)^3)
    (h : ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime) :
    (OeisA38771.a n).IsSemiprime := by
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let p := Nat.nth Nat.Prime n
  let D : Set ℕ := {s | (1 < s ∧ ¬ s.Prime) ∧ (Q+s).Prime}
  have w : c ∈ D := ⟨⟨hc,hnc⟩,h⟩
  let d := sInf D
  have e : d ∈ D := Nat.sInf_mem ⟨c,w⟩
  obtain ⟨⟨hd,hnd⟩,hprime⟩ := e
  have hsmall : d < p^3 := lt_of_le_of_lt (Nat.sInf_le w) hbound
  have rough (b : ℕ) (hb : b.Prime) (hbd : b ∣ d) : p ≤ b := by
    by_contra! hlt
    obtain ⟨i,he⟩ := Nat.subset_range_nth (p := Nat.Prime) hb
    have hi : i < n := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (he.symm ▸ hlt)
    have hbq : b ∣ Q := he ▸ dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.mpr hi)
    have hq : 0 < Q := prod_pos fun i _ => (Nat.prime_nth_prime i).pos
    have hle := Nat.le_of_dvd hq hbq
    have heq := (Nat.dvd_prime hprime).mp (dvd_add hbq hbd)
    have := hb.one_lt
    omega
  have hp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hr := rough _ hp (Nat.minFac_dvd d)
  obtain ⟨b,he⟩ := Nat.minFac_dvd d
  have hbp : b.Prime := by
    have hb : 1 < b := by
      by_contra! hz
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with hz|hz
      · simp [hz] at he
        omega
      · rw [hz,mul_one] at he
        exact hnd (he.symm ▸ hp)
    by_contra bad
    have hh : b ∣ d := he ▸ dvd_mul_left _ _
    have hmin := rough b.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd b).trans hh)
    have he2 := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega : 0 < b) bad)
    have := Nat.mul_le_mul hr he2
    rw [← he, show p * p^2 = p^3 by ring] at this
    omega
  change d.IsSemiprime
  exact he ▸ hp.mul_isAlmostPrime_two hbp

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture2_R1.H2 := by
  intro supply estimate n hn
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime _
  have hbig : n + 2 ≤ p := Nat.add_two_le_nth_prime _
  have hallow : ¬ p ∣ Q+0 := by
    rw [add_zero]
    intro hd
    obtain ⟨j,hj,h⟩ := (hp.prime.dvd_finsetProd_iff (Nat.nth Nat.Prime)).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime j)).mp h
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hj)).ne he.symm
  obtain ⟨c,h,hc⟩ := cover (supply n hn) (estimate n hn) hp.pos hallow
  obtain ⟨hi,ht⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  change p^2 ≤ c at ha
  change c < 6*Nat.sqrt p*p^2 at hb
  have hlt : p < c := by nlinarith
  have hnc : ¬ c.Prime := by
    intro hpc
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hpc).mp (Nat.dvd_of_mod_eq_zero hc))
  have hs : 6 * Nat.sqrt p ≤ p := by nlinarith [Nat.sqrt_le p]
  apply least_shift (by omega : 1 < c) hnc _ ht
  exact hb.trans_le ((Nat.mul_le_mul_right (p^2) hs).trans_eq (by change p*p^2 = p^3; ring))


end OMA.R_OeisA38771_conjecture2_R1_H2_R2
