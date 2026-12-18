import OMAReductions.R_oeis_a031932_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a031932_R1_H1_R1
open Finset OMA.S_oeis_a031932
open scoped Classical
noncomputable section

-- The progression 113 mod 2310 covers every interior translate.
-- On [t^5, 2*t^5), sieving through (6*t)^2 leaves only primes or
-- products of two primes once t is sufficiently large.

private theorem factor_pair {n t : ℕ} (hn : 1 < n) (upper : n ≤ t^6)
    (sift : t^2 < n.minFac) (hc : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ t^2 < p ∧ t^2 < q ∧ n = p*q := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  have hq₂ : 2 ≤ q := by
    by_contra! h
    interval_cases q
    · simp at hq
      omega
    · rw [mul_one] at hq
      exact hc (hq.symm ▸ hp)
  have hd : q ∣ n := ⟨n.minFac, hq.trans (mul_comm _ _)⟩
  refine ⟨n.minFac, q, hp, ?_, sift, lt_of_lt_of_le sift (Nat.minFac_le_of_dvd hq₂ hd), hq⟩
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) h
  have hmq : t^2 < q.minFac := lt_of_lt_of_le sift
    (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd q) hd))
  have lt : t^6 < n := calc
    t^6 = t^2 * (t^2)^2 := by ring
    _ < n.minFac * q.minFac^2 := Nat.mul_lt_mul_of_lt_of_lt sift (Nat.pow_lt_pow_left hmq (by decide))
    _ ≤ n.minFac * q := Nat.mul_le_mul_left _ hs
    _ = n := hq.symm
  exact lt.not_ge upper

private theorem consecutive (k : ℕ) (ha : (2310*k + 113).Prime)
    (hb : (2310*k + 127).Prime) : IsTerm (2310*k + 113) := by
  refine ⟨ha, hb, ?_⟩
  intro q lo hi hq
  have bad (d : ℕ) (hd : 2 ≤ d) (small : d < q) (div : d ∣ q) : False :=
    small.ne ((Nat.dvd_prime_two_le hq hd).mp div)
  have hlo : 114 ≤ q - 2310*k := by omega
  have hhi : q - 2310*k ≤ 126 := by omega
  generalize hz : q - 2310*k = z at hlo hhi
  interval_cases z
  · exact bad 2 (by decide) (by omega) (by omega)
  · exact bad 5 (by decide) (by omega) (by omega)
  · exact bad 2 (by decide) (by omega) (by omega)
  · exact bad 3 (by decide) (by omega) (by omega)
  · exact bad 2 (by decide) (by omega) (by omega)
  · exact bad 7 (by decide) (by omega) (by omega)
  · exact bad 2 (by decide) (by omega) (by omega)
  · exact bad 11 (by decide) (by omega) (by omega)
  · exact bad 2 (by decide) (by omega) (by omega)
  · exact bad 3 (by decide) (by omega) (by omega)
  · exact bad 2 (by decide) (by omega) (by omega)
  · exact bad 5 (by decide) (by omega) (by omega)
  · exact bad 2 (by decide) (by omega) (by omega)

/-- Lower bound for two linear forms sifted only up to (6*t)^2. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let N := t^5
    let L := Nat.log 2 (4620 * N + 127)
    let S := (Ico N (2*N)).filter fun k =>
      (6*t)^2 < (2310*k + 113).minFac ∧ (6*t)^2 < (2310*k + 127).minFac
    72 * N ≤ L^2 * S.card

/-- Left-hand semiprime exceptions with sifted right neighbour. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let N := t^5
    let L := Nat.log 2 (4620 * N + 127)
    let S := (Ico N (2*N)).filter fun k =>
      (6*t)^2 < (2310*k + 113).minFac ∧ (6*t)^2 < (2310*k + 127).minFac
    let E := S.filter fun k => ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ (6*t)^2 < p ∧ (6*t)^2 < q ∧ 2310*k + 113 = p*q
    L^2 * E.card ≤ 32 * N

/-- Right-hand semiprime exceptions with sifted left neighbour. -/
def H3 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let N := t^5
    let L := Nat.log 2 (4620 * N + 127)
    let S := (Ico N (2*N)).filter fun k =>
      (6*t)^2 < (2310*k + 113).minFac ∧ (6*t)^2 < (2310*k + 127).minFac
    let E := S.filter fun k => ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ (6*t)^2 < p ∧ (6*t)^2 < q ∧ 2310*k + 127 = p*q
    L^2 * E.card ≤ 32 * N

theorem main : H1 → H2 → H3 → OMA.R_oeis_a031932_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  apply Set.infinite_of_forall_exists_gt
  intro m
  let t := A + B + C + m + 5000
  have ht : 5000 ≤ t := by unfold t; omega
  let N := t^5
  let L := Nat.log 2 (4620 * N + 127)
  have tn : t ≤ N := Nat.le_self_pow (by decide) _
  have bound : 4620 * N + 127 ≤ (6*t)^6 := by
    rw [show (6*t)^6 = 46656 * (N*t) by unfold N; ring]
    have := Nat.mul_le_mul_left N ht
    omega
  let S := (Ico N (2*N)).filter fun k =>
    (6*t)^2 < (2310*k + 113).minFac ∧ (6*t)^2 < (2310*k + 127).minFac
  let E := S.filter fun k => ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ (6*t)^2 < p ∧ (6*t)^2 < q ∧ 2310*k + 113 = p*q
  let F := S.filter fun k => ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ (6*t)^2 < p ∧ (6*t)^2 < q ∧ 2310*k + 127 = p*q
  have lower : 72 * N ≤ L^2 * S.card := hA t (by unfold t; omega)
  have left : L^2 * E.card ≤ 32 * N := hB t (by unfold t; omega)
  have right : L^2 * F.card ≤ 32 * N := hC t (by unfold t; omega)
  by_contra! none
  have sub : S ⊆ E ∪ F := by
    intro k hk
    obtain ⟨hr, hl, hu⟩ := mem_filter.mp hk
    obtain ⟨lk, uk⟩ := mem_Ico.mp hr
    by_cases ha : (2310*k + 113).Prime
    · by_cases hb : (2310*k + 127).Prime
      · have hm : m < 2310*k + 113 := by unfold t at tn; omega
        exact False.elim (hm.not_ge (none _ (consecutive k ha hb)))
      · exact mem_union_right _ (mem_filter.mpr ⟨hk, factor_pair (by omega) (by omega) hu hb⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk, factor_pair (by omega) (by omega) hl ha⟩)
  have hc := Nat.mul_le_mul_left (L^2) ((card_le_card sub).trans (card_union_le E F))
  rw [mul_add] at hc
  omega

end
end OMA.R_oeis_a031932_R1_H1_R1
