import OMAReductions.R_oeis_a337136_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a337136_R2_H1_R1
open Finset OMA.S_oeis_a337136
open scoped Classical
noncomputable section

/- The second budget counts *all* recycled prime sums, regardless
   of the parity of the final summand. -/
def H1 : Prop :=
  ∀ a, IsA337136 a → ∀ B : ℕ, ∃ n ≥ B,
    2 * Nat.primeCounting n ≤ 5 * ((range n).filter fun k =>
       (a (k+1) + a (k+2)).Prime ∧ Odd (a (k+2))).card

def H2 : Prop :=
  ∀ a, IsA337136 a → ∃ B : ℕ, ∀ n ≥ B,
    3 * ((range n).filter fun k =>
       (a (k+1) + a (k+2)).Prime ∧
         ∃ i ∈ Ico 1 (k+3), a i = (a (k+1) + a (k+2))).card ≤ Nat.primeCounting n

lemma include_filter {t : Finset ℕ} {p : ℕ → Prop} {dc : DecidablePred p} {v : ℕ}
    (hv : v ∈ t) (hp : p v) : v ∈ @Finset.filter ℕ p dc t := by
  letI : DecidablePred p := dc
  exact Finset.mem_filter.mpr ⟨hv,hp⟩

lemma forced {a : ℕ → ℕ} (ha : IsA337136 a) (k : ℕ)
    (hp : (a (k+1) + a (k+2)).Prime) (odd : Odd (a (k+2)))
    (fresh : ∀ i ∈ Ico 1 (k+3), a i ≠ (a (k+1) + a (k+2))) :
    2 ∣ a (k+2) + a (k+3) := by
  let p := a (k+1) + a (k+2)
  have step := ha.2.2 (k+3) (by omega)
  rw [show k+3-2 = k+1 by omega, show k+3-1 = k+2 by omega] at step
  have upper : a (k+3) ≤ p := step.2
    ⟨hp.pos, fresh, by change Nat.gcd p p ≠ 1; rw [Nat.gcd_self]; exact hp.ne_one⟩
  have gd : p ∣ a (k+3) := by
    have d := Nat.gcd_dvd_right (a (k+3)) p
    have eq := ((Nat.dvd_prime hp).mp d).resolve_left step.1.2.2
    have h := Nat.gcd_dvd_left (a (k+3)) p
    rw [eq] at h
    exact h
  have eq := Nat.le_antisymm upper (Nat.le_of_dvd step.1.1 gd)
  rw [eq]
  have pos (i : ℕ) (hi : 1 ≤ i) : 1 ≤ a i := by
    by_cases h1 : i = 1
    · rw [h1,ha.1]
    by_cases h2 : i = 2
    · rw [h2,ha.2.1]; omega
    exact (ha.2.2 i (by omega)).1.1
  have ne : p ≠ 2 := by
    dsimp [p]
    have p1 := pos (k+1) (by omega)
    have p2 := pos (k+2) (by omega)
    have b : a (k+2) ≠ 1 := by
      by_cases z : k = 0
      · subst k; exact ha.2.1.trans_ne (by decide)
      have q := (ha.2.2 (k+2) (by omega)).1.2.1 1 (mem_Ico.mpr ⟨le_rfl,by omega⟩)
      rw [ha.1] at q
      exact Ne.symm q
    omega
  exact even_iff_two_dvd.mp (odd.add_odd (hp.odd_of_ne_two ne))

theorem main : H1 → H2 → OMA.R_oeis_a337136_R2.H1 := by
  intro many few a ha N
  obtain ⟨B,hB⟩ := few a ha
  obtain ⟨C,hC⟩ := Filter.eventually_atTop.1
    (Nat.tendsto_primeCounting.eventually (Filter.eventually_ge_atTop (15*N+1)))
  obtain ⟨n,hn,lo⟩ := many a ha (B+C)
  have hi := hB n (by omega)
  have big : 15*N+1 ≤ Nat.primeCounting n := hC n (by omega)
  let U := ((range n).filter fun k =>
       (a (k+1) + a (k+2)).Prime ∧ Odd (a (k+2)))
  let V := ((range n).filter fun k =>
       (a (k+1) + a (k+2)).Prime ∧
         ∃ i ∈ Ico 1 (k+3), a i = (a (k+1) + a (k+2)))
  have hu : 2 * Nat.primeCounting n ≤ 5 * U.card := lo
  have hv : 3 * V.card ≤ Nat.primeCounting n := hi
  have outside : ¬ U ⊆ V ∪ range N := by
    intro sub
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at h
    omega
  obtain ⟨k,hk,hout⟩ := Finset.not_subset.mp outside
  obtain ⟨kn,hp,odd⟩ := mem_filter.mp hk
  have late : N ≤ k := by
    by_contra! lt
    exact hout (mem_union_right _ (mem_range.mpr lt))
  have fresh : ∀ i ∈ Ico 1 (k+3), a i ≠ (a (k+1) + a (k+2)) := by
    intro i hi eq
    apply hout
    apply mem_union_left
    unfold V
    exact include_filter kn ⟨hp,i,hi,eq⟩
  exact ⟨k+4,by omega,by omega,forced ha k hp odd fresh⟩

end
end OMA.R_oeis_a337136_R2_H1_R1
