import OMAReductions.R_oeis_a357614_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a357614_R1_H3_R1
open Finset OMA.S_oeis_a357614
open scoped Classical
noncomputable section

-- Compare @tibbar213's approach via control residues (LTS note 2923768).
-- Here the witnesses are obtained from the range on prime-power rays.
/-- Every prime is represented. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ i ≥ 1, a i = p

/-- Closure under a single step up an already occupied prime-power ray. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → 0 < r → (∃ i ≥ 1, a i = p^r) → ∃ j ≥ 1, a j = p^(r+1)

lemma necessary (hs : OMA.R_oeis_a357614_R1.H3) : H1 ∧ H2 := by
  constructor
  · intro p hp
    exact hs (show p ∈ {m : ℕ | 1 ≤ m} from hp.pos)
  · intro p r hp _ _
    exact hs (show p^(r+1) ∈ {m : ℕ | 1 ≤ m} from pow_pos hp.pos (r+1))

lemma at_step (n : ℕ) :
    a (n+2) = OMA.S_oeis_a357614.next (terms n)
      ((terms n).headD 0 + Nat.nth Nat.Prime n) := by
  simp [a, terms]

lemma seen {x : ℕ} (n : ℕ) (hx : x ∈ terms n) : ∃ i ≥ 1, a i = x := by
  induction n with
  | zero =>
    simp only [terms, List.mem_singleton] at hx
    exact ⟨1, le_rfl, by rw [hx]; simp [a, terms]⟩
  | succ n ih =>
    rw [terms] at hx
    rcases List.mem_cons.mp hx with he | ho
    · exact ⟨n+2, by omega, (at_step n).trans he.symm⟩
    · exact ih ho

lemma powers (h : H1) (c : H2) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ i ≥ 1, a i = p^(r+1) := by
  induction r with
  | zero => simpa using h p hp
  | succ r ih => exact c p (r+1) hp (by omega) ih

-- An occupied p-power beyond both m and the finite initial segment through m
-- forces a control divisible by p at a stage where the control cannot equal m.
lemma force_multiple {p m r n : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m)
    (hn : m < n+2) (hl : m < p^r) (he : a (n+2) = p^r) :
    ∃ i ≥ 1, a i = m := by
  let j := (terms n).headD 0 + Nat.nth Nat.Prime n
  let S := {k : ℕ | 0 < k ∧ k ∉ terms n ∧ k ≠ j ∧ 1 < Nat.gcd k j}
  have hs : sInf S = p^r := (at_step n).symm.trans he
  have hnS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hs
    omega
  have hv : p^r ∈ S := hs ▸ Nat.sInf_mem hnS
  have hdiv : p ∣ j := by
    by_contra h
    have hc : Nat.gcd (p^r) j = 1 := (hp.coprime_iff_not_dvd.mpr h).pow_left r
    exact (ne_of_gt hv.2.2.2) hc
  have hj : n + 2 ≤ j := (Nat.add_two_le_nth_prime n).trans (Nat.le_add_left _ _)
  have hg := hp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left j hm) (Nat.dvd_gcd hd hdiv))
  apply seen n
  by_contra hu
  have hle := Nat.sInf_le (show m ∈ S from ⟨hm, hu, by omega, hg⟩)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a357614_R1.H3 := by
  intro h c m hm
  change 1 ≤ m at hm
  by_cases he : m = 1
  · exact ⟨1, Nat.le_refl 1, by simp [he, a, terms]⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
  let M := (range (m+1)).sup a
  let r := M + m + 1
  have hr : r < p^r := Nat.lt_pow_self hp.one_lt
  obtain ⟨i, hi, hx⟩ := powers h c hp (M + m)
  change a i = p^r at hx
  have hmi : m < i := by
    by_contra! hi'
    have hle : a i ≤ M := le_sup (f := a) (mem_range.mpr (by omega : i < m + 1))
    unfold r at *
    omega
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  exact force_multiple hp hm hd hmi ((show m < r by unfold r; omega).trans hr) hx

end
end OMA.R_oeis_a357614_R1_H3_R1
