import OMAReductions.R_oeis_a157182_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a157182_R1_H1_R1
open Finset OMA.S_oeis_a157182
open scoped Classical
noncomputable section

/-- Pure traversal geometry. Positions are fresh and both existing
predecessors have already been visited. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ i < n, pos i ≠ pos n) ∧
    (0 < (pos n).1 → ∃ i < n, pos i = ((pos n).1 - 1, (pos n).2)) ∧
    (0 < (pos n).2 → ∃ i < n, pos i = ((pos n).1, (pos n).2 - 1))

/-- The prime-pair conjecture for even offsets. Consecutiveness is
not needed. At offset zero this just says that primes are unbounded. -/
def H2 : Prop :=
  ∀ d b : ℕ, d % 2 = 0 → ∃ p : ℕ, b < p ∧ p.Prime ∧ (p + d).Prime

lemma shifts_le (h : H2) (x y b : ℕ) (le : x ≤ y) (par : x % 2 = y % 2) :
    ∃ m : ℕ, b < m ∧ (x + m).Prime ∧ (y + m).Prime := by
  obtain ⟨p, hp, h₁, h₂⟩ := h (y - x) (b + x) (by omega)
  refine ⟨p - x, by omega, ?_, ?_⟩
  · rwa [show x + (p - x) = p by omega]
  · rwa [show y + (p - x) = p + (y - x) by omega]

lemma shifts (h : H2) (x y b : ℕ) (par : x % 2 = y % 2) :
    ∃ m : ℕ, b < m ∧ (x + m).Prime ∧ (y + m).Prime := by
  rcases le_total x y with hxy | hyx
  · exact shifts_le h x y b hxy par
  obtain ⟨m, hm, h₁, h₂⟩ := shifts_le h y x b hyx par.symm
  exact ⟨m, hm, h₂, h₁⟩

lemma old_cell (h : H1) {i n : ℕ} (hi : i < n) : grid n (pos i) = a i := by
  change i + 1 ≤ n at hi
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n ihn ih =>
    rw [grid, Function.update_of_ne ((h n).1 i ihn)]
    exact ih

lemma bounded (n : ℕ) : ∃ b : ℕ, ∀ q, grid n q ≤ b := by
  induction n with
  | zero => exact ⟨0, fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (a n), fun q => ?_⟩
    by_cases e : q = pos n
    · subst q; exact le_max_right _ _
    · rw [grid, Function.update_of_ne e]
      exact le_trans (hb q) (le_max_left _ _)

lemma opposite {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hp : (x + y).Prime) : (x + y) % 2 = 1 := by
  rcases hp.eq_two_or_odd with he | ho
  · omega
  · exact ho

/-- No guess about the first entry is needed: transport its parity. -/
lemma invariant (geo : H1) (pp : H2) (n : ℕ) :
    0 < a n ∧ (∀ q, grid n q ≠ a n) ∧
      a n % 2 = (a 0 + (pos n).1 + (pos n).2) % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let r := (pos n).1
    let c := (pos n).2
    let x := grid n (r - 1, c)
    let y := grid n (r, c - 1)
    have up : 0 < r → 0 < x ∧ x % 2 = (a 0 + (r - 1) + c) % 2 := by
      intro hr
      obtain ⟨i, hi, ei⟩ := (geo n).2.1 hr
      change pos i = (r - 1, c) at ei
      have e : x = a i := by unfold x; rw [← ei, old_cell geo hi]
      rw [e, (ih i hi).2.2, ei]
      exact ⟨(ih i hi).1, rfl⟩
    have leftward : 0 < c → 0 < y ∧ y % 2 = (a 0 + r + (c - 1)) % 2 := by
      intro hc
      obtain ⟨i, hi, ei⟩ := (geo n).2.2 hc
      change pos i = (r, c - 1) at ei
      have e : y = a i := by unfold y; rw [← ei, old_cell geo hi]
      rw [e, (ih i hi).2.2, ei]
      exact ⟨(ih i hi).1, rfl⟩
    let S := {m : ℕ | 0 < m ∧ (∀ q, grid n q ≠ m) ∧
      (0 < r → (x + m).Prime) ∧ (0 < c → (y + m).Prime)}
    obtain ⟨b, hb⟩ := bounded n
    have en : S.Nonempty := by
      have par : (if 0 < r then x else y) % 2 = (if 0 < c then y else x) % 2 := by
        split <;> split
        · have hu := up (by assumption)
          have hv := leftward (by assumption)
          omega
        · rfl
        · rfl
        · have hr : r = 0 := by omega
          have hc : c = 0 := by omega
          simp [x, y, hr, hc]
      obtain ⟨m, hm, h₁, h₂⟩ := shifts pp _ _ b par
      refine ⟨m, by omega, fun q => (lt_of_le_of_lt (hb q) hm).ne, ?_, ?_⟩
      · intro hr; rwa [if_pos hr] at h₁
      · intro hc; rwa [if_pos hc] at h₂
    have ha : a n = sInf S := by unfold a; rw [grid, Function.update_self]
    have mem : a n ∈ S := by rw [ha]; exact Nat.sInf_mem en
    obtain ⟨hp, fresh, h₁, h₂⟩ := mem
    refine ⟨hp, fresh, ?_⟩
    change a n % 2 = (a 0 + r + c) % 2
    by_cases hr : 0 < r
    · have h := up hr
      have := opposite h.1 hp (fresh (r - 1, c)) (h₁ hr)
      omega
    by_cases hc : 0 < c
    · have h := leftward hc
      have := opposite h.1 hp (fresh (r, c - 1)) (h₂ hc)
      omega
    have hn : n = 0 := by
      by_contra! ne
      apply (geo n).1 0 (by omega)
      change (0, 0) = pos n
      exact Prod.ext (show 0 = r by omega) (show 0 = c by omega)
    rw [hn, show r = 0 by omega, show c = 0 by omega]
    simp

theorem main : H1 → H2 → OMA.R_oeis_a157182_R1.H1 := by
  intro geo pp
  have sep : ∀ i j, i < j → a i ≠ a j := by
    intro i j lt
    have h := (invariant geo pp j).2.1 (pos i)
    rwa [old_cell geo lt] at h
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun h => sep j i h eq.symm))
    (le_of_not_gt (fun h => sep i j h eq))

end
end OMA.R_oeis_a157182_R1_H1_R1
