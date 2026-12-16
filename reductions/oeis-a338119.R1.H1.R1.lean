import OMAReductions.R_oeis_a338119_R1
import Mathlib

/-!
A338119 (Z.-W. Sun). An exact bounded convolution and an interior binary norm
criterion. In the small ellipse the congruence fixes the sign of the first
coordinate, but either sign keeps the decoded point inside the simplex.
-/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a338119_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a338119

private def half (j : ℕ) : ℕ := 2 * 4 ^ j

private def covered (n : ℕ) : Prop :=
  ∃ j b v w : ℕ, 2 * half j ^ 2 ≤ 3 * n ∧ b ≤ half j ∧ v ≤ b ∧ w ^ 2 ≤ n ∧
    n = 2 * b ^ 2 + 2 * v ^ 2 + (half j - b) ^ 2 + w ^ 2

private theorem expandPair {x y b v : ℕ} (hx : x = b + v) (hy : y + v = b) :
    x ^ 2 + y ^ 2 = 2 * b ^ 2 + 2 * v ^ 2 := by
  rw [hx, ← hy]
  ring

private theorem decode {n j b v w : ℕ} (hb : b ≤ half j) (hv : v ≤ b)
    (he : n = 2 * b ^ 2 + 2 * v ^ 2 + (half j - b) ^ 2 + w ^ 2) : Rep n := by
  refine ⟨b + v, b - v, half j - b, w, j + 1, by omega, ?_, ?_⟩
  · rw [pow_succ]
    unfold half at *
    omega
  · rw [expandPair rfl (Nat.sub_add_cancel hv)]
    exact he

private theorem exact_test (n : ℕ) : Rep n ↔ covered n := by
  constructor
  · rintro ⟨x, y, z, w, _ | j, hk, he, hn⟩
    · omega
    rw [pow_succ] at he
    let t := half j
    let b := t - z
    let v := max x y - b
    have h : x + y + 2 * z = 2 * t := by unfold t half; omega
    have hb : b ≤ t := by omega
    have hv : v ≤ b := by omega
    have hp : x ^ 2 + y ^ 2 = 2 * b ^ 2 + 2 * v ^ 2 := by
      rcases le_total x y with hl | hl
      · rw [add_comm]
        exact expandPair (by omega) (by omega)
      · exact expandPair (by omega) (by omega)
    rw [hp] at hn
    have ht : t = b + z := by omega
    refine ⟨j, b, v, w, ?_, hb, hv, by omega, ?_⟩
    · change 2 * t ^ 2 ≤ 3 * n
      rw [ht, hn]
      zify
      nlinarith [sq_nonneg (2 * (b : ℤ) - z)]
    · change n = 2 * b ^ 2 + 2 * v ^ 2 + (t - b) ^ 2 + w ^ 2
      rwa [show t - b = z by omega]
  · rintro ⟨j, b, v, w, _, hb, hv, _, he⟩
    exact decode hb hv he

private theorem signChoice {t u v r : ℕ} (h : 3 * r = 2 * t ^ 2 + u ^ 2 + 6 * v ^ 2) :
    (t + u) % 3 = 0 ∨ t % 3 = u % 3 := by
  have hm : (2 * t ^ 2 + u ^ 2) % 3 = 0 := by omega
  rw [Nat.add_mod, Nat.mul_mod, sq, sq, Nat.mul_mod t t, Nat.mul_mod u u] at hm
  rw [Nat.add_mod]
  have ht := Nat.mod_lt t (by decide : 0 < 3)
  have hu := Nat.mod_lt u (by decide : 0 < 3)
  interval_cases t % 3 <;> interval_cases u % 3 <;> norm_num at *

private theorem interior {n j w r u v : ℕ}
    (hn : n = r + w ^ 2) (hr : 5 * r ≤ 4 * half j ^ 2)
    (he : 3 * r = 2 * half j ^ 2 + u ^ 2 + 6 * v ^ 2) : Rep n := by
  let t := half j
  change 5 * r ≤ 4 * t ^ 2 at hr
  change 3 * r = 2 * t ^ 2 + u ^ 2 + 6 * v ^ 2 at he
  have hu : u ≤ t := by nlinarith
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 3 * b = t + u ∨ 3 * b + u = t := by
    rcases signChoice he with h | h
    · exact ⟨(t + u) / 3, Or.inl (by omega)⟩
    · exact ⟨(t - u) / 3, Or.inr (by omega)⟩
  have hbt : b ≤ t := by omega
  have eq : r = 2 * b ^ 2 + 2 * v ^ 2 + (t - b) ^ 2 := by
    zify [hbt] at he hb ⊢
    rcases hb with h | h
    · have h' : (u : ℤ) = 3 * b - t := by omega
      rw [h'] at he
      nlinarith
    · have h' : (u : ℤ) = t - 3 * b := by omega
      rw [h'] at he
      nlinarith
  have hv : v ≤ b := by
    rw [eq] at hr
    zify [hbt] at hr ⊢
    nlinarith [sq_nonneg (5 * (b : ℤ) - t)]
  exact decode (j := j) (w := w) hbt hv (by rw [hn, eq])

private def exceptions : Finset ℕ :=
  (range 3000001).filter fun n => 0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ covered n

/-- A bounded convolution of the triangular slices with the squares. -/
def H1 : Prop := exceptions.card = 124

/-- Find a square shift placing a binary norm in the inner ellipse.
No sign, sector or congruence restriction on its coordinates is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000000 < n → n % 8 ≠ 0 → n % 8 ≠ 2 →
    ∃ j w r u v : ℕ, n = r + w ^ 2 ∧ 5 * r ≤ 4 * half j ^ 2 ∧
      3 * r = 2 * half j ^ 2 + u ^ 2 + 6 * v ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a338119_R1.H1 := by
  intro hsmall hlarge
  have hs : S = (exceptions : Set ℕ) := by
    ext n
    change (0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ Rep n) ↔ n ∈ exceptions
    rw [exceptions, mem_filter, mem_range, ← exact_test]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    by_contra! hn
    obtain ⟨j, w, r, u, v, hw, hr, he⟩ := hlarge n (by omega) h.2.1 h.2.2.1
    exact h.2.2.2 (interior hw hr he)
  change S.ncard = 124
  rw [hs, Set.ncard_coe_finset]
  exact hsmall

end
end OMA.R_oeis_a338119_R1_H1_R1

