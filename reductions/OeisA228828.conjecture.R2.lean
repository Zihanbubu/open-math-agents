import FormalConjectures.OEIS.«228828»
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# A dyadic Mobius decomposition with explicit perfect-power loss
Credit: @Zihanbubu
Unlike the rough-number sieve in R1.H2.R1, use all divisors with signs.
The prime-power error is proved here, not assumed.
-/

namespace OMA.R_OeisA228828_conjecture_R2
open Finset ArithmeticFunction
open scoped Moebius

def H1 : Prop := ∀ B : ℕ, ∃ t > B,
  let X := 2^(3*t)
  let S := (Ico X (2*X)).image fun n => n^2 + Nat.primeCounting n
  let C := 2^(2*t+1)*(6*t+2)
  (∑ m ∈ S, ∑ d ∈ m.divisors with d ≤ 2^t, (μ d : ℝ) * Real.log d) +
    (X : ℝ)/4 + (C : ℝ)*Real.log (↑(2^(6*t+2) : ℕ)) < 0

def H2 : Prop := ∃ B : ℕ, ∀ t > B,
  let X := 2^(3*t)
  let S := (Ico X (2*X)).image fun n => n^2 + Nat.primeCounting n
  (∑ m ∈ S, ∑ d ∈ m.divisors with ¬ d ≤ 2^t, (μ d : ℝ) * Real.log d) ≤ (X : ℝ)/4

lemma gap (n : ℕ) (hn : 2 ≤ n) :
    n^2 < n^2 + Nat.primeCounting n ∧ n^2 + Nat.primeCounting n < (n+1)^2 := by
  have hl := Nat.monotone_primeCounting hn
  have ho : Nat.primeCounting 2 = 1 := by decide
  have hu : Nat.primeCounting n ≤ n+1 := Nat.count_le Nat.Prime
  constructor <;> nlinarith

lemma pack (t n m : ℕ) (hn : 2 ≤ n) (h : n < 2*2^(3*t))
    (he : n^2 + Nat.primeCounting n = m) (hc : ¬ m.Prime) (hp : IsPrimePow m) :
    m ∈ ((range (2^(2*t+1))) ×ˢ (range (6*t+2))).image (fun z : ℕ × ℕ => z.1^z.2) := by
  obtain ⟨a,b,ha,hb,hab⟩ := (isPrimePow_nat_iff _).mp hp
  obtain ⟨h1,h2⟩ := gap n hn
  rw [he] at h1 h2
  have h3 : 3 ≤ b := by
    by_contra! hsmall
    interval_cases b
    · simp at hab; exact hc (hab ▸ ha)
    · rw [← hab] at h1 h2
      by_cases hle : a ≤ n
      · exact (not_le.mpr h1) (Nat.pow_le_pow_left hle 2)
      · exact (not_le.mpr h2) (Nat.pow_le_pow_left (by omega) 2)
  have hu : m < 2^(6*t+2) := by
    calc
      m < (n+1)^2 := h2
      _ ≤ (2*2^(3*t))^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 2^(6*t+2) := by rw [mul_pow, ← pow_mul, ← pow_add]; congr 1; omega
  refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩, hab⟩
  · change a < 2^(2*t+1)
    by_contra! hh
    have hpow := Nat.pow_le_pow_left hh 3
    rw [← pow_mul] at hpow
    have := (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 6*t+2 ≤ (2*t+1)*3 by omega)).trans
      (hpow.trans (Nat.pow_le_pow_right ha.pos h3))
    omega
  · change b < 6*t+2
    by_contra! hh
    have := (Nat.pow_le_pow_left ha.two_le (6*t+2)).trans (Nat.pow_le_pow_right ha.pos hh)
    omega

theorem main : H1 → H2 → type_of% @OeisA228828.conjecture := by
  classical
  intro h₁ h₂ hfin
  obtain ⟨M,hM⟩ := Set.Finite.bddAbove hfin
  obtain ⟨B,hB⟩ := h₂
  obtain ⟨t,ht,hs⟩ := h₁ (B+M+2)
  have hl := hB t (by omega)
  let X := 2^(3*t)
  let S := (Ico X (2*X)).image fun n => n^2 + Nat.primeCounting n
  let D := 2^(6*t+2)
  let C := 2^(2*t+1)*(6*t+2)
  have hsum : (∑ m ∈ S, vonMangoldt m) > (C : ℝ)*Real.log D := by
    have e := sum_congr (s₁ := S) (s₂ := S) rfl (fun m _ => sum_moebius_mul_log_eq (n := m))
    simp only [log_apply, sum_neg_distrib] at e
    have eq := sum_congr (s₁ := S) (s₂ := S) rfl (fun m _ =>
      sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ 2^t)
        (fun d => (μ d : ℝ)*Real.log d))
    rw [sum_add_distrib] at eq
    dsimp only at hs hl
    dsimp only [S,C,D,X] at *
    linarith
  let T := S.filter IsPrimePow
  have sub : T ⊆ ((range (2^(2*t+1))) ×ˢ (range (6*t+2))).image
      (fun z : ℕ × ℕ => z.1^z.2) := by
    intro m hm
    obtain ⟨hh,hp⟩ := mem_filter.mp hm
    obtain ⟨n,hni,he⟩ := mem_image.mp hh
    obtain ⟨hn,hu⟩ := mem_Ico.mp hni
    have hx : 3*t < X := Nat.lt_two_pow_self
    apply pack t n m (by omega) hu he _ hp
    intro hprime
    have hq : (n^2 + Nat.primeCounting n).Prime := he.symm ▸ hprime
    have hr : n ∈ {OeisA228828.a j | j} := by
      let P := fun k : ℕ => (k^2 + Nat.primeCounting k).Prime
      exact ⟨Nat.count P n, Nat.nth_count hq⟩
    have := hM hr
    omega
  have hcard : T.card ≤ C := by
    apply (card_le_card sub).trans
    exact card_image_le.trans (by simp [C])
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by unfold D; exact Nat.succ_le_of_lt (by positivity)))
  apply (not_le.mpr hsum)
  calc
    _ = ∑ m ∈ T, vonMangoldt m := by
      symm
      apply sum_subset (filter_subset _ _)
      intro m hm hmt
      exact vonMangoldt_eq_zero_iff.mpr fun hp => hmt (mem_filter.mpr ⟨hm,hp⟩)
    _ ≤ ∑ _m ∈ T, Real.log D := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hn,_⟩ := mem_filter.mp hm
      obtain ⟨n,hni,rfl⟩ := mem_image.mp hn
      obtain ⟨hn,hu⟩ := mem_Ico.mp hni
      have hx : 3*t < X := Nat.lt_two_pow_self
      have h := gap n (by omega)
      apply vonMangoldt_le_log.trans
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n^2 + Nat.primeCounting n))
      exact_mod_cast (h.2.le.trans ((Nat.pow_le_pow_left (show n+1 ≤ 2*X by omega) 2).trans
        (by unfold D X; rw [mul_pow, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog

end OMA.R_OeisA228828_conjecture_R2
