import FormalConjectures.OEIS.«196698»

/-!
# A discrete curvature criterion for zero prime counts
Both hypotheses are conjectural. A mixture of Poisson laws would
motivate log-convexity, but a small additive drop in ratios is allowed.
Credit: @Zihanbubu
-/
namespace OMA.R_OeisA196698_conjecture_2_R2
open Finset OeisA196698

def H1 : Prop := ∃ B : ℕ, ∀ N > B,
  (∑ n ∈ Ico N (2*N), (a n : ℚ)) < 20 * (N : ℚ)

def H2 : Prop := ∀ B : ℕ, ∃ N > B,
  let G := fun j : ℕ => ∑ n ∈ Ico N (2*N), ((j : ℚ)/64) ^ a n
  ∀ j : ℕ, 1 ≤ j → j ≤ 62 →
    G (j+1)^2 ≤ G j * (G (j+2) + G (j+1)/128)

lemma propagate (G : ℕ → ℚ) (hp : ∀ j : ℕ, 0 < j → 0 < G j)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 62 →
      G (j+1)^2 ≤ G j * (G (j+2) + G (j+1)/128))
    (h₀ : 2 * G 1 ≤ G 2) (i : ℕ) (hi : i ≤ 62) :
    (2 - (i : ℚ)/128) * G (i+1) ≤ G (i+2) := by
  induction i with
  | zero => simpa using h₀
  | succ i ih =>
    have z := mul_le_mul_of_nonneg_right (ih (by omega)) (hp (i+2) (by omega)).le
    have w := h (i+1) (by omega) (by omega)
    apply le_of_mul_le_mul_left _ (hp (i+1) (by omega))
    push_cast
    linarith

lemma bern (m : ℕ) : 1 - (m : ℚ)/64 ≤ (63/64 : ℚ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) m]

theorem main : H1 → H2 → type_of% @OeisA196698.conjecture_2 := by
  rintro ⟨B,hB⟩ h fin
  obtain ⟨C,hC⟩ := fin.bddAbove
  obtain ⟨N,hN,ht⟩ := h (max B C)
  let S := Ico N (2*N)
  let G := fun j : ℕ => ∑ n ∈ S, ((j : ℚ)/64) ^ a n
  have hp : ∀ j : ℕ, 0 < j → 0 < G j := by
    intro j hj
    exact sum_pos (fun i _ => by positivity) ⟨N,mem_Ico.mpr (by omega)⟩
  have start : 2 * G 1 ≤ G 2 := by
    unfold G
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn' := (mem_Ico.mp hn).1
    have ha : a n ≠ 0 := fun he => (show ¬n ≤ C by omega) (hC (show n ∈ {k | a k = 0} from he))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [hk,pow_succ,pow_succ]
    norm_num
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/64) (by norm_num : (1:ℚ)/64 ≤ 2/64) k]
  have last := propagate G hp ht start 62 le_rfl
  have size : S.card = N := by simp [S,Nat.card_Ico]; omega
  have top : G 64 = N := by norm_num [G,size]
  have low : ∑ n ∈ S, (1 - (a n : ℚ)/64) ≤ G 63 := by
    unfold G
    refine sum_le_sum fun n _ => ?_
    simpa only [Nat.cast_ofNat] using bern (a n)
  rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, size] at low
  have hm : (∑ n ∈ S, (a n : ℚ)) < 20 * (N : ℚ) := hB N (by omega)
  norm_num at last
  linarith [hp 63 (by norm_num)]

end OMA.R_OeisA196698_conjecture_2_R2
