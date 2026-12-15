import OMAReductions.R_OeisA232174_conjecture_R1

-- Reduction OeisA232174.conjecture.R1.H2.R2 of step OeisA232174.conjecture.R1.H2
-- Credit: @Zihanbubu

/-!
A Mangoldt correlation on nonsquare values, and two independent
thin sets of prime powers. Completing the square sends the second
exceptional set into an integer-square test, with no primality
restriction from the linear form. The estimates are open.
-/
namespace OMA.R_OeisA232174_conjecture_R1_H2_R2
open Finset ArithmeticFunction
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n →
    let P (y : ℕ) := n - y + n*y
    let Q (y : ℕ) := (n-y)^2 + n*y^2
    let S := (Ico 1 n).filter fun y => ¬ IsSquare (P y) ∧ ¬ IsSquare (Q y)
    (n : ℝ) / 4 < ∑ y ∈ S, Λ (P y) * Λ (Q y)

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n →
    let U := (Icc 1 (n^2)).filter fun v =>
      IsPrimePow v ∧ ¬ v.Prime ∧ ¬ IsSquare v ∧ (n-1) ∣ v-1
    let V := (Icc 1 (n^3)).filter fun v =>
      IsPrimePow v ∧ ¬ v.Prime ∧ ¬ IsSquare v ∧
      n^3 < (n+1)*v ∧ IsSquare ((n+1)*v - n^3)
    ((U.card : ℝ) + V.card) * (6 * Real.log n ^ 2) ≤ (n : ℝ)/4

theorem shape (n y : ℕ) (hy : y ∈ Ico 1 n) :
    n-y+n*y = 1 + (n-1)*(y+1) ∧ n-y+n*y ≤ n^2 ∧
    1 ≤ (n-y)^2+n*y^2 ∧ (n-y)^2+n*y^2 ≤ n^3 ∧
    (n+1)*((n-y)^2+n*y^2) = n^3 + ((n+1)*y-n)^2 ∧ n < (n+1)*y := by
  obtain ⟨h,k⟩ := mem_Ico.mp hy
  have h0 : 1 ≤ n-y := by omega
  have ha : (n-y)+y=n := by omega
  have hb : n-1+1=n := by omega
  have hc : n < (n+1)*y := by nlinarith
  have hd : (n+1)*y-n+n=(n+1)*y := by omega
  have hp : n-y+n*y ≤ n^2 := by nlinarith [congrArg (n * ·) ha]
  refine ⟨by nlinarith [congrArg (· * (y+1)) hb],hp,by nlinarith,?_,?_,hc⟩
  · calc
      _ ≤ n * (n-y) + n * (n*y) :=
        Nat.add_le_add (by nlinarith [Nat.sub_le n y]) (Nat.mul_le_mul_left n (by nlinarith))
      _ = n * (n-y+n*y) := by ring
      _ ≤ n * n^2 := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  · zify [k.le,hc.le]
    ring

theorem wt (n v k : ℕ) (hl : 1 ≤ v) (hu : v ≤ n^k) :
    Λ v ≤ (k:ℝ)*Real.log n := by
  apply vonMangoldt_le_log.trans
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast (show 0 < v by omega))
  exact_mod_cast hu

theorem main : H1 → H2 → OMA.R_OeisA232174_conjecture_R1.H2 := by
  intro supply err n hn
  let P (y : ℕ) := n - y + n*y
  let Q (y : ℕ) := (n-y)^2 + n*y^2
  let S := (Ico 1 n).filter fun y => ¬ IsSquare (P y) ∧ ¬ IsSquare (Q y)
  let U := (Icc 1 (n^2)).filter fun v =>
      IsPrimePow v ∧ ¬ v.Prime ∧ ¬ IsSquare v ∧ (n-1) ∣ v-1
  let V := (Icc 1 (n^3)).filter fun v =>
      IsPrimePow v ∧ ¬ v.Prime ∧ ¬ IsSquare v ∧
      n^3 < (n+1)*v ∧ IsSquare ((n+1)*v - n^3)
  let T := S.filter fun y => IsPrimePow (P y) ∧ IsPrimePow (Q y)
  let B := T.filter fun y => ¬ (P y).Prime
  let C := T.filter fun y => ¬ (Q y).Prime
  have mem {y : ℕ} (hy : y ∈ T) : y ∈ Ico 1 n :=
    (mem_filter.mp (mem_filter.mp hy).1).1
  have hb : B.card ≤ U.card := by
    apply card_le_card_of_injOn P
    · intro y hy
      obtain ⟨h,b⟩ := mem_filter.mp hy
      obtain ⟨hs,hp,_⟩ := mem_filter.mp h
      obtain ⟨e,f,_⟩ := shape n y (mem h)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold P; omega,f⟩,hp,b,(mem_filter.mp hs).2.1,?_⟩
      unfold P
      rw [e, Nat.add_sub_cancel_left]
      exact dvd_mul_right _ _
    · intro x hx y hy e
      have i := (shape n x (mem (mem_filter.mp hx).1)).1
      have j := (shape n y (mem (mem_filter.mp hy).1)).1
      unfold P at e
      rw [i,j] at e
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-1) (Nat.add_left_cancel e))
  have hc : C.card ≤ V.card := by
    apply card_le_card_of_injOn Q
    · intro y hy
      obtain ⟨h,b⟩ := mem_filter.mp hy
      obtain ⟨hs,_,hp⟩ := mem_filter.mp h
      obtain ⟨_,_,i,j,e,f⟩ := shape n y (mem h)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨i,j⟩,hp,b,(mem_filter.mp hs).2.2,?_,?_⟩
      · unfold Q
        rw [e]
        have : 0 < (n+1)*y-n := by omega
        exact Nat.lt_add_of_pos_right (by positivity)
      · unfold Q
        rw [e, Nat.add_sub_cancel_left]
        exact ⟨_,pow_two _⟩
    · intro x hx y hy e
      obtain ⟨_,_,_,_,i,hi⟩ := shape n x (mem (mem_filter.mp hx).1)
      obtain ⟨_,_,_,_,j,hj⟩ := shape n y (mem (mem_filter.mp hy).1)
      unfold Q at e
      rw [e,j] at i
      have he : (n+1)*x-n = (n+1)*y-n := by
        rcases lt_trichotomy ((n+1)*x-n) ((n+1)*y-n) with a|a|a
        · have := Nat.pow_lt_pow_left a (by decide : 2 ≠ 0)
          omega
        · exact a
        · have := Nat.pow_lt_pow_left a (by decide : 2 ≠ 0)
          omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+1) (by omega)
  by_contra bad
  have cov : T ⊆ B ∪ C := by
    intro y hy
    by_cases hp : (P y).Prime
    · refine mem_union_right _ (mem_filter.mpr ⟨hy,fun hq => bad ?_⟩)
      obtain ⟨h,k⟩ := mem_Ico.mp (mem hy)
      exact ⟨n-y,y,by omega,by omega,by omega,hp,hq⟩
    exact mem_union_left _ (mem_filter.mpr ⟨hy,hp⟩)
  have ht : (T.card : ℝ) ≤ U.card + (V.card : ℝ) := by
    exact_mod_cast (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add hb hc))
  apply not_le.mpr (supply n hn)
  change ∑ y ∈ S, Λ (P y) * Λ (Q y) ≤ _
  calc
    _ = ∑ y ∈ T, Λ (P y) * Λ (Q y) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro y hy h
      by_cases hp : Λ (P y) = 0
      · rw [hp,zero_mul]
      have : Λ (Q y) = 0 := by
        by_contra hq
        exact h (mem_filter.mpr ⟨hy,vonMangoldt_ne_zero_iff.mp hp,vonMangoldt_ne_zero_iff.mp hq⟩)
      rw [this,mul_zero]
    _ ≤ ∑ _y ∈ T, 6 * Real.log n ^ 2 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨e,p,q,r,_⟩ := shape n y (mem hy)
      have a := wt n (P y) 2 (by unfold P; omega) p
      have b := wt n (Q y) 3 q r
      calc
        _ ≤ _ := mul_le_mul a b vonMangoldt_nonneg (vonMangoldt_nonneg.trans a)
        _ = _ := by norm_num; ring
    _ = T.card * (6 * Real.log n ^ 2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 6 * Real.log n ^ 2)).trans (err n hn)


end OMA.R_OeisA232174_conjecture_R1_H2_R2
