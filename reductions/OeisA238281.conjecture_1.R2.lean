import FormalConjectures.OEIS.«238281»

/-!
# A truncated moment and signed high frequencies for Sun's adjacent intervals
Credit: @Zihanbubu
Use an exact finite transform with period larger than every difference.
The low frequencies are paid for by a clipped second moment.
-/
namespace OMA.R_OeisA238281_conjecture_1_R2
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
    let s := n.sqrt + 1
    let K := Ico 1 n
    let C := fun k => Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
    let D := fun k => Nat.dist (C k) (C (k+1))
    (∑ k ∈ K, min ((D k : ℝ)^2) (4*(s : ℝ)^2)) ≤ K.card * (s : ℝ)^2

def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    let s := n.sqrt + 1
    let K := Ico 1 n
    let C := fun k => Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
    let D := fun k => Nat.dist (C k) (C (k+1))
    let L := (n+2)^2
    let M := 8*s*L
    let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
    let F := fun t k : ℕ => ((ζ^(D k))^t).re
    (0:ℝ) < (L : ℝ)*K.card + 2 * ∑ t ∈ Ico L M, ∑ k ∈ K, F t k

lemma low (s L t d : ℕ) (hs : 0 < s) (ht : t < L) :
    2*(s : ℝ)^2 - min ((d : ℝ)^2) (4*(s : ℝ)^2) ≤
      2*(s : ℝ)^2 * (((Complex.exp (2 * Real.pi * Complex.I / (↑(8*s*L : ℕ) : ℂ)))^d)^t).re := by
  let x : ℝ := (2*Real.pi*d*t)/(8*s*L)
  have hl : 0 < L := by omega
  have h : x*s ≤ d := by
    have htl : (t : ℝ) ≤ L := by exact_mod_cast ht.le
    unfold x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2*4*d*(L : ℝ)*s := by gcongr; exact Real.pi_lt_four.le
      _ = _ := by ring
  have hsq : (x*s)^2 ≤ (d : ℝ)^2 := by
    have hx : 0 ≤ x := by unfold x; positivity
    gcongr
  have he : ((Complex.exp (2 * Real.pi * Complex.I / (↑(8*s*L : ℕ) : ℂ)))^d)^t =
      Complex.exp (↑x * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    unfold x
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_re]
  have hcos : 1 - x^2/2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  rcases le_total ((d : ℝ)^2) (4*(s : ℝ)^2) with hle|hle
  · rw [min_eq_left hle]
    nlinarith [mul_le_mul_of_nonneg_left hcos (sq_nonneg (s : ℝ))]
  · rw [min_eq_right hle]
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) (sq_nonneg (s : ℝ))]

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → type_of% @OeisA238281.conjecture_1 := by
  intro h₁ h₂ n hn
  let s := n.sqrt + 1
  let K := Ico 1 n
  let C := fun k => Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
  let D := fun k => Nat.dist (C k) (C (k+1))
  let L := (n+2)^2
  let M := 8*s*L
  let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  let F := fun t k : ℕ => ((ζ^(D k))^t).re
  have hs : 0 < s := Nat.succ_pos _
  have hl : 0 < L := by unfold L; positivity
  have hml : L ≤ M := by unfold M; nlinarith
  have h₀ : (∑ k ∈ K, min ((D k : ℝ)^2) (4*(s : ℝ)^2)) ≤ K.card * (s : ℝ)^2 := h₁ n hn
  have hh : (0:ℝ) < (L : ℝ)*K.card + 2 * ∑ t ∈ Ico L M, ∑ k ∈ K, F t k := h₂ n hn
  have hlow : (L : ℝ)*K.card ≤ 2 * ∑ t ∈ range L, ∑ k ∈ K, F t k := by
    rw [mul_sum]
    calc
      _ = ∑ _t ∈ range L, (K.card : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro t ht
        have a := sum_le_sum (s := K) fun k _ => low s L t (D k) hs (mem_range.mp ht)
        change (∑ k ∈ K, (2*(s : ℝ)^2 - min ((D k : ℝ)^2) (4*(s : ℝ)^2))) ≤
          ∑ k ∈ K, 2*(s : ℝ)^2 * F t k at a
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at a
        apply le_of_mul_le_mul_left _ (show 0 < (s : ℝ)^2 by positivity)
        linarith
  have pos : 0 < ∑ t ∈ range M, ∑ k ∈ K, F t k := by
    rw [← sum_range_add_sum_Ico _ hml]
    linarith
  have hr : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (by omega)
  obtain ⟨k,hk,he⟩ : ∃ k ∈ K, C k = C (k+1) := by
    by_contra! h
    have zero : (∑ t ∈ range M, ∑ k ∈ K, F t k) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro k hk
      have lt := (mem_Ico.mp hk).2
      have cb : ∀ j ≤ n, C j < L := by
        intro j hj
        have c : Nat.primeCounting ((j+1)*n) ≤ (j+1)*n+1 := Nat.count_le Nat.Prime
        unfold C L
        have := Nat.mul_le_mul_right n hj
        nlinarith [Nat.sub_le (Nat.primeCounting ((j+1)*n)) (Nat.primeCounting (j*n))]
      have dp : 0 < D k := by
        have := h k hk
        unfold D Nat.dist
        omega
      have dl : D k < M := by
        have := cb k lt.le
        have := cb (k+1) lt
        unfold D Nat.dist
        omega
      have hz : (ζ^(D k))^M = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]
      unfold F
      rw [← Complex.re_sum, geom_sum_eq (hr.pow_ne_one_of_pos_of_lt dp.ne' dl),hz,sub_self,zero_div,Complex.zero_re]
    exact pos.ne' zero
  unfold OeisA238281.a
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨k,hk,by simp [show Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n) =
    Nat.primeCounting ((k+2)*n) - Nat.primeCounting ((k+1)*n) from he]⟩

end OMA.R_OeisA238281_conjecture_1_R2
