import OMAStatements.S_oeis_a182138
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a182138_R1
open Finset OMA.S_oeis_a182138
open scoped Classical
noncomputable section

-- Work on the exact finite group of order 2n. Frequencies j/m near a
-- small-denominator rational are selected by the distance of q*j to mℤ.
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n < 30 → (row n).Nonempty

def H2 : Prop := ∀ n : ℕ, 30 ≤ n →
  let m := 2*n
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / (m:ℂ))
  let P := (range m).filter Nat.Prime
  let S (j : ℕ) := ∑ p ∈ P, (Real.log p : ℂ) * (z^p)^j
  let K := Nat.sqrt (Nat.sqrt n)
  let near (j : ℕ) := ∃ q ∈ Icc 1 K, min (q*j%m) (m-q*j%m) ≤ K
  4*(n:ℝ)^2 ≤ ∑ j ∈ (range m).filter near, ((S j)^2).re

def H3 : Prop := ∀ n : ℕ, 30 ≤ n →
  let m := 2*n
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / (m:ℂ))
  let P := (range m).filter Nat.Prime
  let S (j : ℕ) := ∑ p ∈ P, (Real.log p : ℂ) * (z^p)^j
  let K := Nat.sqrt (Nat.sqrt n)
  let near (j : ℕ) := ∃ q ∈ Icc 1 K, min (q*j%m) (m-q*j%m) ≤ K
  0 - (4*(n:ℝ)^2) < ∑ j ∈ (range m).filter (fun j => ¬ near j), ((S j)^2).re

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem startRows : H1 := by
  intro n lo hi
  interval_cases n <;> decide +kernel

theorem noAlias {n p q : ℕ} (hp : p ∈ (range (2*n)).filter Nat.Prime)
    (hq : q ∈ (range (2*n)).filter Nat.Prime) (none : ¬ (row n).Nonempty) :
    ¬ 2*n ∣ p+q := by
  obtain ⟨a,b⟩ := mem_filter.mp hp
  obtain ⟨c,d⟩ := mem_filter.mp hq
  have ap := mem_range.mp a
  have aq := mem_range.mp c
  have := b.pos
  rintro ⟨k,e⟩
  have ek : k = 1 := by
    by_cases h : 2 ≤ k
    · have := Nat.mul_le_mul_left (2*n) h
      omega
    rcases (show k=0 ∨ k=1 by omega) with z|z
    · simp [z] at e
      omega
    · exact z
  rw [ek,mul_one] at e
  apply none
  unfold row
  rcases le_total p q with h|h
  · exact ⟨_,mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),
      b,by rw [show 2*n-p=q by omega]; exact d⟩,rfl⟩⟩
  · exact ⟨_,mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),
      d,by rw [show 2*n-q=p by omega]; exact b⟩,rfl⟩⟩

theorem cancellation {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z m)
    (P : Finset ℕ) (no : ∀ p ∈ P, ∀ q ∈ P, ¬ m ∣ p+q) :
    (∑ j ∈ range m, ((∑ p ∈ P, (Real.log p : ℂ) * (z^p)^j)^2).re) = 0 := by
  rw [← Complex.re_sum]
  suffices (∑ j ∈ range m, (∑ p ∈ P, (Real.log p : ℂ) * (z^p)^j)^2) = 0 by
    rw [this,Complex.zero_re]
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro p hp
  rw [sum_comm]
  apply sum_eq_zero
  intro q hq
  have notOne : z^(p+q) ≠ 1 := mt (hz.pow_eq_one_iff_dvd _).mp (no p hp q hq)
  have period : (z^(p+q))^m = 1 := by rw [pow_right_comm,hz.pow_eq_one,one_pow]
  have geom := geom_sum_mul (z^(p+q)) m
  rw [period,sub_self] at geom
  have zero := (mul_eq_zero.mp geom).resolve_right (sub_ne_zero.mpr notOne)
  calc
    _ = ∑ j ∈ range m, ((Real.log p:ℂ) * Real.log q) * (z^(p+q))^j := by
        apply sum_congr rfl
        intro j _
        rw [pow_add,mul_pow]
        ring
    _ = 0 := by rw [← mul_sum,zero,mul_zero]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a182138.main := by
  intro small major rest n hn
  by_cases h : n < 30
  · exact small n hn h
  let m := 2*n
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / (m:ℂ))
  let P := (range m).filter Nat.Prime
  let S (j : ℕ) := ∑ p ∈ P, (Real.log p : ℂ) * (z^p)^j
  let K := Nat.sqrt (Nat.sqrt n)
  let near (j : ℕ) := ∃ q ∈ Icc 1 K, min (q*j%m) (m-q*j%m) ≤ K
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp _ (by unfold m; omega)
  by_contra miss
  have zero := cancellation hz P (fun _ hp _ hq => noAlias hp hq miss)
  change (∑ j ∈ range m, ((S j)^2).re) = 0 at zero
  rw [← sum_filter_add_sum_filter_not (range m) near] at zero
  have l : 4*(n:ℝ)^2 ≤ ∑ j ∈ (range m).filter near, ((S j)^2).re := by
    simpa [S,near,m,K,z,P] using major n (by omega)
  have r : -(4*(n:ℝ)^2) < ∑ j ∈ (range m).filter (fun j => ¬ near j),
      ((S j)^2).re := by
    simpa [S,near,m,K,z,P] using rest n (by omega)
  linarith

end
end OMA.R_oeis_a182138_R1
