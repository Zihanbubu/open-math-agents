import OMAStatements.S_oeis_a188462
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a188462_R1
open Finset OMA.S_oeis_a188462
open scoped Classical
noncomputable section

/-- Major arcs around fractions with small denominator. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
    let q := 6*n+1
    let B := (range (n+1)).filter fun x => x^5 ≤ n
    let z := Complex.exp (2 * Real.pi * Complex.I / q)
    let M := fun r : ℕ => ∃ d a : ℕ, 0 < d ∧ d ≤ Nat.log 2 n ∧
      d*r ≤ a*q + Nat.log 2 n ∧ a*q ≤ d*r + Nat.log 2 n
    let f := fun r : ℕ => (((∑ x : ↥B, (z^r)^((x:ℕ)^5))^6) * (z^r)^(q-n)).re
    c * q * B.card ≤ ∑ r ∈ (range q).filter M, f r

/-- Cancellation of the signed minor arc contribution at the natural scale. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    let q := 6*n+1
    let B := (range (n+1)).filter fun x => x^5 ≤ n
    let z := Complex.exp (2 * Real.pi * Complex.I / q)
    let M := fun r : ℕ => ∃ d a : ℕ, 0 < d ∧ d ≤ Nat.log 2 n ∧
      d*r ≤ a*q + Nat.log 2 n ∧ a*q ≤ d*r + Nat.log 2 n
    let f := fun r : ℕ => (((∑ x : ↥B, (z^r)^((x:ℕ)^5))^6) * (z^r)^(q-n)).re
    |∑ r ∈ (range q).filter (fun r => ¬ M r), f r| ≤ ε * q * B.card

lemma orthogonal {q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z q)
    (e : ℕ) (ne : ¬ q ∣ e) : (∑ r ∈ range q, (z^r)^e) = 0 := by
  have sw (r : ℕ) : (z^r)^e = (z^e)^r := by rw [← pow_mul,mul_comm,pow_mul]
  simp_rw [sw]
  have h := geom_sum_mul (z^e) q
  rw [← pow_mul,Nat.mul_comm e q,pow_mul,hz.pow_eq_one,one_pow,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd e).mp ne))

lemma detect (n : ℕ) (B : Finset ℕ) (cut : ∀ x ∈ B, x^5 ≤ n)
    (z : ℂ) (hz : IsPrimitiveRoot z (6*n+1))
    (pos : 0 < ∑ r ∈ range (6*n+1),
      (((∑ x : ↥B, (z^r)^((x:ℕ)^5))^6) * (z^r)^(6*n+1-n)).re) :
    ∃ v : Fin 6 → ℕ, ∑ i, v i ^ 5 = n := by
  by_contra miss
  let S := fun v : Fin 6 → ↥B => ∑ i, (v i : ℕ)^5
  have vanish (v : Fin 6 → ↥B) :
      (∑ r ∈ range (6*n+1), (z^r)^(S v + (6*n+1-n))) = 0 := by
    have small : S v ≤ 6*n := calc
      _ ≤ ∑ _ : Fin 6, n := sum_le_sum fun i _ => cut _ (v i).property
      _ = _ := by simp
    apply orthogonal hz
    intro hd
    have key := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    exact miss ⟨fun i => v i,show S v = n by omega⟩
  have expand (r : ℕ) : (∑ x : ↥B, (z^r)^((x:ℕ)^5))^6 * (z^r)^(6*n+1-n) =
      ∑ v : Fin 6 → ↥B, (z^r)^(S v + (6*n+1-n)) := by
    have h := Fintype.prod_sum (κ := fun _ : Fin 6 => ↥B)
      (fun _ x => (z^r)^((x:ℕ)^5))
    simp only [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at h
    rw [h,sum_mul]
    exact sum_congr rfl fun v _ => (pow_add (z^r) (S v) _).symm
  rw [← Complex.re_sum] at pos
  simp_rw [expand] at pos
  rw [sum_comm] at pos
  simp [vanish] at pos

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188462.main := by
  rintro ⟨c,hc,N,ma⟩ mi
  obtain ⟨L,err⟩ := mi (c/2) (by positivity)
  refine ⟨max N L,fun n hn => ?_⟩
  let q := 6*n+1
  let B := (range (n+1)).filter fun x => x^5 ≤ n
  let z := Complex.exp (2 * Real.pi * Complex.I / q)
  let M := fun r : ℕ => ∃ d a : ℕ, 0 < d ∧ d ≤ Nat.log 2 n ∧
    d*r ≤ a*q + Nat.log 2 n ∧ a*q ≤ d*r + Nat.log 2 n
  let f := fun r : ℕ => (((∑ x : ↥B, (z^r)^((x:ℕ)^5))^6) * (z^r)^(q-n)).re
  have lo : c * q * B.card ≤ ∑ r ∈ (range q).filter M, f r := ma n (by omega)
  have hi : |∑ r ∈ (range q).filter (fun r => ¬ M r), f r| ≤ c/2 * q * B.card :=
    err n (by omega)
  have b : 0 < B.card := card_pos.mpr ⟨0,by simp [B]⟩
  have qpos : 0 < q := by unfold q; omega
  have pos : 0 < ∑ r ∈ range q, f r := by
    rw [← sum_filter_add_sum_filter_not (range q) M f]
    linarith only [lo,(abs_le.mp hi).1,show 0 < c * q * B.card by positivity]
  apply Nat.sInf_le (s := {k | ∃ v : Fin k → ℕ, ∑ i, v i ^ 5 = n})
  exact detect n B (fun _ h => (mem_filter.mp h).2) z
    (Complex.isPrimitiveRoot_exp q qpos.ne') pos

end
end OMA.R_oeis_a188462_R1
