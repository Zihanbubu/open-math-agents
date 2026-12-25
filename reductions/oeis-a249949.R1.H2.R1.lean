import OMAReductions.R_oeis_a249949_R1

/-!
# A249949: transfer through a balanced parent prefix

Credit: @Zihanbubu. Source: Jean-Christophe Hervé, https://oeis.org/A249949.
Following @loisperrigon's desk note on survival counts and parity, we
derive the cutoff ratio from a balance between two types of 1 in the
raw word. A double contributes exactly one odd position when fully
included. D counts the odd positions themselves to avoid endpoint errors.
-/

namespace OMA.R_oeis_a249949_R1_H2_R1
open OMA.S_oeis_a249949 Filter Topology
open scoped Classical

/-- The parent of each single is an odd-position 1, excluding the seed. -/
def H1 : Prop :=
  let q (n : ℕ) := Nat.nth IsSingle (n-1)
  let p (n : ℕ) := parent (q n)
  let C (t : ℕ) := ((Finset.Icc 2 t).filter IsSingle).card
  let D (t : ℕ) := ((Finset.Icc 2 t).filter (fun i => i % 2 = 1 ∧ IsDouble i)).card
  let O (k n : ℕ) :=
    ((Finset.Icc 1 n).filter (fun i => k < a i ∧ q i % 2 = 1)).card
  ∀ n, 1 ≤ n → n ≤ p n ∧ C (q n) = n ∧ D (p n) + O 0 (C (p n)) = n

/-- Finite transfer from surviving children to their single parents. -/
def H2 : Prop :=
  let q (n : ℕ) := Nat.nth IsSingle (n-1)
  let p (n : ℕ) := parent (q n)
  let C (t : ℕ) := ((Finset.Icc 2 t).filter IsSingle).card
  let T (k n : ℕ) := ((Finset.Icc 1 n).filter (fun i => k < a i)).card
  let O (k n : ℕ) :=
    ((Finset.Icc 1 n).filter (fun i => k < a i ∧ q i % 2 = 1)).card
  ∀ n, 1 ≤ n → T 0 n = n ∧ ∀ k, T (k+1) n = O k (C (p n))

/-- Balance of double and single runs of 1 in the original word. -/
def H3 : Prop :=
  let C (t : ℕ) := ((Finset.Icc 2 t).filter IsSingle).card
  let D (t : ℕ) := ((Finset.Icc 2 t).filter (fun i => i % 2 = 1 ∧ IsDouble i)).card
  Tendsto (fun n => (D n : ℝ) / C n) atTop (𝓝 1)

/-- Odd and even positions among survivors have negligible discrepancy. -/
def H4 : Prop :=
  let q (n : ℕ) := Nat.nth IsSingle (n-1)
  let T (k n : ℕ) := ((Finset.Icc 1 n).filter (fun i => k < a i)).card
  let O (k n : ℕ) :=
    ((Finset.Icc 1 n).filter (fun i => k < a i ∧ q i % 2 = 1)).card
  ∀ k, Tendsto (fun n => (O k n : ℝ) / n - (T k n : ℝ) / n / 2) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a249949_R1.H2 := by
  intro cnt shift balance parity
  let q (n : ℕ) := Nat.nth IsSingle (n-1)
  let p (n : ℕ) := parent (q n)
  let C (t : ℕ) := ((Finset.Icc 2 t).filter IsSingle).card
  let D (t : ℕ) := ((Finset.Icc 2 t).filter (fun i => i % 2 = 1 ∧ IsDouble i)).card
  let T (k n : ℕ) := ((Finset.Icc 1 n).filter (fun i => k < a i)).card
  let O (k n : ℕ) :=
    ((Finset.Icc 1 n).filter (fun i => k < a i ∧ q i % 2 = 1)).card
  let M (n : ℕ) := C (p n)
  have hp : Tendsto p atTop atTop :=
    tendsto_atTop.2 fun m => by
      filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with n h hn
      exact le_trans h (cnt n hn).1
  have hc : Tendsto C atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (q (m+1))] with t ht
    have mono : C (q (m+1)) ≤ C t :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl ht))
    have atq : C (q (m+1)) = m+1 := (cnt (m+1) (by omega)).2.1
    rw [atq] at mono
    exact le_trans (Nat.le_succ m) mono
  have hm : Tendsto M atTop atTop := hc.comp hp
  have baseT : Tendsto (fun n => (T 0 n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have e : T 0 n = n := (shift n hn).1
    rw [e, div_self (by positivity)]
  have oddLim (k : ℕ) (x : ℝ)
      (hx : Tendsto (fun n => (T k n : ℝ) / n) atTop (𝓝 x)) :
      Tendsto (fun n => (O k n : ℝ) / n) atTop (𝓝 (x/2)) := by
    have v := (parity k).add (hx.div_const 2)
    rw [zero_add] at v
    exact v.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)
  have rev : Tendsto (fun n : ℕ => (n : ℝ) / M n) atTop (𝓝 (1+1/2 : ℝ)) := by
    refine ((balance.comp hp).add ((oddLim 0 1 baseT).comp hm)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have e : D (p n) + O 0 (M n) = n := (cnt n hn).2.2
    change (D (p n) : ℝ) / M n + (O 0 (M n) : ℝ) / M n = _
    rw [← add_div, ← Nat.cast_add, e]
  have cut : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (2/3 : ℝ)) := by
    simpa only [inv_div, show (1+1/2 : ℝ)⁻¹ = 2/3 by norm_num] using
      (rev.inv₀ (by norm_num))
  have tails (k : ℕ) : Tendsto (fun n => (T k n : ℝ) / n) atTop (𝓝 (1/3^k : ℝ)) := by
    induction k with
    | zero => simpa using baseT
    | succ k ih =>
      have v := ((oddLim k _ ih).comp hm).mul cut
      rw [show (1/3^k : ℝ) / 2 * (2/3) = 1/3^(k+1) by rw [pow_succ]; ring] at v
      refine v.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hm.eventually (eventually_ge_atTop 1)]
        with n hn hmn
      have e : T (k+1) n = O k (M n) := (shift n hn).2 k
      change (O k (M n) : ℝ) / M n * ((M n : ℝ) / n) = (T (k+1) n : ℝ) / n
      rw [e, div_mul_div_cancel₀ (show (M n : ℝ) ≠ 0 by positivity)]
  rintro (_|k) hk
  · omega
  have v := (tails k).sub (tails (k+1))
  rw [show (1/3^k : ℝ) - 1/3^(k+1) = 2/3^(k+1) by rw [pow_succ]; ring] at v
  refine v.congr' (Eventually.of_forall fun n => ?_)
  let S := (Finset.Icc 1 n).filter (fun i => k < a i)
  let E := (Finset.Icc 1 n).filter (fun i => a i = k+1)
  have e : S.filter (fun i => a i = k+1) = E := by
    ext i
    simp only [S, E, Finset.mem_filter, Finset.mem_Icc]
    omega
  have g : S.filter (fun i => ¬a i = k+1) =
      (Finset.Icc 1 n).filter (fun i => k+1 < a i) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    omega
  have sum : (S.filter (fun i => a i = k+1)).card +
      (S.filter (fun i => ¬a i = k+1)).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun i => a i = k+1)
  rw [e, g] at sum
  have realSum : (E.card : ℝ) + (T (k+1) n : ℝ) = T k n := by
    have ns : E.card + T (k+1) n = T k n := sum
    exact_mod_cast ns
  change (T k n : ℝ) / n - (T (k+1) n : ℝ) / n = (E.card : ℝ) / n
  rw [← realSum, add_div, add_sub_cancel_right]

end OMA.R_oeis_a249949_R1_H2_R1
