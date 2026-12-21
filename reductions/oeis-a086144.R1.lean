import OMAStatements.S_oeis_a086144
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a086144_R1
open Finset OMA.S_oeis_a086144
open scoped Classical
noncomputable section

open Filter

/-- Decorrelation at the odd lags 2^j - 1, with cyclic indexing. -/
def H1 : Prop :=
  let w := fun (n : ℕ) (i : Fin (n+1)) => if Odd (Fintype.card (Nat.Partition (i.val+1))) then (1:ℝ) else -1
  let C := fun (a b n : ℕ) =>
    (∑ x : Fin (n+1), w n (x + Fin.ofNat (n+1) a) * w n (x + Fin.ofNat (n+1) b)) / (n+1:ℝ)
  ∀ j : ℕ, 0 < j → Tendsto (C 1 (2^j)) atTop (nhds 0)

/-- Doubling both shifts asymptotically preserves their correlation. -/
def H2 : Prop :=
  let w := fun (n : ℕ) (i : Fin (n+1)) => if Odd (Fintype.card (Nat.Partition (i.val+1))) then (1:ℝ) else -1
  let C := fun (a b n : ℕ) =>
    (∑ x : Fin (n+1), w n (x + Fin.ofNat (n+1) a) * w n (x + Fin.ofNat (n+1) b)) / (n+1:ℝ)
  ∀ a b : ℕ, 0 < a → a < b →
    Tendsto (fun n => C (2*a) (2*b) n - C a b n) atTop (nhds 0)

lemma sparseShifts (w : ∀ n : ℕ, Fin (n+1) → ℝ)
    (unit : ∀ n i, w n i * w n i = 1)
    (cross : ∀ i j : ℕ, i ≠ j →
      Tendsto (fun n : ℕ => (∑ x : Fin (n+1), w n (x + Fin.ofNat (n+1) (2^i)) *
        w n (x + Fin.ofNat (n+1) (2^j))) / (n+1 : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (∑ x, w n x) / (n+1 : ℝ)) atTop (nhds 0) := by
  let W := fun n (x : Fin (n+1)) (i : ℕ) => w n (x + Fin.ofNat (n+1) (2^i))
  let Q := fun i j (n : ℕ) => (∑ x, W n x i * W n x j) / (n+1 : ℝ)
  have corr (i j : ℕ) : Tendsto (Q i j) atTop (nhds (if i=j then 1 else 0)) := by
    by_cases e : i=j
    · subst j
      have diag : Q i i = fun _ => 1 := by
        funext n
        simp [Q,W,unit,div_self (by positivity : (n+1:ℝ) ≠ 0)]
      rw [diag,if_pos rfl]
      exact tendsto_const_nhds
    · rw [if_neg e]
      exact cross i j e
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε^2)
  have kpos : (0:ℝ) < k := lt_trans (by positivity) hk
  let Y := fun n (x : Fin (n+1)) => ∑ i ∈ range k, W n x i
  have limit : Tendsto (fun n : ℕ => (∑ x, Y n x ^ 2)/(n+1:ℝ)) atTop (nhds (k:ℝ)) := by
    have row (i : ℕ) (hi : i ∈ range k) :
        Tendsto (fun n => ∑ j ∈ range k, Q i j n) atTop (nhds 1) := by
      have hh := tendsto_finsetSum (range k) (fun j _ => corr i j)
      simpa [hi] using hh
    have hh := tendsto_finsetSum (range k) row
    have ident (n : ℕ) : (∑ x, Y n x^2)/(n+1:ℝ) =
        ∑ i ∈ range k, ∑ j ∈ range k, Q i j n := by
      simp only [Y,sq,sum_mul,mul_sum,Q]
      rw [sum_comm,sum_div]
      apply sum_congr rfl
      intro i _
      rw [sum_comm,sum_div]
      apply sum_congr rfl
      intro j _
      congr 1
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp_rw [ident]
    simpa using hh
  filter_upwards [limit.eventually (gt_mem_nhds (show (k:ℝ) < 2*k by linarith))] with n small
  have total : ∑ x, Y n x = k * ∑ x, w n x := by
    have shift (i : ℕ) : ∑ x, W n x i = ∑ x, w n x :=
      Equiv.sum_comp (Equiv.addRight (Fin.ofNat (n+1) (2^i))) (w n)
    unfold Y
    rw [sum_comm]
    simp [shift]
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (n+1)))) (f := Y n)
  rw [total,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at cs
  have den : 0 < (n+1 : ℝ) := by positivity
  have s : (∑ x, Y n x ^ 2) < 2*k*(n+1:ℝ) := (div_lt_iff₀ den).mp small
  have c : (∑ x, w n x)^2 < ε^2 * (n+1:ℝ)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (k:ℝ))
    rw [← mul_pow]
    calc
      _ ≤ _ := cs
      _ < (n+1:ℝ)*(2*k*(n+1:ℝ)) := mul_lt_mul_of_pos_left s den
      _ = 2 * ((k:ℝ)*(n+1:ℝ)^2) := by ring
      _ < ((k:ℝ)*ε^2) * ((k:ℝ)*(n+1:ℝ)^2) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hk) (by positivity)
      _ = _ := by ring
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos den,div_lt_iff₀ den]
  nlinarith [sq_abs (∑ x, w n x),mul_pos hε den]

lemma swapAvg {α : Type} [Fintype α] (f g : α → ℝ) (z : ℝ) :
    (∑ x, f x * g x) / z = (∑ x, g x * f x) / z := by
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086144.main := by
  intro h g
  let w := fun (n : ℕ) (i : Fin (n+1)) => if Odd (Fintype.card (Nat.Partition (i.val+1))) then (1:ℝ) else -1
  let C := fun (a b n : ℕ) =>
    (∑ x : Fin (n+1), w n (x + Fin.ofNat (n+1) a) * w n (x + Fin.ofNat (n+1) b)) / (n+1:ℝ)
  have pairs : ∀ i j : ℕ, i < j → Tendsto (C (2^i) (2^j)) atTop (nhds 0) := by
    intro i
    induction i with
    | zero =>
      intro j lt
      rw [pow_zero]
      exact h j lt
    | succ i ih =>
      intro j lt
      cases j with
      | zero => omega
      | succ j =>
        have hij : i < j := by omega
        have two : 2^i < (2:ℕ)^j := pow_lt_pow_right₀ (by decide) hij
        have diff : Tendsto (fun n => C (2*2^i) (2*2^j) n - C (2^i) (2^j) n) atTop (nhds 0) :=
          g _ _ (by positivity) two
        rw [pow_succ',pow_succ']
        simpa using diff.add (ih j hij)
  have allPairs (i j : ℕ) (ne : i ≠ j) : Tendsto (C (2^i) (2^j)) atTop (nhds 0) := by
    rcases ne.lt_or_gt with lt|gt
    · exact pairs i j lt
    · have eq : C (2^i) (2^j) = C (2^j) (2^i) := by
        funext n
        exact swapAvg (fun x : Fin (n+1) => w n (x + Fin.ofNat (n+1) (2^i)))
          (fun x => w n (x + Fin.ofNat (n+1) (2^j))) (n+1:ℝ)
      rw [eq]
      exact pairs j i gt
  have avg := sparseShifts w (by intro n i; unfold w; split <;> norm_num) allPairs
  apply (tendsto_add_atTop_iff_nat 1).mp
  have identity (n : ℕ) :
      (A071640 (n+1):ℝ) / ((n+1:ℕ):ℝ) = ((∑ x, w n x) / (n+1:ℝ) + 1) / 2 := by
    let F := fun m => if Odd (Fintype.card (Nat.Partition m)) then (1:ℝ) else 0
    have total : (∑ x : Fin (n+1), F (x.val+1)) = (A071640 (n+1) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1))]
      have e : Icc 1 (n+1) = Ico 1 (n+2) := by ext i; simp; omega
      unfold A071640
      rw [e,← sum_boole,sum_Ico_eq_sum_range]
      simp [F,add_comm]
    have repr (x : Fin (n+1)) : w n x = 2*F (x.val+1)-1 := by
      unfold w F
      split <;> norm_num
    simp_rw [repr]
    rw [sum_sub_distrib,← mul_sum,total]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  simp_rw [identity]
  simpa using (avg.add_const 1).div_const 2

end
end OMA.R_oeis_a086144_R1
