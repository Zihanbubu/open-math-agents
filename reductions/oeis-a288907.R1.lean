import OMAStatements.S_oeis_a288907
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a288907_R1
open Finset OMA.S_oeis_a288907
open scoped Classical
noncomputable section

open Filter Topology

def H1 : Prop := Tendsto (fun N : ℕ =>
    (Nat.count (fun p : ℕ => p.Prime ∧ ¬ (∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℝ) - q) < Real.log p)) (N+1) : ℝ) /
      (Nat.primeCounting N : ℝ)) atTop (𝓝 (Real.exp (-1)))

def H2 : Prop := Tendsto (fun N : ℕ =>
    (Nat.count (fun p : ℕ => p.Prime ∧ ¬ (∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p)) (N+1) : ℝ) /
      (Nat.primeCounting N : ℝ)) atTop (𝓝 (Real.exp (-1)))

def H3 : Prop := Tendsto (fun N : ℕ =>
    (Nat.count (fun p : ℕ => p.Prime ∧ ¬ (∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℝ) - q) < Real.log p) ∧ ¬ (∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p)) (N+1) : ℝ) /
      (Nat.primeCounting N : ℝ)) atTop (𝓝 (Real.exp (-1) ^ 2))

theorem inclusion (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] (m : ℕ) :
    Nat.count (fun p : ℕ => p.Prime ∧ A p ∧ B p) m +
    Nat.count (fun p : ℕ => p.Prime ∧ ¬ A p) m +
    Nat.count (fun p : ℕ => p.Prime ∧ ¬ B p) m =
    Nat.count Nat.Prime m + Nat.count (fun p : ℕ => p.Prime ∧ ¬ A p ∧ ¬ B p) m := by
  induction m with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    by_cases h : n.Prime <;> by_cases a' : A n <;> by_cases b' : B n <;>
      simp only [h,a',b',not_true_eq_false,not_false_eq_true,and_false,false_and,true_and,
        if_true,if_false] <;> omega

theorem transfer (Q : ℕ → Prop) [DecidablePred Q] {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (Nat.count Q (n+1) : ℝ) / (Nat.primeCounting n : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (Nat.nth Q (n-1)) : ℝ))
      atTop (𝓝 c) := by
  have inf : (Set.ofPred Q).Infinite := by
    intro fin
    have g : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
    have t := g.eventually (eventually_gt_atTop ((fin.toFinset.card : ℝ) / (c/2)))
    obtain ⟨n,hn,hg⟩ := (t.and (h.eventually (lt_mem_nhds (by linarith : c/2 < c)))).exists
    have w := (div_lt_iff₀ (by linarith : 0 < c/2)).mp hn
    have pos : 0 < (Nat.primeCounting n : ℝ) :=
      lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (fin.toFinset.card : ℝ) / (c/2)) hn
    have d := (lt_div_iff₀ pos).mp hg
    have ub : (Nat.count Q (n+1) : ℝ) ≤ fin.toFinset.card := by exact_mod_cast Nat.count_le_card fin (n+1)
    linarith
  have g : Tendsto (fun n : ℕ => Nat.nth Q (n-1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    exact le_trans (by omega : b ≤ n-1) ((Nat.nth_strictMono inf).id_le _)
  refine (h.comp g).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,Nat.count_nth_succ (p:=Q) (fun hf => (inf hf).elim),
    Nat.sub_add_cancel hn]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a288907.main := by
  intro h1 h2 h3
  have pos : 0 < (1 - Real.exp (-1))^2 := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)
    exact pow_pos (by linarith) _
  let L := fun p : ℕ => (∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℝ) - q) < Real.log p)
  let R := fun p : ℕ => (∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p)
  apply transfer (fun p : ℕ => p.Prime ∧ L p ∧ R p) pos
  have base : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have t := ((base.sub h1).sub h2).add h3
  rw [show (1 - Real.exp (-1))^2 = 1 - Real.exp (-1) - Real.exp (-1) + Real.exp (-1)^2 by ring]
  refine t.congr' ?_
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with N hN
  have nz : (Nat.primeCounting N : ℝ) ≠ 0 := by positivity
  have e := congrArg (fun t : ℕ => (t : ℝ)) (inclusion L R (N+1))
  push_cast at e
  change (Nat.count (fun p : ℕ => p.Prime ∧ L p ∧ R p) (N+1) : ℝ) + _ + _ = (Nat.primeCounting N : ℝ) + _ at e
  field_simp
  linarith!

end
end OMA.R_oeis_a288907_R1
