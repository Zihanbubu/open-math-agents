import OMAStatements.S_oeis_a112859
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a112859_R1
open Finset OMA.S_oeis_a112859
open scoped Classical
noncomputable section

open Filter Topology Asymptotics

def H1 : Prop := ∀ r ∈ range 29, Tendsto (fun N : ℕ =>
  (∑ i ∈ range N, if 1 ≤ i ∧
     29 ∣ Nat.nth Nat.Prime (i-1) + Nat.nth Nat.Prime (i+1) ∧
     Nat.nth Nat.Prime (i-1) % 29 = r then (1:ℝ) else 0) / N)
  atTop (𝓝 (if r = 0 then 0 else 1/784))

def H2 : Prop := ∀ f : ℕ → ℕ,
  Tendsto (fun n : ℕ => (n:ℝ) / ((f n : ℝ)+1)) atTop (𝓝 (1/28)) →
  IsEquivalent atTop (fun n => (Nat.nth Nat.Prime (f n) : ℝ))
    (fun n => 28 * (n:ℝ) * Real.log n)

theorem invert (P : ℕ → Prop) [DecidablePred P]
    (t : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 (1/28))) :
    (Set.ofPred P).Infinite ∧
    Tendsto (fun n : ℕ => (n:ℝ) / ((Nat.nth P (n-1) : ℝ)+1)) atTop (𝓝 (1/28)) := by
  have inf : (Set.ofPred P).Infinite := by
    intro fin
    obtain ⟨n,hn,hg⟩ := ((eventually_gt_atTop (56*fin.toFinset.card)).and
      (t.eventually (lt_mem_nhds (show (1:ℝ)/56 < 1/28 by norm_num)))).exists
    have pos : 0 < n := by omega
    have h := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hg
    have ub := Nat.count_le_card fin n
    have : n < 56*Nat.count P n := by
      have r : (n:ℝ) < 56*(Nat.count P n:ℝ) := by linarith
      exact_mod_cast r
    omega
  refine ⟨inf,?_⟩
  have g : Tendsto (fun n : ℕ => Nat.nth P (n-1)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n h
    have lt : n-1 ≤ Nat.nth P (n-1) := (Nat.nth_strictMono inf).id_le (n-1)
    exact le_trans (by omega : b ≤ n-1) (lt.trans (Nat.le_succ _))
  refine (t.comp g).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, Nat.count_nth_succ (p:=P) (fun hf => (inf hf).elim),
    Nat.sub_add_cancel hn, Nat.cast_add, Nat.cast_one]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a112859.main := by
  intro pair scale
  let p := Nat.nth Nat.Prime
  let P := fun i : ℕ => 1 ≤ i ∧ 29 ∣ p (i-1) + p (i+1)
  let term := fun r N : ℕ => (∑ i ∈ range N,
    if P i ∧ p (i-1) % 29 = r then (1:ℝ) else 0) / N
  have t : Tendsto (fun N => ∑ r ∈ range 29, term r N) atTop
      (𝓝 (∑ r ∈ range 29, if r=0 then (0:ℝ) else 1/784)) := by
    apply tendsto_finsetSum
    intro r hr
    simpa only [term,P,p,and_assoc] using pair r hr
  have eq : (∑ r ∈ range 29, if r=0 then (0:ℝ) else 1/784) = 1/28 := by
    norm_num [Finset.sum_range_succ]
  rw [eq] at t
  have d : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 (1/28)) := by
    refine t.congr (fun n => ?_)
    unfold term
    rw [← Finset.sum_div,Finset.sum_comm,Nat.count_eq_card_filter_range]
    congr 1
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : P i
    · simp [hi, Nat.mod_lt _ (by decide : 0 < 29)]
    · simp [hi]
  obtain ⟨hi,lim⟩ := invert P d
  have pm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have e : ∀ i, InSeq (p i) ↔ P i := by
    intro i
    exact ⟨fun ⟨j,hj,h,hg⟩ => (pm.injective h).symm ▸ (show P j from ⟨hj,hg⟩),
      fun h => ⟨i,h.1,rfl,h.2⟩⟩
  have inf : (Set.ofPred InSeq).Infinite :=
    (hi.image pm.injective.injOn).mono (by rintro _ ⟨i,h,rfl⟩; exact (e i).mpr h)
  have en : ∀ n, p (Nat.nth P n) = Nat.nth InSeq n := by
    have c : (fun i => InSeq (p i)) = P := funext (fun i => propext (e i))
    intro n
    have h := Nat.nth_comp_of_strictMono (p:=InSeq) (n:=n) pm
      (fun x ⟨i,_,g,_⟩ => ⟨i,g.symm⟩) (fun hf => (inf hf).elim)
    rw [c] at h
    exact h
  have g : a = fun n => p (Nat.nth P (n-1)) := funext (fun _ => (en _).symm)
  rw [g]
  exact scale _ lim

end
end OMA.R_oeis_a112859_R1
