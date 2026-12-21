import OMAStatements.S_oeis_a094777
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a094777_R1
open Finset OMA.S_oeis_a094777
open scoped Classical
noncomputable section

open Filter Asymptotics

/-- Affine strip free energy with exponential error for adding one row. -/
def H1 : Prop :=
  let R := fun n : ℕ =>
    let near := fun x y : Fin (n+1) × Fin n =>
      adj (x.1,x.2.castSucc) (y.1,y.2.castSucc)
    Real.log (Nat.card {s : Fin (n+1) × Fin n → Fin 3 //
      ∀ x, s x ≠ 0 → ∃ y z, Relation.ReflTransGen
        (fun u v => near u v ∧ s u = s x ∧ s v = s x) x y ∧ near y z ∧ s z = 0} : ℝ)
  ∃ u v C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℕ,
    |R n - Real.log (a n) - (u*n + v)| ≤ C * r^n

/-- Exponential convergence of the mixed difference at a corner. -/
def H2 : Prop :=
  let R := fun n : ℕ =>
    let near := fun x y : Fin (n+1) × Fin n =>
      adj (x.1,x.2.castSucc) (y.1,y.2.castSucc)
    Real.log (Nat.card {s : Fin (n+1) × Fin n → Fin 3 //
      ∀ x, s x ≠ 0 → ∃ y z, Relation.ReflTransGen
        (fun u v => near u v ∧ s u = s x ∧ s v = s x) x y ∧ near y z ∧ s z = 0} : ℝ)
  ∃ w D s : ℝ, 0 < D ∧ 0 < s ∧ s < 1 ∧ ∀ n : ℕ,
    |Real.log (a (n+1)) + Real.log (a n) - 2*R n - w| ≤ D * s^n

lemma logCenter (g : ℕ → ℝ) (C r : ℝ) (hc : 0 < C) (hr : 0 < r) (hr' : r < 1)
    (h : ∀ n : ℕ, |g (n+1) - g n| ≤ C * r^n) :
    ∃ K b : ℝ, 0 < K ∧ ∀ n : ℕ, |g n - b| ≤ K * r^n := by
  let K := C/(1-r)
  have hd : 0 < 1-r := by linarith
  have hk : 0 < K := by unfold K; positivity
  have drop (n : ℕ) : K*r^n - K*r^(n+1) = C*r^n := by
    rw [pow_succ,show K*r^n - K*(r^n*r) = K*(1-r)*r^n by ring,
      show K*(1-r) = C from div_mul_cancel₀ _ hd.ne']
  let l := fun n : ℕ => g n - K*r^n
  let u := fun n : ℕ => g n + K*r^n
  have lmono : Monotone l := monotone_nat_of_le_succ fun n => by
    unfold l
    linarith only [(abs_le.mp (h n)).1,drop n]
  have umono : Antitone u := antitone_nat_of_succ_le fun n => by
    unfold u
    linarith only [(abs_le.mp (h n)).2,drop n]
  have compare (m n : ℕ) : l m ≤ u n := calc
    _ ≤ l (max m n) := lmono (le_max_left _ _)
    _ ≤ u (max m n) := by unfold l u; linarith [show 0 < K*r^(max m n) by positivity]
    _ ≤ _ := umono (le_max_right _ _)
  have ub (n : ℕ) : u n ∈ upperBounds (Set.range l) := by
    rintro _ ⟨m,rfl⟩
    exact compare m n
  refine ⟨K,sSup (Set.range l),hk,fun n => ?_⟩
  have lower : l n ≤ sSup (Set.range l) := le_csSup ⟨_,ub 0⟩ ⟨n,rfl⟩
  have upper := csSup_le (Set.range_nonempty l) (ub n)
  unfold l at lower
  unfold u at upper
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma countPos (n : ℕ) : 0 < (a n : ℝ) := by
  have z : legal (n := n) (fun _ => 0) := by intro x he; exact (he rfl).elim
  have : Nonempty {s : Fin n × Fin n → Fin 3 // legal s} := ⟨⟨_,z⟩⟩
  have ha : 0 < a n := Nat.card_pos
  exact_mod_cast ha

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094777.main := by
  rintro ⟨u,v,C,r,hC,hr,hr',row⟩ ⟨w,D,s,hD,hs,hs',corner⟩
  let R := fun n : ℕ =>
    let near := fun x y : Fin (n+1) × Fin n =>
      adj (x.1,x.2.castSucc) (y.1,y.2.castSucc)
    Real.log (Nat.card {s : Fin (n+1) × Fin n → Fin 3 //
      ∀ x, s x ≠ 0 → ∃ y z, Relation.ReflTransGen
        (fun u v => near u v ∧ s u = s x ∧ s v = s x) x y ∧ near y z ∧ s z = 0} : ℝ)
  let p := max r s
  have hp : 0 < p := lt_of_lt_of_le hr (le_max_left _ _)
  have hp' : p < 1 := max_lt hr' hs'
  let b := (2*v+w-u)/2
  let g := fun n : ℕ => Real.log (a n) - (2*(n:ℝ)*b+(n:ℝ)^2*u)
  have dif (n : ℕ) : |g (n+1)- g n| ≤ (2*C+D)*p^n := by
    have hrn : |R n - Real.log (a n) - (u*n+v)| ≤ C*p^n :=
      le_trans (row n) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.le (le_max_left r s) n) hC.le)
    have hsn : |Real.log (a (n+1)) + Real.log (a n) - 2*R n - w| ≤ D*p^n :=
      le_trans (corner n) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs.le (le_max_right r s) n) hD.le)
    unfold g b
    push_cast
    rw [abs_le] at hrn hsn ⊢
    constructor <;> linarith only [hrn.1,hrn.2,hsn.1,hsn.2]
  obtain ⟨K,c,hK,h⟩ := logCenter g (2*C+D) p (by positivity) hp hp' dif
  refine ⟨Real.exp c,Real.exp b,Real.exp u,p,Real.exp_pos _,Real.exp_pos _,
    Real.exp_pos _,hp,hp',IsBigO.of_bound (2*K) ?_⟩
  have ev : Tendsto (fun n : ℕ => K * p^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp').const_mul K
  filter_upwards [ev.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 1] with n small n1
  change K * p^n < 1 at small
  have eq : (a n : ℝ) / (Real.exp c * Real.exp b ^ (2*n) *
      Real.exp u ^ (n^2)) = Real.exp (g n - c) := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
      ← Real.exp_log (countPos n),← Real.exp_sub]
    congr 1
    unfold g
    push_cast
    ring
  simp only [Real.norm_eq_abs,eq,abs_of_nonneg (show 0 ≤ (n:ℝ)*p^n by positivity)]
  calc
    _ ≤ 2 * |g n - c| := Real.abs_exp_sub_one_le ((h n).trans small.le)
    _ ≤ 2 * (K * p^n) := by gcongr; exact h n
    _ = 2 * K * (1*p^n) := by ring
    _ ≤ _ := by gcongr; exact_mod_cast n1

end
end OMA.R_oeis_a094777_R1
