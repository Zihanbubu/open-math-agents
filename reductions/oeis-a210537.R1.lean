import OMAStatements.S_oeis_a210537
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a210537_R1
open Finset OMA.S_oeis_a210537
open scoped Classical
noncomputable section

open Filter Topology

-- See also @vavo, note 2083678 for the factorial shift.
private theorem reserve (s : List ℕ) (x : ℕ) (m : x ∈ s) (ok : NoFullSystem s) :
    NoFullSystem ((x+(s.length+1).factorial)::s) := by
  intro N h
  let y := x+(s.length+1).factorial
  by_cases small : N ≤ s.length+1
  · obtain ⟨r,hr,a⟩ := ok N h
    have dvd := Nat.dvd_factorial (by omega : 0 < N) small
    refine ⟨r,hr,fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with e|u
    · rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,add_zero,Nat.mod_mod]
      exact a _ m
    · exact a _ u
  · by_contra! full
    let T := ((y::s).map (· % N)).toFinset
    have sub : range N ⊆ T := by
      intro r hr
      obtain ⟨z,hz,e⟩ := full r (mem_range.mp hr)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,e⟩)
    have c := (card_le_card sub).trans (List.toFinset_card_le _)
    simp at c
    omega

private theorem admiss (n : ℕ) : NoFullSystem (terms n) ∧ b n ∈ terms n := by
  induction n with
  | zero =>
    refine ⟨fun N h => ⟨(3%N+1)%N,Nat.mod_lt _ (by omega),?_⟩,by simp [terms,b]⟩
    intro x hx
    simp [terms] at hx
    subst x
    have eq : (3%N+1)%N = 4%N := by rw [Nat.mod_add_mod]
    rw [eq]
    have z : N=2 ∨ N=3 ∨ N=4 ∨ 4 < N := by omega
    rcases z with rfl|rfl|rfl|lt
    · decide
    · decide
    · decide
    · rw [Nat.mod_eq_of_lt (by omega : 3 < N),Nat.mod_eq_of_lt lt];decide
  | succ n ih =>
    let T := {x : ℕ | b n < x ∧ NoFullSystem (x::terms n)}
    have a : T.Nonempty := ⟨b n+((terms n).length+1).factorial,
      Nat.lt_add_of_pos_right (Nat.factorial_pos _),reserve _ _ ih.2 ih.1⟩
    exact ⟨(Nat.sInf_mem a).2,List.mem_cons_self⟩

private theorem mono : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := admiss n
  let T := {x : ℕ | b n < x ∧ NoFullSystem (x::terms n)}
  have a : T.Nonempty := ⟨b n+((terms n).length+1).factorial,
    Nat.lt_add_of_pos_right (Nat.factorial_pos _),reserve _ _ h.2 h.1⟩
  exact (Nat.sInf_mem a).1

private theorem extend {j n : ℕ} (le : j ≤ n) : b j ∈ terms n := by
  induction n, le using Nat.le_induction with
  | base => exact (admiss _).2
  | succ n _ ih => rw [terms];exact List.mem_cons_of_mem _ ih

private theorem cover (x n : ℕ) (lo : 3 ≤ x) (up : x ≤ b n)
    (h : NoFullSystem (x::terms n)) : ∃ j : ℕ, b j=x := by
  induction n with
  | zero =>
    have t : b 0 = 3 := rfl
    exact ⟨0,by omega⟩
  | succ n ih =>
    have a : NoFullSystem (x::terms n) := by
      intro N hn
      obtain ⟨r,hr,g⟩ := h N hn
      refine ⟨r,hr,fun y hy => g y ?_⟩
      rw [terms]
      rcases List.mem_cons.mp hy with e|m
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    by_cases s : x ≤ b n
    · exact ih s a
    refine ⟨n+1,le_antisymm ?_ up⟩
    exact Nat.sInf_le (show x ∈ {y : ℕ | b n < y ∧ NoFullSystem (y::terms n)} from
      ⟨by omega,a⟩)

def H1 : Prop := ∀ n X : ℕ, b n ≤ X ↔
  n < ((Icc 3 X).filter fun x => NoFullSystem (x::terms X)).card

theorem rank : H1 := by
  intro n X
  let S := (Icc 3 X).filter fun x => NoFullSystem (x::terms X)
  constructor
  · intro h
    have sub : (range (n+1)).image b ⊆ S := by
      intro x hx
      obtain ⟨j,m,rfl⟩ := mem_image.mp hx
      have v := (mono.monotone (show j ≤ n by have := mem_range.mp m;omega)).trans h
      have lo : 3 ≤ b j := mono.monotone (Nat.zero_le j)
      have le : j ≤ X := (mono.id_le j).trans v
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,v⟩,?_⟩
      intro N hn
      obtain ⟨r,hr,k⟩ := (admiss X).1 N hn
      refine ⟨r,hr,fun y hy => k _ ?_⟩
      rcases List.mem_cons.mp hy with rfl|a
      · exact extend le
      · exact a
    have c := card_le_card sub
    rw [card_image_of_injective _ mono.injective,card_range] at c
    exact c
  · intro h
    by_contra! high
    have sub : S ⊆ (range n).image b := by
      intro x hx
      obtain ⟨m,ok⟩ := mem_filter.mp hx
      obtain ⟨l,r⟩ := mem_Icc.mp m
      obtain ⟨j,e⟩ := cover x X l (r.trans (mono.id_le X)) ok
      exact mem_image.mpr ⟨j,mem_range.mpr (mono.lt_iff_lt.mp (by omega)),e⟩
    have z := (card_le_card sub).trans card_image_le
    rw [card_range] at z
    exact h.not_ge z

def H2 : Prop := Tendsto (fun X : ℕ =>
    (((Icc 3 X).filter fun x => NoFullSystem (x::terms X)).card:ℝ) /
    ((Nat.primeCounting X:ℝ)+1)) atTop (𝓝 1)

def H3 : Prop := ∀ y : ℝ, 0 < y →
  Tendsto (fun n : ℕ => ((Nat.primeCounting ⌊y*Nat.nth Nat.Prime n⌋₊:ℝ)+1) /
    ((n:ℝ)+1)) atTop (𝓝 y)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a210537.main := by
  intro cut density scale
  let U := fun X => ((Icc 3 X).filter fun x => NoFullSystem (x::terms X)).card
  let P := Nat.nth Nat.Prime
  have hp (n : ℕ) : (0:ℝ) < P n := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).pos
  have law (y : ℝ) (hy : 0 < y) :
      Tendsto (fun n : ℕ => (U ⌊y*P n⌋₊:ℝ)/((n:ℝ)+1)) atTop (𝓝 y) := by
    have go : Tendsto (fun n => ⌊y*P n⌋₊) atTop atTop := by
      apply tendsto_atTop.2
      intro M
      obtain ⟨K,hK⟩ := exists_nat_gt ((M:ℝ)/y)
      filter_upwards [eventually_ge_atTop K] with n hn
      have h : K ≤ P n := hn.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n)
      apply Nat.le_floor
      have v := (div_lt_iff₀ hy).mp hK
      exact v.le.trans (by rw [mul_comm y];exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hy.le)
    have h := (density.comp go).mul (scale y hy)
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    let X := ⌊y*P n⌋₊
    change (U X:ℝ)/((Nat.primeCounting X:ℝ)+1) *
        (((Nat.primeCounting X:ℝ)+1)/((n:ℝ)+1)) = (U X:ℝ)/((n:ℝ)+1)
    field_simp
  apply tendsto_order.2
  constructor
  · intro x hx
    let y := (max 0 x+1)/2
    have p : 0 < y := by unfold y;linarith [le_max_left (0:ℝ) x]
    have l : x < y := by unfold y;linarith [le_max_right (0:ℝ) x]
    have u : y < 1 := by unfold y;have := max_lt (by norm_num : (0:ℝ)<1) hx;linarith
    filter_upwards [(law y p).eventually (gt_mem_nhds u)] with n hn
    let X := ⌊y*P n⌋₊
    have h : (U X:ℝ)/((n:ℝ)+1) < 1 := hn
    have le : U X < n+1 := by
      have z := (div_lt_iff₀ (by positivity : (0:ℝ) < n+1)).mp h
      rw [one_mul] at z
      exact_mod_cast z
    have ne : ¬ b n ≤ X := fun e => (show n < U X from (cut n X).mp e).not_ge (by omega)
    have v : y*P n < b n := lt_of_not_ge fun h => ne (Nat.le_floor h)
    exact l.trans ((lt_div_iff₀ (hp n)).mpr v)
  · intro x hx
    let y := (1+x)/2
    have p : 1 < y := by unfold y;linarith
    have u : y < x := by unfold y;linarith
    filter_upwards [(law y (by linarith)).eventually (lt_mem_nhds p)] with n hn
    let X := ⌊y*P n⌋₊
    have h : 1 < (U X:ℝ)/((n:ℝ)+1) := hn
    have gt : n+1 < U X := by
      have z := (lt_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp h
      rw [one_mul] at z
      exact_mod_cast z
    have a : b n ≤ X := (cut n X).mpr (show n < U X by omega)
    have v : (b n:ℝ) ≤ y*P n := (show (b n:ℝ) ≤ X by exact_mod_cast a).trans
      (Nat.floor_le (mul_nonneg (by linarith) (hp n).le))
    exact ((div_le_iff₀ (hp n)).mpr v).trans_lt u

end
end OMA.R_oeis_a210537_R1
