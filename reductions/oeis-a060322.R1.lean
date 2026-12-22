import OMAStatements.S_oeis_a060322
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a060322_R1
open Finset OMA.S_oeis_a060322
open scoped Classical
noncomputable section

open Filter Topology

def H1 : Prop :=
  ∀ n : ℕ,
    #{x ∈ Icc 1 (2^(n+1)) | T^[n+1] x = 1} =
    #{x ∈ Icc 1 (2^n) | T^[n] x = 1} +
    #{x ∈ Icc 1 (2^n) | T^[n] x = 1 ∧ x%3 = 2}

def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    (#{x ∈ Icc 1 (2^n) | T^[n] x = 1 ∧ x%3 = 2} : ℝ) /
    (#{x ∈ Icc 1 (2^n) | T^[n] x = 1} : ℝ)) atTop (𝓝 (1/3))

lemma within (n x : ℕ) (h : T^[n] x = 1) : 1 ≤ x ∧ x ≤ 2^n := by
  induction n generalizing x with
  | zero => simp only [Function.iterate_zero_apply] at h; simp [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have := ih _ h
    rw [pow_succ]
    unfold T at this
    split at this <;> omega

lemma countAll : H1 := by
  intro n
  let P := {y ∈ Icc 1 (2^n) | T^[n] y = 1}
  let Q := {y ∈ Icc 1 (2^n) | T^[n] y = 1 ∧ y%3 = 2}
  let E := fun y : ℕ => 2*y
  let O := fun y : ℕ => (2*y-1)/3
  have full : {x ∈ Icc 1 (2^(n+1)) | T^[n+1] x = 1} = P.image E ∪ Q.image O := by
    ext x
    rw [mem_filter,mem_union]
    have eq := Function.iterate_succ_apply T n x
    constructor
    · rintro ⟨_,h⟩
      rw [eq] at h
      have m := mem_Icc.mpr (within _ _ h)
      by_cases e : x%2 = 0
      · left
        exact mem_image.mpr ⟨T x,mem_filter.mpr ⟨m,h⟩,by simp only [E,T,if_pos e]; omega⟩
      right
      have d : T x % 3 = 2 := by simp only [T,if_neg e]; omega
      exact mem_image.mpr ⟨T x,mem_filter.mpr ⟨m,h,d⟩,by simp only [O,T,if_neg e]; omega⟩
    intro hx
    suffices h : T^[n+1] x = 1 from ⟨mem_Icc.mpr (within _ _ h),h⟩
    rw [eq]
    rcases hx with e|o
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp e
      rw [show T (E y) = y by unfold T E; split <;> omega]
      exact (mem_filter.mp hy).2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp o
    obtain ⟨_,h,d⟩ := mem_filter.mp hy
    rw [show T (O y) = y by unfold T O; split <;> omega]
    exact h
  have dis : Disjoint (P.image E) (Q.image O) := by
    apply disjoint_left.mpr
    intro x e o
    obtain ⟨y,_,rfl⟩ := mem_image.mp e
    obtain ⟨z,hz,ez⟩ := mem_image.mp o
    have := (mem_filter.mp hz).2.2
    unfold E O at ez
    omega
  have eo : Set.InjOn O ↑Q := by
    intro y hy z hz e
    have d := (mem_filter.mp hy).2.2
    have t := (mem_filter.mp hz).2.2
    unfold O at e
    omega
  rw [full,card_union_of_disjoint dis,card_image_of_injective P
    (show Function.Injective E by intro i j h; unfold E at h; omega),card_image_of_injOn eo]

lemma stepTwo (n x : ℕ) (h : T^[n] x = 1) : T^[n+2] x = 1 := by
  rw [add_comm,Function.iterate_add_apply,h]
  rfl

lemma cut (n : ℕ) :
    a (n+3) + #{x ∈ Icc 1 (2^n) | T^[n] x = 1} =
    #{x ∈ Icc 1 (2^(n+2)) | T^[n+2] x = 1} := by
  let P := {x ∈ Icc 1 (2^n) | T^[n] x = 1}
  let Q := {x ∈ Icc 1 (2^(n+2)) | T^[n+2] x = 1}
  have sub : P ⊆ Q := by
    intro x hx
    have h := stepTwo _ _ (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_Icc.mpr (within _ _ h),h⟩
  suffices h : a (n+3) = (Q \ P).card by
    rw [h]; exact card_sdiff_add_card_eq_card sub
  unfold a
  rw [show n+3-1 = n+2 by omega]
  congr 1
  ext x
  rw [Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨l,h,no⟩
    exact ⟨mem_filter.mpr ⟨l,h⟩,fun m => no n (by omega) (mem_filter.mp m).2⟩
  rintro ⟨m,no⟩
  obtain ⟨l,h⟩ := mem_filter.mp m
  refine ⟨l,h,fun i hi e => ?_⟩
  have cycle (r : ℕ) : T^[r] 1 = 1 ∨ T^[r] 1 = 2 := by
    induction r with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with a|a <;> rw [a]
      · exact Or.inr rfl
      exact Or.inl rfl
  have le : i ≤ n := by
    by_contra! b
    have : i = n+1 := by omega
    subst i
    rw [Function.iterate_succ_apply',e] at h
    exact (by decide : T 1 ≠ 1) h
  have hx : T^[n] x = 1 ∨ T^[n] x = 2 := by
    have z : T^[n] x = T^[n-i] 1 := by
      rw [← e,← Function.iterate_add_apply,Nat.sub_add_cancel le]
    rw [z]
    exact cycle _
  rcases hx with f|f
  · exact no (mem_filter.mpr ⟨mem_Icc.mpr (within _ _ f),f⟩)
  rw [add_comm,Function.iterate_add_apply,f] at h
  exact (by decide : T^[2] 2 ≠ 1) h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060322.main := by
  intro recu density
  let F (n : ℕ) := #{x ∈ Icc 1 (2^n) | T^[n] x = 1}
  let b (n : ℕ) : ℝ := F n
  have nz (n) : b n ≠ 0 := by
    have pos : 0 < F n := by
      induction n with
      | zero =>
        apply card_pos.mpr
        exact ⟨1,by simp⟩
      | succ n ih =>
        unfold F at ih ⊢
        rw [recu]
        omega
    unfold b
    exact_mod_cast pos.ne'
  have lim : Tendsto (fun n => b (n+1)/b n) atTop (𝓝 (4/3)) := by
    have val := (tendsto_const_nhds (x:=(1:ℝ))).add density
    rw [show (1:ℝ)+1/3 = 4/3 by norm_num] at val
    refine val.congr (fun n => ?_)
    have e := nz n
    unfold b F at e ⊢
    rw [recu,Nat.cast_add,add_div,div_self e]
  have first : Tendsto (fun n => (a (n+3) : ℝ)/b n) atTop (𝓝 (7/9)) := by
    have prod := ((lim.comp (tendsto_add_atTop_nat 1)).mul lim).sub
      (tendsto_const_nhds (x:=(1:ℝ)))
    rw [show (4:ℝ)/3*(4/3)-1 = 7/9 by norm_num] at prod
    refine prod.congr (fun n => ?_)
    change b (n+2)/b (n+1)*(b (n+1)/b n)-1 = _
    have c : (a (n+3) : ℝ) + b n = b (n+2) := by
      unfold b F; exact_mod_cast cut n
    rw [div_mul_div_cancel₀ (nz _),← c,add_div,div_self (nz n),add_sub_cancel_right]
  have out := ((first.comp (tendsto_add_atTop_nat 1)).mul lim).div first (by norm_num)
  rw [show (7:ℝ)/9*(4/3)/(7/9) = 4/3 by norm_num] at out
  apply (tendsto_add_atTop_iff_nat 3).mp
  refine out.congr (fun n => ?_)
  change ((a (n+4) : ℝ) / b (n+1) * (b (n+1) / b n)) / ((a (n+3) : ℝ)/b n) = _
  rw [div_mul_div_cancel₀ (nz _),div_div_div_cancel_right₀ (nz n)]

end
end OMA.R_oeis_a060322_R1
