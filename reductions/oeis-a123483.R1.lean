import OMAStatements.S_oeis_a123483
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a123483_R1
open Finset OMA.S_oeis_a123483
open scoped Classical
noncomputable section

private theorem add_one (d : ℕ → ℕ) (n : ℕ) :
    (state d (n+1)).2 = insert (state d (n+1)).1 (state d n).2 := by
  rw [state]

private theorem seen_iff (d : ℕ → ℕ) (x n : ℕ) :
    x ∈ (state d n).2 ↔ ∃ i ≤ n, (state d i).1 = x := by
  induction n with
  | zero => simp [state,eq_comm]
  | succ n ih =>
    rw [add_one,mem_insert,ih]
    constructor
    · rintro (e|⟨i,h,e⟩)
      · exact ⟨n+1,le_rfl,e.symm⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,h,e⟩
      rcases Nat.eq_or_lt_of_le h with h|h
      · exact Or.inl (by rwa [h,eq_comm] at e)
      · exact Or.inr ⟨i,by omega,e⟩

private def visits (d : ℕ → ℕ) (B N : ℕ) := (range N).filter fun i => d (i+1) ≤ B

private theorem one_more (d : ℕ → ℕ) (B N : ℕ) :
    (visits (fun i => (state d i).1) B N).card ≤ B + (visits d B N).card := by
  let V := visits (fun i => (state d i).1) B N
  let U := visits d B N
  let v := fun i => (state d (i+1)).1
  have fresh (i : ℕ) (h : i ∈ V \ U) :
      0 < v i ∧ v i ≤ B ∧ v i ∉ (state d i).2 := by
    obtain ⟨m,e⟩ := mem_sdiff.mp h
    obtain ⟨g,b⟩ := mem_filter.mp m
    have lt : B < d (i+1) := lt_of_not_ge (fun k => e (mem_filter.mpr ⟨g,k⟩))
    have up : v i ≤ B := b
    refine ⟨?_,b,?_⟩ <;> unfold v at up ⊢ <;> rw [state] at up ⊢ <;>
      simp only at up ⊢ <;> split_ifs at up ⊢ <;> first | omega | tauto
  have strict (i j : ℕ) (h : j ∈ V \ U) (lt : i < j) (e : v i = v j) : False :=
    (fresh j h).2.2 ((seen_iff d _ _).2 ⟨i+1,lt,e⟩)
  have bound : (V \ U).card ≤ (Icc 1 B).card := by
    apply card_le_card_of_injOn v
    · intro i hi
      exact mem_Icc.mpr ⟨(fresh i hi).1,(fresh i hi).2.1⟩
    · intro i hi j hj e
      rcases lt_trichotomy i j with a|a|a
      · exact (strict i j hj a e).elim
      · exact a
      · exact (strict j i hi a e.symm).elim
  rw [Nat.card_Icc] at bound
  have sub : V ⊆ (V \ U) ∪ U := by
    intro i h
    by_cases u : i ∈ U
    · exact mem_union_right _ u
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,u⟩)
  change V.card ≤ B + U.card
  have z := (card_le_card sub).trans (card_union_le _ _)
  omega

-- Low-visit observation of @wzwzwz9394, note 2406744.
def H1 : Prop := ∀ B N, (visits secondOrder B N).card ≤ 3*B

theorem escape : H1 := by
  intro B N
  have x : (visits id B N).card ≤ B := by
    have t : visits id B N ⊆ range B := fun i h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card t).trans (card_range _).le
  have y : (visits recaman B N).card ≤ B + (visits id B N).card := one_more id B N
  have z : (visits secondOrder B N).card ≤ B + (visits recaman B N).card :=
    one_more recaman B N
  omega

private def attempt (i : ℕ) := secondOrder i - recaman (i+1)

private def blocked (x N : ℕ) := (range N).filter fun i =>
  attempt i = x ∧ secondOrder (i+1) ≠ x

def H2 : Prop := ∃ B : ℕ, 0 < B ∧ ∀ L : ℕ, ∃ N : ℕ,
  L < ((range N).filter fun i => attempt i ∈ Icc 1 B).card

def H3 : Prop := ∀ x : ℕ, 0 < x → ∃ C : ℕ, ∀ N : ℕ,
  (blocked x N).card ≤ C * ((blocked (x+1) N).card + 1) ∧
  (blocked (x+1) N).card ≤ C * ((blocked x N).card + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a123483.main := by
  rintro escapeBound ⟨B,_hb,many⟩ neighbor m
  by_cases hz : m = 0
  · exact ⟨0,by rw [hz];rfl⟩
  by_contra! missed
  have hm : 0 < m := by omega
  let bounded := fun x => ∃ A : ℕ, ∀ N, (blocked x N).card ≤ A
  have b : bounded m := by
    refine ⟨0,fun N => ?_⟩
    have e : blocked m N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i h
      obtain ⟨_,v,z⟩ := mem_filter.mp h
      have q : m ∉ (state recaman i).2 := by
        intro mem
        obtain ⟨j,_,e⟩ := (seen_iff recaman m i).mp mem
        exact missed j e
      change secondOrder i - recaman (i+1) = m at v
      have lt : recaman (i+1) < secondOrder i := by omega
      apply z
      unfold secondOrder at lt v ⊢
      rw [state]
      simp [v,lt,q]
    simp [e]
  have equiv (x : ℕ) (hx : 0 < x) : bounded x ↔ bounded (x+1) := by
    obtain ⟨C,hC⟩ := neighbor x hx
    constructor
    · rintro ⟨A,hA⟩
      exact ⟨C*(A+1),fun N => (hC N).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hA N) _))⟩
    · rintro ⟨A,hA⟩
      exact ⟨C*(A+1),fun N => (hC N).1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hA N) _))⟩
  have eq (x : ℕ) (hx : 1 ≤ x) : bounded x ↔ bounded 1 := by
    induction x, hx using Nat.le_induction with
    | base => exact Iff.rfl
    | succ n h ih => exact (equiv n h).symm.trans ih
  have ab (x : ℕ) (hx : x ∈ Icc 1 B) : ∃ A : ℕ, ∀ N, (blocked x N).card ≤ A :=
    (eq x (mem_Icc.mp hx).1).mpr ((eq m hm).mp b)
  choose! A hA using ab
  obtain ⟨N,hN⟩ := many (3*B + ∑ x ∈ Icc 1 B, A x)
  have incl : (range N).filter (fun i => attempt i ∈ Icc 1 B) ⊆
      visits secondOrder B N ∪ (Icc 1 B).biUnion (fun x => blocked x N) := by
    intro i hi
    obtain ⟨t,h⟩ := mem_filter.mp hi
    by_cases u : secondOrder (i+1) = attempt i
    · exact mem_union_left _ (mem_filter.mpr ⟨t,u.le.trans (mem_Icc.mp h).2⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨attempt i,h,mem_filter.mpr ⟨t,rfl,u⟩⟩)
  exact hN.not_ge (((card_le_card incl).trans (card_union_le _ _)).trans
    (Nat.add_le_add (escapeBound _ _) (card_biUnion_le.trans
      (sum_le_sum fun x hx => hA x hx N))))

end
end OMA.R_oeis_a123483_R1
