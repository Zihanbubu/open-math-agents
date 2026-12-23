import OMAReductions.R_oeis_a291051_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a291051_R1_H2_R1
open Finset OMA.S_oeis_a291051
open scoped Classical
noncomputable section

/-- Joining two disjoint prime blocks at one factor split. -/
def H1 : Prop :=
  ∀ m u v : ℕ, 0 < m → u*v = m*(m+1) →
  ∀ S T : Finset ℕ, Disjoint S T →
    (m+u) * (∏ p ∈ S, (p+1)) = (m+u+1) * ∏ p ∈ S, (p-1) →
    (m+v) * (∏ p ∈ T, (p+1)) = (m+v+1) * ∏ p ∈ T, (p-1) →
    m * (∏ p ∈ S ∪ T, (p+1)) = (m+1) * ∏ p ∈ S ∪ T, (p-1)

/-- Finite ranked splitting charts. A node stores the rank, label and leaf primes.
    No product over a prime set occurs in this hypothesis. -/
def H2 : Prop :=
  ∀ m L : ℕ, 0 < m →
  ∃ (D : Finset (ℕ × ℕ × Finset ℕ)) (h : ℕ) (S : Finset ℕ), (h,m,S) ∈ D ∧
    ∀ r x A, (r,x,A) ∈ D →
    ((2*x+1).Prime ∧ L < 2*x+1 ∧ A = {2*x+1}) ∨
    ∃ (u v i j : ℕ) (B C : Finset ℕ),
      u*v = x*(x+1) ∧ i < r ∧ j < r ∧ (i,x+u,B) ∈ D ∧ (j,x+v,C) ∈ D ∧
      Disjoint B C ∧ A = B ∪ C

theorem glue : H1 := by
  intro m u v pos uv S T dis hs ht
  have ratio : m*(m+u+1)*(m+v+1) = (m+1)*(m+u)*(m+v) := by
    nlinarith
  rw [prod_union dis, prod_union dis]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (m+u)*(m+v) by positivity)
  calc
    _ = m * ((m+u)*(∏ p ∈ S, (p+1))) * ((m+v)*∏ p ∈ T, (p+1)) := by ring
    _ = (m*(m+u+1)*(m+v+1)) * ((∏ p ∈ S, (p-1))*(∏ p ∈ T, (p-1))) := by
      rw [hs,ht]; ring
    _ = _ := by rw [ratio]; ring

private theorem block (hc : H2) (m L : ℕ) (hm : 0 < m) :
    ∃ A : Finset ℕ, (∀ p ∈ A, Nat.Prime p ∧ L < p) ∧
    m * (∏ p ∈ A, (p+1)) = (m+1) * ∏ p ∈ A, (p-1) := by
  obtain ⟨D,h,S,mem,rows⟩ := hc m L hm
  suffices walk : ∀ r x A, (r,x,A) ∈ D → 0 < x →
      (∀ p ∈ A, Nat.Prime p ∧ L < p) ∧
      x * (∏ p ∈ A, (p+1)) = (x+1) * ∏ p ∈ A, (p-1) from
    ⟨S,walk h m S mem hm⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro x A ha hx
    rcases rows r x A ha with ⟨pr,lt,rfl⟩ | ⟨u,v,i,j,B,C,uv,li,lj,b,c,dis,rfl⟩
    · refine ⟨fun p hp => (mem_singleton.mp hp).symm ▸ ⟨pr,lt⟩,?_⟩
      simp only [prod_singleton,Nat.add_sub_cancel]
      ring
    · obtain ⟨pb,eb⟩ := ih i li _ _ b (by omega)
      obtain ⟨pc,ec⟩ := ih j lj _ _ c (by omega)
      exact ⟨fun p hp => (mem_union.mp hp).elim (pb p) (pc p),glue x u v hx uv B C dis eb ec⟩

theorem main : H1 → H2 → OMA.R_oeis_a291051_R1.H2 := by
  intro _ hc n _
  suffices allPos : ∀ k : ℕ, 0 < k → ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧
      ∏ p ∈ s, (p+1) = k * ∏ p ∈ s, (p-1) from allPos n (by omega)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨∅,by simp⟩
  | succ k hk ih =>
    obtain ⟨A,pa,ea⟩ := ih
    obtain ⟨B,pb,eb⟩ := block hc k (A.sup id) hk
    have d : Disjoint A B := by
      refine disjoint_left.mpr fun p ha hb => (pb p hb).2.not_ge ?_
      exact le_sup (f:=id) ha
    refine ⟨A ∪ B,fun p hp => (mem_union.mp hp).elim (pa p) (fun h => (pb p h).1),?_⟩
    rw [prod_union d,prod_union d,ea]
    calc
      _ = (∏ p ∈ A, (p-1)) * (k * ∏ p ∈ B, (p+1)) := by ring
      _ = _ := by rw [eb]; ring

end
end OMA.R_oeis_a291051_R1_H2_R1
