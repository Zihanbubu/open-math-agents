import OMAStatements.S_oeis_a329573
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a329573_R1
open Finset OMA.S_oeis_a329573
open scoped Classical
noncomputable section

/-- A seed given by a graph with exactly the cross-parity edges in a band. -/
def H1 : Prop :=
  ∃ g : ℕ → ℕ, Function.Injective g ∧ (∀ i, 0 < g i) ∧
    ∀ i j, i < j → j ≤ i+6 → ((g i + g j).Prime ↔ i%2 ≠ j%2)

/-- A local match to the incidence pattern of one column, involving only
the six neighbors on each side and the proposed new value. -/
def H2 : Prop :=
  ∀ v N : ℕ, 0 < v → (∀ i < N, a (i+1) ≠ v) → ∃ k ≥ N,
    ∀ i : ℕ, i ≠ k → i ≤ k+6 → k ≤ i+6 →
      ((v + a (i+1)).Prime ↔ (a (k+1) + a (i+1)).Prime)

lemma seed (h : H1) : Extendable [] := by
  obtain ⟨g,inj,pos,band⟩ := h
  refine ⟨g,⟨inj,pos,fun n => ?_⟩,by simp⟩
  let s := (univ : Finset (Fin 7 × Fin 7)).filter fun p =>
    p.1 < p.2 ∧ p.1.val%2 ≠ p.2.val%2
  have count : s.card = 12 := by decide +kernel
  unfold primeSums
  rw [← count]
  apply congrArg Finset.card
  apply filter_congr
  intro p _
  apply and_congr_right
  intro lt
  rw [band _ _ (by omega) (by omega)]
  omega

lemma len (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih]

lemma later (k v : ℕ) (g : ℕ → ℕ) (hg : Valid g)
    (pre : ∀ i < k, g i = (terms k).getD i 0) (eq : g k = v) :
    Extendable (terms k ++ [v]) := by
  refine ⟨g,hg,fun i hi => ?_⟩
  simp only [List.length_append,List.length_singleton,len] at hi
  by_cases lt : i < k
  · rw [List.getD_append _ _ _ _ (by simpa [len] using lt),pre i lt]
  · have e : i=k := by omega
    subst i
    rw [List.getD_append_right _ _ _ _ (len k).le]
    simp [len,eq]

lemma allExt (h : H1) (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero => exact seed h
  | succ k ih =>
    obtain ⟨g,hg,pre⟩ := ih
    exact Nat.sInf_mem (s := {m | Extendable (terms k ++ [m])})
      ⟨g k,later _ _ g hg (by simpa only [len] using pre) rfl⟩

lemma prefixEntry (k i : ℕ) (lt : i < k) : (terms k).getD i 0 = a (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · subst i; simp [a]
    · rw [terms,List.getD_append _ _ _ _ (by rw [len]; omega),ih (by omega)]

lemma greedyValid (h : H1) : Valid (fun i => a (i+1)) := by
  have matchUp (k : ℕ) : ∃ g, Valid g ∧ ∀ i < k, g i = a (i+1) := by
    obtain ⟨g,hg,pre⟩ := allExt h k
    exact ⟨g,hg,fun i hi => (pre i (by rwa [len])).trans (prefixEntry k i hi)⟩
  constructor
  · intro i j eq
    obtain ⟨g,hg,p⟩ := matchUp (i+j+1)
    apply hg.1
    rw [p i (by omega),p j (by omega)]
    exact eq
  constructor
  · intro i
    obtain ⟨g,hg,p⟩ := matchUp (i+1)
    change 0 < a (i+1)
    rw [← p i (by omega)]
    exact hg.2.1 i
  intro n
  obtain ⟨g,hg,p⟩ := matchUp (n+7)
  rw [← hg.2.2 n]
  unfold primeSums
  apply congrArg Finset.card
  apply filter_congr
  intro q _
  rw [p _ (by omega),p _ (by omega)]

lemma swap (w : ℕ → ℕ) (hw : Valid w) (k v : ℕ) (hv : 0 < v)
    (miss : ∀ i, w i ≠ v)
    (edges : ∀ i : ℕ, i ≠ k → i ≤ k+6 → k ≤ i+6 →
      ((v + w i).Prime ↔ (w k + w i).Prime)) :
    Valid (fun i => if i=k then v else w i) := by
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    dsimp only at eq
    split at eq <;> split at eq
    · omega
    · exact (miss _ eq.symm).elim
    · exact (miss _ eq).elim
    · exact hw.1 eq
  · intro i
    dsimp only
    split
    · exact hv
    · exact hw.2.1 i
  · intro n
    rw [← hw.2.2 n]
    unfold primeSums
    apply congrArg Finset.card
    apply filter_congr
    intro q _
    apply and_congr_right
    intro lt
    dsimp only
    split <;> split
    · omega
    · rename_i e ne
      rw [e]
      exact edges _ ne (by omega) (by omega)
    · rename_i ne e
      rw [e,add_comm _ v,add_comm _ (w k)]
      exact edges _ ne (by omega) (by omega)
    · rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329573.main := by
  intro h g
  let w := fun i => a (i+1)
  have hw : Valid w := greedyValid h
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    exact hw.2.1 i
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have e : w (i-1) = w (j-1) := by simpa [w,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using eq
    have := hw.1 e
    omega
  · intro v hv
    change 1 ≤ v at hv
    by_contra absent
    have miss (i : ℕ) : w i ≠ v := fun e => absent ⟨i+1,by simp,e⟩
    obtain ⟨B,hB⟩ := ((Set.finite_Iic v).preimage hw.1.injOn).bddAbove
    obtain ⟨k,big,edges⟩ := g v (B+1) hv (fun i _ => miss i)
    have ex : Extendable (terms k ++ [v]) := by
      apply later k v _ (swap w hw k v hv miss edges)
      · intro i hi
        simp only [if_neg hi.ne,prefixEntry k i hi,w]
      · simp
    have small : w k ≤ v := by
      unfold w a
      rw [terms,List.getD_append_right _ _ _ _ (by simp [len])]
      simpa [len] using Nat.sInf_le (s := {m | Extendable (terms k ++ [m])}) ex
    have : k ≤ B := hB (show k ∈ w ⁻¹' Set.Iic v from small)
    omega

end
end OMA.R_oeis_a329573_R1
