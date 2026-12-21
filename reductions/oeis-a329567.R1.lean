import OMAStatements.S_oeis_a329567
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a329567_R1
open Finset OMA.S_oeis_a329567
open scoped Classical
noncomputable section

-- See also @minimumnz's one-site idea for the different window in A329574.
/-- Supply one new value for a fixed finite mask on at most five old values.
The required prime shifts have offsets one and (sometimes) three. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ f : ℕ → ℕ, (∀ i < n, f i % 2 = i % 2) →
    (∀ i j : ℕ, i < j → j < n → f i < f j) →
    ∃ y : ℕ, y % 2 = n % 2 ∧ (∀ i < n, f i < y) ∧
      ∀ i < n, n ≤ i+5 → ((f i+y).Prime ↔ n = i+1 ∨ (n = i+3 ∧ n%3 ≠ 0))

/-- A local matching test on the actual trajectory, independent of any
hypothesis about extending a modified infinite word. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m < a n ∧
    ∀ j : ℕ, j ≠ n → j ≤ n+5 → n ≤ j+5 → ((a j+m).Prime ↔ (a j+a n).Prime)

lemma mask (n : ℕ) :
    ((range 6 ×ˢ range 6).filter fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (n+p.2 = n+p.1+1 ∨ (n+p.2 = n+p.1+3 ∧ (n+p.2)%3 ≠ 0))).card = 7 := by
  simp_rw [show ∀ j i : ℕ, n+j = n+i+1 ↔ j = i+1 by intros; omega,
    show ∀ j i : ℕ, n+j = n+i+3 ↔ j = i+3 by intros; omega]
  let r := n%3
  have rlt : r < 3 := Nat.mod_lt _ (by omega)
  have rr (i : ℕ) : (n+i)%3 = (r+i)%3 := by
    exact (Nat.mod_add_mod n 3 i).symm
  simp_rw [rr]
  generalize r = s at rlt ⊢
  interval_cases s <;> decide

lemma model (get : H1) : ∃ f, Valid f := by
  let S := fun (n : ℕ) (f : ℕ → ℕ) =>
    {y : ℕ | y%2 = n%2 ∧ (∀ i < n, f i < y) ∧
      ∀ i < n, n ≤ i+5 → ((f i+y).Prime ↔ n = i+1 ∨ (n = i+3 ∧ n%3 ≠ 0))}
  let F : (n : ℕ) → ((i : ℕ) → i < n → ℕ) → ℕ := fun n prev =>
    sInf (S n (fun j => if hj : j < n then prev j hj else 0))
  let f : ℕ → ℕ := Nat.lt_wfRel.wf.fix F
  have eq (n : ℕ) : f n = F n (fun i _ => f i) := WellFounded.fix_eq _ _ n
  have live (n : ℕ) : f n ∈ S n f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have ne : (S n f).Nonempty := get n f (fun i hi => (ih i hi).1)
        (fun i j ij hj => (ih j hj).2.1 i ij)
      have same : S n (fun j => if j < n then f j else 0) = S n f := by
        ext y
        simp only [S,Set.mem_ofPred_eq]
        constructor <;> rintro ⟨a,b,c⟩ <;> refine ⟨a,?_,?_⟩
        · intro i hi; simpa [hi] using b i hi
        · intro i hi le; simpa [hi] using c i hi le
        · intro i hi; simpa [hi] using b i hi
        · intro i hi le; simpa [hi] using c i hi le
      rw [eq n]
      simp only [F,dite_eq_ite,same]
      exact Nat.sInf_mem ne
  have mono : StrictMono f := fun i j h => (live j).2.1 i h
  refine ⟨f,mono.injective,?_⟩
  intro n
  unfold primeSums
  refine Eq.trans ?_ (mask n)
  apply congrArg Finset.card
  apply filter_congr
  intro p h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  have := mem_range.mp hj
  exact and_congr_right fun e => (live (n+p.2)).2.2 (n+p.1) (by omega) (by omega)

lemma len (n : ℕ) : (terms n).length = n := by
  induction n <;> simp_all [terms]

lemma read_at (n i : ℕ) (hi : i < n) : (terms n).getD i 0 = a i := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [terms,List.getD_append _ _ _ _ (by rw [len]; omega),ih]

lemma last (n m : ℕ) : (terms n ++ [m]).getD n 0 = m := by
  rw [List.getD_append_right _ _ _ _ (by rw [len]),len,Nat.sub_self]
  rfl

lemma continue_all (u : H1) (n : ℕ) : Extendable (terms n) := by
  induction n with
  | zero =>
    obtain ⟨f,hf⟩ := model u
    exact ⟨f,hf,by simp [terms]⟩
  | succ n ih =>
    obtain ⟨f,hf,eq⟩ := ih
    have e : {m | Extendable (terms n ++ [m])}.Nonempty := by
      refine ⟨f n,f,hf,?_⟩
      intro i hi
      simp only [List.length_append,len,List.length_singleton] at hi
      by_cases he : i = n
      · subst i; exact (last _ _).symm
      have le : i < (terms n).length := by rw [len]; omega
      rw [List.getD_append _ _ _ _ le,eq i le]
    exact Nat.sInf_mem e

lemma transfer (u : H1) (N : ℕ) :
    ∃ f, Valid f ∧ ∀ i < N, f i = a i := by
  obtain ⟨f,hg,he⟩ := continue_all u N
  exact ⟨f,hg,fun i hi => (he i (by rwa [len])).trans (read_at _ _ hi)⟩

lemma greedy_valid (u : H1) : Valid a := by
  constructor
  · intro i j e
    obtain ⟨f,hg,he⟩ := transfer u (i+j+1)
    exact hg.1 ((he i (by omega)).trans (e.trans (he j (by omega)).symm))
  intro n
  obtain ⟨f,hg,he⟩ := transfer u (n+6)
  refine Eq.trans ?_ (hg.2 n)
  unfold primeSums
  apply congrArg Finset.card
  apply filter_congr
  intro p h
  simp only [mem_product,mem_range] at h
  rw [he (n+p.1) (by omega),he (n+p.2) (by omega)]

lemma bound (n : ℕ) (g : ℕ → ℕ) (hg : Valid g) (eq : ∀ i < n, g i = a i) :
    a n ≤ g n := by
  have can : Extendable (terms n ++ [g n]) := by
    refine ⟨g,hg,?_⟩
    intro i hi
    simp only [List.length_append,len,List.length_singleton] at hi
    by_cases he : i = n
    · subst i; exact (last _ _).symm
    rw [List.getD_append _ _ _ _ (by rw [len]; omega),eq _ (by omega),read_at _ _ (by omega)]
  unfold a
  rw [terms,last]
  exact Nat.sInf_le (s := {m | Extendable (terms n ++ [m])}) can

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329567.main := by
  intro u hits
  obtain ⟨inj,counts⟩ := greedy_valid u
  refine ⟨inj,?_⟩
  intro m
  by_contra miss
  obtain ⟨n,lt,test⟩ := hits m
  let g := fun j => if j = n then m else a j
  have valid : Valid g := by
    constructor
    · intro i j e
      unfold g at e
      split_ifs at e with x y z
      · exact x.trans y.symm
      · exact (miss ⟨j,e.symm⟩).elim
      · exact (miss ⟨i,e⟩).elim
      · exact inj e
    intro t
    refine Eq.trans ?_ (counts t)
    unfold primeSums
    apply congrArg Finset.card
    apply filter_congr
    intro p h
    simp only [mem_product,mem_range] at h
    apply and_congr_right
    intro e
    unfold g
    split_ifs with x y z
    · omega
    · rw [x,add_comm m,add_comm (a n)]
      exact test _ y (by omega) (by omega)
    · rw [z]
      exact test _ x (by omega) (by omega)
    · rfl
  have h := bound n g valid fun i hi => if_neg (by omega)
  exact lt.not_ge (by simpa [g] using h)

end
end OMA.R_oeis_a329567_R1
