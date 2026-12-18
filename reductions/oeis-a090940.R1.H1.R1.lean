import OMAReductions.R_oeis_a090940_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a090940_R1_H1_R1
open Finset OMA.S_oeis_a090940
open scoped Classical
noncomputable section

-- The affine pair obstruction was noted by @PetrouilFan on the step board.
private lemma bound_entry {p : ℕ} {l : List ℕ} (h : p ∈ l) : p ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with h|h
    · omega
    · have := ih h
      omega

/-- A finite packing estimate, independent of primality and of the recursion. -/
def H1 : Prop :=
  ∀ l : List ℕ, l ≠ [] → l.Nodup → (∀ p ∈ l, 2 < p ∧ Odd p) →
    l.length * (l.length + 1) < l.sum

/-- Two primes in a common progression at positions 1 and n+1.
The initial prime q lies above n+1, avoiding a fixed factor in the second form. -/
def H2 : Prop :=
  ∀ n q : ℕ, 0 < n → n + 1 < q → q.Prime →
    ∃ d : ℕ, q < d ∧ (q+2*d).Prime ∧ (q+2*(n+1)*d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090940_R1.H1 := by
  intro pack pair
  let Inv := fun l : List ℕ => l.Nodup ∧ (∀ p ∈ l, 2 < p ∧ Odd p) ∧
    (l = [] ∨ ∃ q : ℕ, q.Prime ∧ l.sum = l.length*q)
  have step (l : List ℕ) (hl : Inv l) :
      (nextTerm l).Prime ∧ nextTerm l ≠ 2 ∧ nextTerm l ∉ l ∧
      (l.length + 1) ∣ (l.sum + nextTerm l) ∧
      ((l.sum + nextTerm l) / (l.length+1)).Prime := by
    unfold nextTerm
    let S := {p : ℕ | p.Prime ∧ p ≠ 2 ∧ p ∉ l ∧
      (l.length+1) ∣ (l.sum+p) ∧ ((l.sum+p)/(l.length+1)).Prime}
    change sInf S ∈ S
    apply Nat.sInf_mem
    by_cases z : l = []
    · subst l
      exact ⟨3,by decide,by decide,by simp,by simp,by norm_num⟩
    obtain ⟨q,hq,eq⟩ := hl.2.2.resolve_left z
    have bound := pack l z hl.1 hl.2.1
    have pos : 0 < l.length := List.length_pos_iff.mpr z
    rw [eq] at bound
    obtain ⟨d,hd,hr,hp⟩ := pair l.length q pos (Nat.lt_of_mul_lt_mul_left bound) hq
    have hi : l.sum < q+2*(l.length+1)*d := by
      rw [eq]
      nlinarith [Nat.mul_le_mul_left l.length hd.le, hq.two_le]
    have fresh : q+2*(l.length+1)*d ∉ l := fun mem =>
      (not_le_of_gt hi) (bound_entry mem)
    have add : l.sum + (q+2*(l.length+1)*d) = (l.length+1)*(q+2*d) := by
      rw [eq]
      ring
    refine ⟨_,hp,by have := Nat.lt_of_mul_lt_mul_left bound; omega,fresh,⟨_,add⟩,?_⟩
    rw [add,Nat.mul_div_cancel_left _ (by omega)]
    exact hr
  have all (n : ℕ) : Inv (prefSeq n) := by
    induction n with
    | zero => simp [Inv,prefSeq]
    | succ n ih =>
      obtain ⟨hp,hne,hnew,dvd,pr⟩ := step _ ih
      rw [prefSeq]
      refine ⟨?_,?_,Or.inr ⟨_,pr,?_⟩⟩
      · rw [List.nodup_append]
        exact ⟨ih.1,by simp,by
          intro x hx y hy eq
          exact hnew ((eq.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
      · intro p hm
        rcases List.mem_append.mp hm with old|new
        · exact ih.2.1 p old
        obtain rfl := List.mem_singleton.mp new
        exact ⟨lt_of_le_of_ne hp.two_le hne.symm,hp.odd_of_ne_two hne⟩
      · simpa using (Nat.mul_div_cancel' dvd).symm
  intro n
  obtain ⟨hp,ne,fresh,_⟩ := step _ (all n)
  exact ⟨hp,ne,fresh⟩

end
end OMA.R_oeis_a090940_R1_H1_R1
