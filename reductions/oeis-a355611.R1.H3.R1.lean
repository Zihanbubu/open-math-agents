import OMAReductions.R_oeis_a355611_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a355611_R1_H3_R1
open Finset OMA.S_oeis_a355611
open scoped Classical
noncomputable section

/-- Eventually each new bit length is entered far enough above its lower
endpoint that subtracting any fixed positive offset preserves that length. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let x := a (n + 1)
    (∀ y ∈ terms n, (bin y).length < (bin x).length) →
    m < x ∧ (bin (x - m)).length = (bin x).length

/-- At arbitrarily late bit-length records, the translated block is not
a factor found exclusively across word boundaries. This is a recurrence
condition on words, with no assumption about which integers are missing. -/
def H2 : Prop :=
  ∀ m N : ℕ, 0 < m → ∃ n : ℕ, N ≤ n ∧
    let x := a (n + 1)
    (∀ y ∈ terms n, (bin y).length < (bin x).length) ∧
    ((bin (x - m)).IsInfix (concatBin (terms (n + 1))) →
      ∃ y ∈ terms (n + 1), (bin (x - m)).IsInfix (bin y))

lemma cons_terms (n : ℕ) : terms (n + 1) = a (n + 1) :: terms n := by
  rfl

lemma persist {i j m : ℕ} (h : i ≤ j) (hi : m ∈ terms i) : m ∈ terms j := by
  induction h with
  | refl => exact hi
  | step _ ih => rw [cons_terms]; exact List.mem_cons_of_mem _ ih

lemma hit {m k : ℕ} (hm : 0 < m) (hk : m ∈ terms k) :
    ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
  induction k with
  | zero => simp [terms, hm.ne'] at hk
  | succ k ih =>
    rw [cons_terms, List.mem_cons] at hk
    exact hk.elim (fun h => ⟨k + 1, by omega, h.symm⟩) ih

lemma cover (h₁ : H1) (h₂ : H2) (m : ℕ) :
    ∃ k : ℕ, ∀ t : ℕ, 0 < t → t ≤ m → t ∈ terms k := by
  induction m with
  | zero => exact ⟨0, by intros; omega⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨N, hN⟩ := h₁ (m+1) (by omega)
    obtain ⟨n, hn, hr, hf⟩ := h₂ (m+1) (max k N) (by omega)
    obtain ⟨hx, hl⟩ := hN n (by omega) hr
    let x := a (n + 1)
    have hnew : ¬ (bin (x - (m+1))).IsInfix (concatBin (terms (n+1))) := by
      intro h
      obtain ⟨y, hy, he⟩ := hf h
      rw [cons_terms, List.mem_cons] at hy
      rcases hy with rfl | hy
      · have eq := he.eq_of_length hl
        have hp : x - (m+1) ≠ 0 := by dsimp [x]; omega
        have hq : x ≠ 0 := by dsimp [x]; omega
        change bin (x - (m+1)) = bin x at eq
        simp only [bin, if_neg hp, if_neg hq, List.reverse_inj] at eq
        have := congrArg (Nat.ofDigits 2) eq
        simp only [Nat.ofDigits_digits] at this
        omega
      · exact (hr y hy).not_ge (hl ▸ he.length_le)
    have old : ∀ t : ℕ, 0 < t → t ≤ m → t ∈ terms (n+1) :=
      fun t ht htm => persist (by omega : k ≤ n+1) (hk t ht htm)
    refine ⟨n+2, fun t ht htm => ?_⟩
    rw [cons_terms, List.mem_cons]
    by_cases htm' : t ≤ m
    · exact Or.inr (old t ht htm')
    have et : t = m+1 := by omega
    subst t
    by_cases ho : m+1 ∈ terms (n+1)
    · exact Or.inr ho
    left
    let S := {j : ℕ | 0 < j ∧ j ∉ terms (n+1) ∧
      ¬ (bin (Int.natAbs ((j : ℤ) - (x : ℤ)))).IsInfix (concatBin (terms (n+1)))}
    have hm : m+1 ∈ S := by
      refine ⟨by omega, ho, ?_⟩
      have he : Int.natAbs (((m+1 : ℕ) : ℤ) - (x : ℤ)) = x - (m+1) := by omega
      rw [he]
      exact hnew
    have hs : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
    have hle : sInf S ≤ m+1 := Nat.sInf_le hm
    change m+1 = sInf S
    exact le_antisymm (by
      by_contra! hlt
      exact hs.2.1 (old _ hs.1 (by omega))) hle

theorem main : H1 → H2 → OMA.R_oeis_a355611_R1.H3 := by
  intro h₁ h₂ m hm
  change 1 ≤ m at hm
  obtain ⟨k, hk⟩ := cover h₁ h₂ m
  exact hit hm (hk m hm le_rfl)

end
end OMA.R_oeis_a355611_R1_H3_R1
