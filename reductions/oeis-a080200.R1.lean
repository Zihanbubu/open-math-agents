import OMAStatements.S_oeis_a080200
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a080200_R1
open Finset OMA.S_oeis_a080200
open scoped Classical
noncomputable section

-- The cutoff and the old translated-difference test are motivated by
-- @wzwzwz9394's note on the first 3875 terms of A005282.
/-- A bounded certificate for the initial greedy prefix. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 = 1 → StrictMonoOn f (Set.Iic 3874) → B2At f 3874 →
    (∀ r < 3874, ∀ t, f r < t → t < f (r+1) →
      ∃ i j k, i ≤ j ∧ j ≤ r ∧ k ≤ r ∧ t + f k = f i + f j) →
    ∀ d ∈ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150,
        152, 154, 156, 162, 163, 165, 170, 176, 184, 188, 198, 205, 214,
        215, 217, 220, 222, 228, 234, 235, 240, 246, 252, 255, 263, 266,
        267, 268, 274, 276, 279, 281, 287, 290, 291, 294, 297, 302} :
          Finset ℕ),
    ∀ i j, i < j → j ≤ 3874 → f j - f i ≠ d

/-- For any saturated finite prefix let x be the first hole above its maximum
in the triple difference set. Every small shift is either an old difference
or takes x back into the old triple difference set. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3873 ≤ n → ∀ f : ℕ → ℕ, f 0 = 1 →
    StrictMonoOn f (Set.Iic n) → B2At f n →
    (∀ r < n, ∀ t, f r < t → t < f (r+1) →
      ∃ i j k, i ≤ j ∧ j ≤ r ∧ k ≤ r ∧ t + f k = f i + f j) →
    ∀ x, IsLeast {t | f n < t ∧
      ¬ ∃ i j k, i ≤ j ∧ j ≤ n ∧ k ≤ n ∧ t + f k = f i + f j} x →
    ∀ d : ℕ, 1 ≤ d → d ≤ 302 →
      (∃ i j, i < j ∧ j ≤ n ∧ f j - f i = d) ∨
      (∃ i j k, i ≤ j ∧ j ≤ n ∧ k ≤ n ∧ x+d+f k = f i+f j)

lemma inc {f : ℕ → ℕ} (hf : MC f) : StrictMono f :=
  strictMono_nat_of_lt_succ (fun n => (hf.2 n).1.1)

lemma sidon {f : ℕ → ℕ} (hf : MC f) (n : ℕ) : B2At f n := by
  have h := (hf.2 n).1.2
  intro i j k l hij hj hkl hl he
  apply h i j k l hij (by omega) hkl (by omega)
  simpa [show i ≤ n by omega,hj,show k ≤ n by omega,hl] using he

lemma avoided {f : ℕ → ℕ} (hf : MC f) (n : ℕ) :
    ¬ ∃ i j k, i ≤ j ∧ j ≤ n ∧ k ≤ n ∧ f (n+1) + f k = f i + f j := by
  rintro ⟨i,j,k,hij,hj,hk,he⟩
  have := (sidon hf (n+1) k (n+1) i j (by omega) le_rfl hij (by omega)
    (by omega)).2
  omega

lemma covered {f : ℕ → ℕ} (hf : MC f) (n t : ℕ) (lo : f n < t) (hi : t < f (n+1)) :
    ∃ i j k, i ≤ j ∧ j ≤ n ∧ k ≤ n ∧ t + f k = f i + f j := by
  by_contra miss
  apply (not_le.mpr hi)
  apply (hf.2 n).2
  refine ⟨lo,?_⟩
  intro i j k l hij hj hkl hl e
  have mono := (inc hf).monotone
  by_cases hj' : j ≤ n
  · have hi' : i ≤ n := by omega
    by_cases hl' : l ≤ n
    · simp only [if_pos hj',if_pos hi',if_pos hl',if_pos (show k ≤ n by omega)] at e
      exact sidon hf n _ _ _ _ hij hj' hkl hl' e
    · simp only [if_pos hj',if_pos hi',if_neg hl'] at e
      by_cases hk : k ≤ n
      · rw [if_pos hk] at e
        exact (miss ⟨i,j,k,hij,hj',hk,by omega⟩).elim
      · rw [if_neg hk] at e
        have := mono hi'
        have := mono hj'
        omega
  · simp only [if_neg hj'] at e
    by_cases hl' : l ≤ n
    · have hk : k ≤ n := by omega
      simp only [if_pos hk,if_pos hl'] at e
      by_cases hi' : i ≤ n
      · rw [if_pos hi'] at e
        exact (miss ⟨k,l,i,hkl,hl',hi',by omega⟩).elim
      · rw [if_neg hi'] at e
        have := mono hk
        have := mono hl'
        omega
    · rw [if_neg hl'] at e
      constructor
      · by_cases hi' : i ≤ n
        · rw [if_pos hi'] at e
          by_cases hk : k ≤ n
          · rw [if_pos hk] at e
            exact (inc hf).injective (by omega : f i = f k)
          · rw [if_neg hk] at e
            have := mono hi'
            omega
        · rw [if_neg hi'] at e
          by_cases hk : k ≤ n
          · rw [if_pos hk] at e
            have := mono hk
            omega
          · omega
      · omega

lemma firstHole {f : ℕ → ℕ} (hf : MC f) (n : ℕ) :
    IsLeast {t | f n < t ∧
      ¬ ∃ i j k, i ≤ j ∧ j ≤ n ∧ k ≤ n ∧ t + f k = f i + f j} (f (n+1)) := by
  refine ⟨⟨inc hf (by omega),avoided hf n⟩,?_⟩
  intro t ht
  exact le_of_not_gt fun h => ht.2 (covered hf n _ ht.1 h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080200.main := by
  intro cert isolate f hf d hd
  rintro ⟨i,j,hij,he⟩
  have mono := inc hf
  have sat (k : ℕ) : ∀ r < k, ∀ t, f r < t → t < f (r+1) →
      ∃ u v w, u ≤ v ∧ v ≤ r ∧ w ≤ r ∧ t + f w = f u + f v :=
    fun r _ t => covered hf r t
  by_cases hj : j ≤ 3874
  · exact cert f hf.1 (mono.strictMonoOn _) (sidon hf _) (sat _) d hd i j hij hj he
  have top : d ≤ 302 := by
    simp only [mem_insert,mem_singleton] at hd
    omega
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  let gap := f (n+2) - f (n+1)
  have small : gap ≤ 302 := by
    have := mono.monotone (show i ≤ n+1 by omega)
    unfold gap
    omega
  have pos : 1 ≤ gap := by
    have := mono (show n+1 < n+2 by omega)
    unfold gap
    omega
  have eg : f (n+1) + gap = f (n+2) :=
    Nat.add_sub_of_le (mono.monotone (by omega))
  have move : f (n+1+1) = f (n+2) := rfl
  rcases isolate n (by omega) f hf.1 (mono.strictMonoOn _) (sidon hf _) (sat _)
      _ (firstHole hf n) gap pos small with old|hit
  · obtain ⟨u,v,hu,hv,e⟩ := old
    have := mono hu
    exact avoided hf (n+1) ⟨v,n+1,u,by omega,le_rfl,by omega,by omega⟩
  · obtain ⟨u,v,w,h₁,h₂,h₃,e⟩ := hit
    exact avoided hf (n+1) ⟨u,v,w,h₁,by omega,by omega,by omega⟩

end
end OMA.R_oeis_a080200_R1
