import OMAReductions.R_OeisA181391_conjecture_R1

-- Credit: @Zihanbubu
-- The return-gap perspective also appears in pRizz's note 1265377.
-- Compare a single lag against the next octave, using the SAME symbol cutoff.
namespace OMA.R_OeisA181391_conjecture_R1_H2_R2
open OeisA181391 Finset

theorem memory (i n : ℕ) (lt : i < n)
    (clean : ∀ j, i < j → j < n → a j ≠ a i) :
    (state n).lastSeen (a i) = some i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change Function.update (state n).lastSeen (a n) (some n) (a i) = _
    by_cases h : i = n
    · subst n; exact Function.update_self _ _ _
    rw [Function.update_of_ne (Ne.symm (clean n (by omega) (by omega)))]
    exact ih (by omega) (fun j h₁ h₂ => clean j h₁ (by omega))

theorem hits (m N : ℕ) (hm : 0 < m) :
    ∑ i ∈ range N, (if m ≤ 2*a i ∧ a (i+m) = a i then 1 else 0 : ℕ) ≤
      (∑ i ∈ range N, (if a (i+m+1) = m then 1 else 0 : ℕ)) +
      ∑ i ∈ range N, (if m ≤ 2*a i ∧ a (i+m) = a i then
        ((Ioo i (i+m)).filter fun j => a j = a i).card else 0) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs with h g <;> try omega
  by_cases bad : ∃ j, i < j ∧ j < i+m ∧ a j = a i
  · obtain ⟨j,hj,hk,e⟩ := bad
    have hp : 0 < ((Ioo i (i+m)).filter fun k => a k = a i).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_Ioo.mpr ⟨hj,hk⟩,e⟩⟩
    omega
  have eq := memory i (i+m) (by omega) (fun j s t e => bad ⟨j,s,t,e⟩)
  exfalso
  apply g
  change (match (state (i+m)).lastSeen (a (i+m)) with
    | some j => i+m-j
    | none => 0) = m
  rw [h.2,eq]
  simp

def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → ∃ N ∈ Icc (m^3) (m^4),
    (∑ t ∈ Ioc m (2*m), ∑ i ∈ range N, (if m ≤ 2*a i ∧ a (i+t) = a i then 1 else 0 : ℕ)) ≤
      2*m * ∑ i ∈ range N, (if m ≤ 2*a i ∧ a (i+m) = a i then 1 else 0 : ℕ)

def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → ∀ N ∈ Icc (m^3) (m^4),
    2*m * (∑ i ∈ range N, (if m ≤ 2*a i ∧ a (i+m) = a i then
        ((Ioo i (i+m)).filter fun j => a j = a i).card else 0)) <
      ∑ t ∈ Ioc m (2*m), ∑ i ∈ range N, (if m ≤ 2*a i ∧ a (i+t) = a i then 1 else 0 : ℕ)

theorem main : H1 → H2 → OMA.R_OeisA181391_conjecture_R1.H2 := by
  intro h₁ h₂ m hm
  obtain ⟨N,hN,e⟩ := h₁ m hm
  have q := lt_of_lt_of_le (h₂ m hm N hN) e
  have k := hits m N (by omega)
  by_contra! he
  simp only [if_neg (he _),sum_const_zero,zero_add] at k
  exact (not_le_of_gt q) (Nat.mul_le_mul_left _ k)

end OMA.R_OeisA181391_conjecture_R1_H2_R2
