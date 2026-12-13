import FormalConjectures.OEIS.«236097»

-- Reduction OeisA236097.conjecture.R2 of Number of $0 < k < n-2$ with $p = \phi(k) + \phi(n-k)/2 + 1$ and $p_p - p \pm 1$ prime
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Distinct centers and odd prime powers. The error set does not
involve totients or even a condition on the opposite neighbor.
Index 13 is deliberately omitted: prime(13)-13 = 28 and 27 = 3^3.
The square-root budget is above the expected cost of cubes and higher
powers, and below a conjectural positive density up to logarithms. -/
namespace OMA.R_OeisA236097_conjecture_R2

private lemma high {x : ℕ} (h : ∃ q e : ℕ, q.Prime ∧ x = q^(2*e+1))
    (hx : ¬ x.Prime) : ∃ q e : ℕ, q.Prime ∧ x = q^(2*e+3) := by
  obtain ⟨q, _|e, hq, rfl⟩ := h
  · exact (hx (by simpa using hq)).elim
  · exact ⟨q,e,hq,by rw [show 2*(e+1)+1=2*e+3 by omega]⟩

private lemma idx {n k : ℕ} (hk : k ∈ Finset.Ico 1 (n-2)) :
    k.totient + (n-k).totient / 2 + 1 ≤ n := by
  have := Finset.mem_Ico.mp hk
  have h := Nat.totient_le k
  have g := Nat.totient_le (n-k)
  omega

def H1 : Prop :=
  ∀ n : ℕ, 31 < n → ∃ S : Finset ℕ, Nat.sqrt (n/10000) < S.card ∧
    ∀ c ∈ S, ∃ k ∈ Finset.Ico 1 (n-2),
      let p := k.totient + (n-k).totient / 2 + 1
      p.Prime ∧ p ≠ 13 ∧ c = Nat.nth Nat.Prime (p-1) - p ∧
        (∃ q e : ℕ, q.Prime ∧ c-1 = q^(2*e+1)) ∧
        (∃ q e : ℕ, q.Prime ∧ c+1 = q^(2*e+1))

def H2 : Prop :=
  ∀ n : ℕ, 31 < n → ∀ S : Finset ℕ,
    (∀ c ∈ S, ∃ p : ℕ, p.Prime ∧ p ≠ 13 ∧ p ≤ n ∧
      c = Nat.nth Nat.Prime (p-1) - p ∧
      ∃ q e : ℕ, q.Prime ∧ (c-1 = q^(2*e+3) ∨ c+1 = q^(2*e+3))) →
    S.card ≤ Nat.sqrt (n/10000)

theorem main : H1 → H2 → type_of% @OeisA236097.conjecture := by
  intro h1 h2 n hn
  obtain ⟨S,sz,cover⟩ := h1 n hn
  by_contra bad
  apply (not_le_of_gt sz)
  apply h2 n hn S
  intro c hc
  obtain ⟨k,hk,hp,ne,eq,hL,hR⟩ := cover c hc
  refine ⟨_,hp,ne,idx hk,eq,?_⟩
  by_cases left : (c-1).Prime
  · by_cases right : (c+1).Prime
    · apply False.elim
      apply bad
      unfold OeisA236097.a
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨k,hk,?_⟩
      dsimp only
      rw [← eq, if_pos ⟨hp,left,right⟩]
      exact Nat.one_pos
    · obtain ⟨q,e,hq,he⟩ := high hR right
      exact ⟨q,e,hq,Or.inr he⟩
  · obtain ⟨q,e,hq,he⟩ := high hL left
    exact ⟨q,e,hq,Or.inl he⟩


end OMA.R_OeisA236097_conjecture_R2
