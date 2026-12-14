import FormalConjectures.OEIS.«237348»

-- Reduction OeisA237348.conjecture_1.R2 of Ordered ways to write $n = k + m$ with $p_k + 4$ and $p_{p_m} + 4$ both prime — conjecture 1
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Two sieve levels on shifted primes and shifted prime-indexed primes.
The denominator is a product of marginal counts, absorbing dependence
on d. On the error side the other shift only has to pass the weaker
sieve. This is distinct from the prime power relaxation in R1. -/
namespace OMA.R_OeisA237348_conjecture_1_R2
open Finset
open scoped Classical

private noncomputable def left (d k : ℕ) := Nat.nth Nat.Prime (k-1) + 2*d
private noncomputable def right (d n k : ℕ) :=
  Nat.nth Nat.Prime (Nat.nth Nat.Prime (n-k-1) - 1) + 2*d
private def coarse (x : ℕ) : Prop := x < x.minFac^3
private def fine (x : ℕ) : Prop := coarse x ∧ x^3 < x.minFac^7
private def band (x : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x=p*q ∧ x^3 < p^7

private noncomputable def cnt (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  ((Ico 1 n).filter P).card
private noncomputable def mass (d n : ℕ) :=
  cnt n (fun k => coarse (left d k)) * cnt n (fun k => coarse (right d n k))

private lemma switch {x : ℕ} (pos : 0 < x) (h : fine x) (bad : ¬ x.Prime) : band x := by
  obtain ⟨c,f⟩ := h
  unfold coarse at c
  have one : x ≠ 1 := by rintro rfl; norm_num at c
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime one
  obtain ⟨q,e⟩ := Nat.minFac_dvd x
  have pq : p ≤ q := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [←sq]
    exact (Nat.minFac_sq_le_self pos bad).trans e.le
  have qp : q.Prime := by
    by_contra b
    have h2 := hp.two_le
    have l : p ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans (dvd_of_mul_left_eq _ e.symm))
    have qq := (Nat.pow_le_pow_left l 2).trans (Nat.minFac_sq_le_self (by omega) b)
    apply (not_le_of_gt c)
    change p^3 ≤ x
    rw [pow_succ',e]
    exact Nat.mul_le_mul_left _ qq
  exact ⟨p,q,hp,qp,pq,e,f⟩

def H1 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ T : ℕ, ∀ n > T,
  2*mass d n < 5*n*cnt n (fun k => fine (left d k) ∧ fine (right d n k))
def H2 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ T : ℕ, ∀ n > T,
  5*n*cnt n (fun k => band (left d k) ∧ coarse (right d n k)) ≤ mass d n
def H3 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ T : ℕ, ∀ n > T,
  5*n*cnt n (fun k => coarse (left d k) ∧ band (right d n k)) ≤ mass d n

theorem main : H1 → H2 → H3 → type_of% @OeisA237348.conjecture_1 := by
  intro h1 h2 h3 d hd
  obtain ⟨a,ha⟩ := h1 d hd
  obtain ⟨b,hb⟩ := h2 d hd
  obtain ⟨c,hc⟩ := h3 d hd
  refine ⟨a+b+c+1,by omega,?_⟩
  intro n hn
  specialize ha n (by omega)
  specialize hb n (by omega)
  specialize hc n (by omega)
  by_contra fail
  have bound : cnt n (fun k => fine (left d k) ∧ fine (right d n k)) ≤
      cnt n (fun k => band (left d k) ∧ coarse (right d n k)) +
      cnt n (fun k => coarse (left d k) ∧ band (right d n k)) := by
    unfold cnt
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro k hk
    obtain ⟨hi,l,r⟩ := mem_filter.mp hk
    obtain ⟨hk,kn⟩ := mem_Ico.mp hi
    by_cases q : (left d k).Prime
    · have bad : ¬ (right d n k).Prime :=
        fun t => fail ⟨k,n-k,hk,by omega,by omega,q,t⟩
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,l.1,switch (by unfold right; omega) r bad⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,switch (by unfold left; omega) l q,r.1⟩))
  have h := Nat.mul_le_mul_left (5*n) bound
  rw [mul_add] at h
  omega


end OMA.R_OeisA237348_conjecture_1_R2
