import FormalConjectures.OEIS.«280864»

-- Reduction OeisA280864.conjecture.R2 of The cup-of-coffee sequence
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Two transports of a singleton block end. Cf. board #55866 and #56369
(orientation of prime powers). No assumption on first appearances.
H1 is recurrence at just one base. H2 is a prohibition on an orientation
pattern, not an occurrence assertion: omitted powers pass it vacuously.
-/
namespace OMA.R_OeisA280864_conjecture_R2
open OeisA280864

def H1 : Prop :=
  ∃ a : ℕ → ℕ, FollowsRule a ∧ ∃ q : ℕ, q.Prime ∧
    ∀ B : ℕ, ∃ n > B, (a (n+1)).primeFactors = {q} ∧ q ∣ a n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∀ B : ℕ, ∃ p > B, p.Prime ∧
    ∀ T : ℕ, ∃ e : ℕ, T < p^(e+1) ∧ ∀ n : ℕ, a (n+1) = p^(e+1) → p ∣ a n

private theorem sweep {a : ℕ → ℕ} (ha : FollowsRule a) (p : ℕ)
    (ends : ∀ B : ℕ, ∃ n > B, (a (n+1)).primeFactors = {p} ∧ p ∣ a n)
    (k : ℕ) (hk : 0 < k) (avoid : ¬p ∣ k) : ∃ i, a i = k := by
  by_contra miss
  have fin := (Set.finite_Iic k).preimage (followsRule_injective ha).injOn
  obtain ⟨B, hb⟩ := fin.bddAbove
  obtain ⟨n, hn, hs, hd⟩ := ends B
  have hp : p ∈ (a n).primeFactors := by
    have hpos : 0 < a n := by
      by_cases h : n = 1
      · rw [h,ha.2.1]; decide
      · exact (ha.2.2 n (by omega)).1.1
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
      (show p ∈ (a (n+1)).primeFactors by simp [hs]), hd, hpos.ne'⟩
  have ok : Eligible (a n) (a (n+1)) k := by
    refine ⟨hk, ?_, ?_⟩
    · intro r hr
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hr
      rw [hs, Finset.mem_singleton] at h1
      exact False.elim (h2 (h1.symm ▸ hp))
    · intro r hr
      have he := (Finset.mem_inter.mp hr).1
      rw [hs, Finset.mem_singleton] at he
      rw [he]
      exact avoid
  have le : a (n+2) ≤ k :=
    (ha.2.2 (n+2) (by omega)).2.2 k ok (fun i _ e => miss ⟨i,e⟩)
  have : n+2 ≤ B := hb (show n+2 ∈ a ⁻¹' Set.Iic k from le)
  omega

theorem main : H1 → H2 → type_of% @OeisA280864.conjecture := by
  rintro ⟨a,ha,q,hq,hend⟩ h
  refine ⟨a,ha,?_⟩
  intro k hk
  obtain ⟨p,hbig,hp,test⟩ := h a ha (max q k)
  refine sweep ha p ?_ k hk (fun hd => ?_)
  · intro B
    let S := Finset.range (B+2)
    obtain ⟨e,he,he'⟩ := test (S.sup a)
    obtain ⟨j,hj⟩ := sweep ha q hend (p^(e+1)) (pow_pos hp.pos _) (by
      intro hdiv
      have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdiv)
      omega)
    have hj' : B+2 ≤ j := by
      by_contra! lt
      have := Finset.le_sup (f := a) (show j ∈ S from Finset.mem_range.mpr lt)
      omega
    cases j with
    | zero => omega
    | succ n =>
      exact ⟨n,by omega,by rw [hj,Nat.primeFactors_pow_succ,hp.primeFactors],he' n hj⟩
  · have := Nat.le_of_dvd hk hd
    omega


end OMA.R_OeisA280864_conjecture_R2
