import FormalConjectures.OEIS.«238224»

-- Reduction OeisA238224.conjecture.R2 of Pairs $\{j, k\}$ with $0 < j < k \le n$, $k \equiv 1 \pmod j$, and $\pi(jn) \mid \pi(kn)$
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A two-band Fourier criterion for A238224.

On rows j >= 5 isolate the nontrivial characters of order dividing
six. Their normalized sum only sees residues modulo gcd(6,D), D=pi(jn).
One task is a signed discrepancy estimate for those small moduli.
The other concerns the complementary exponential sums (including the
zero frequency, i.e. the expected mass). Both allow cancellation
across rows. The convention D-1+1 avoids a zero modulus off the grid.
Orthogonality as in Mathlib.Analysis.Fourier.ZMod. -/
namespace OMA.R_OeisA238224_conjecture_R2
open Finset AddChar ZMod

private lemma cancel (d t : ℕ) [NeZero d] (h : ¬d ∣ t) :
    (∑ i : ZMod d, (stdAddChar ((t : ZMod d) * i)).re / (d : ℝ)) = 0 := by
  have ne : (t : ZMod d) ≠ 0 := mt (natCast_eq_zero_iff t d).mp h
  have z : ∑ i : ZMod d, stdAddChar ((t : ZMod d) * i) = 0 :=
    sum_eq_zero_of_ne_one (isPrimitive_stdAddChar d ne)
  rw [← Finset.sum_div, ← Complex.re_sum, z, Complex.zero_re, zero_div]

def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
    (∑ j ∈ Ico 1 n, ∑ q ∈ Icc 1 ((n-1)/j),
      let d := (j*n).primeCounting - 1 + 1
      let t := ((j*q+1)*n).primeCounting
      ∑ h ∈ (univ : Finset (ZMod d)).filter (fun h => 5 ≤ j ∧ h ≠ 0 ∧ 6*h = 0),
        (stdAddChar ((t : ZMod d) * h)).re / (d : ℝ)) > -(1/2 : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    (∑ j ∈ Ico 1 n, ∑ q ∈ Icc 1 ((n-1)/j),
      let d := (j*n).primeCounting - 1 + 1
      let t := ((j*q+1)*n).primeCounting
      ∑ h ∈ (univ : Finset (ZMod d)).filter (fun h => ¬ (5 ≤ j ∧ h ≠ 0 ∧ 6*h = 0)),
        (stdAddChar ((t : ZMod d) * h)).re / (d : ℝ)) > (1/2 : ℝ)

theorem main : H1 → H2 → type_of% @OeisA238224.conjecture := by
  intro h1 h2 n hn
  have pos := add_lt_add (h1 n hn) (h2 n hn)
  rw [neg_add_cancel, ← sum_add_distrib] at pos
  by_contra bad
  refine (ne_of_gt pos) ?_
  apply sum_eq_zero
  intro j hj
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro q hq
  have nod : ¬ (j*n).primeCounting ∣ ((j*q+1)*n).primeCounting := by
    intro dvd
    apply bad
    unfold OeisA238224.a
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨j,hj,?_⟩
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨q,hq,?_⟩
    dsimp only
    rw [if_pos dvd]
    exact Nat.one_pos
  have dn : (j*n).primeCounting ≠ 0 := by
    intro e
    have h := Nat.primeCounting_eq_zero_iff.mp e
    have le := Nat.mul_le_mul_right n (mem_Ico.mp hj).1
    omega
  dsimp only
  rw [sum_filter_add_sum_filter_not]
  apply cancel
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ (j*n).primeCounting)]


end OMA.R_OeisA238224_conjecture_R2
