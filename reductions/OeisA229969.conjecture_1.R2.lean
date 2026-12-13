import FormalConjectures.OEIS.«229969»

-- Reduction OeisA229969.conjecture_1.R2 of Ways to write $n = x + y + z$ with six linear and quadratic forms prime — conjecture 1
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A signed edge expansion for Sun's six prime conditions.

Only consider triples passing the linear tests. Weight each prime
edge by twice the bit length. The wedge estimate has no term using
all three edges. The second estimate isolates one centered cubic
correlation, allowing a loss of half the number of vertex triples.
Repeated vertices are retained, e.g. (2,2,2) for n=6. -/
namespace OMA.R_OeisA229969_conjecture_1_R2
open Finset

private lemma expand (a b c : ℤ) (hz : a*b*c=0) :
    (2*(a*b+a*c+b*c-a-b-c)+1) + (2*((a-1)*(b-1)*(c-1))+1) = 0 := by
  linear_combination 2 * hz

def H1 : Prop :=
  ∀ n : ℕ, 5 < n →
    let w : ℤ := 2 * ((n.log2 : ℤ) + 1)
    0 ≤ ∑ x ∈ Icc 1 (n/3), ∑ y ∈ Icc x ((n-x)/2),
      let z := n-x-y
      if (2*x-1).Prime ∧ (2*y-1).Prime ∧ (2*z-1).Prime then
        let a : ℤ := if (2*x*y-1).Prime then w else 0
        let b : ℤ := if (2*x*z-1).Prime then w else 0
        let c : ℤ := if (2*y*z-1).Prime then w else 0
        2*(a*b+a*c+b*c-a-b-c)+1
      else 0

def H2 : Prop :=
  ∀ n : ℕ, 5 < n →
    let w : ℤ := 2 * ((n.log2 : ℤ) + 1)
    0 < ∑ x ∈ Icc 1 (n/3), ∑ y ∈ Icc x ((n-x)/2),
      let z := n-x-y
      if (2*x-1).Prime ∧ (2*y-1).Prime ∧ (2*z-1).Prime then
        let a : ℤ := if (2*x*y-1).Prime then w else 0
        let b : ℤ := if (2*x*z-1).Prime then w else 0
        let c : ℤ := if (2*y*z-1).Prime then w else 0
        2*((a-1)*(b-1)*(c-1))+1
      else 0

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_1 := by
  intro h1 h2 n hn
  have pos := add_pos_of_nonneg_of_pos (h1 n hn) (h2 n hn)
  by_contra bad
  apply ne_of_gt pos
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro x hx
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro y hy
  dsimp only
  by_cases v : (2*x-1).Prime ∧ (2*y-1).Prime ∧ (2*(n-x-y)-1).Prime
  · rw [if_pos v, if_pos v]
    apply expand
    by_cases a : (2*x*y-1).Prime
    case neg => simp [a]
    by_cases b : (2*x*(n-x-y)-1).Prime
    case neg => simp [b]
    by_cases c : (2*y*(n-x-y)-1).Prime
    case neg => simp [c]
    exfalso
    apply bad
    unfold OeisA229969.a
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨x,hx,?_⟩
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨y,hy,?_⟩
    dsimp only
    rw [if_pos (by exact ⟨v.1,v.2.1,v.2.2,by assumption,by assumption,by assumption⟩)]
    exact Nat.one_pos
  · simp [v]


end OMA.R_OeisA229969_conjecture_1_R2
