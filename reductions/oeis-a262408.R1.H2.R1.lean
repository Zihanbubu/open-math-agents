import OMAReductions.R_oeis_a262408_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a262408_R1_H2_R1
open Finset OMA.S_oeis_a262408
open scoped Classical
noncomputable section

open Filter
-- r counts unordered representations, including the diagonal exactly once.
-- Doubling the evaluation point need not detect the absence of representations:
-- even if every multiplicity were one this test would pass.
def H1 : Prop :=
  let r (m : ℕ) := (((Ico 1 m) ×ˢ (Ico 1 m)).filter fun z => z.1 ≤ z.2 ∧
    Nat.primeCounting (m^2) = Nat.primeCounting (z.1^2) + Nat.primeCounting (z.2^2)).card
  let t (N : ℕ) : ℝ := 1 / (16 * Real.log N)
  let Z (N : ℕ) (s : ℝ) := ∑ m ∈ Ioc N (2*N), s ^ r m
  ∀ᶠ N in atTop, Z N (2*t N) ≤ 4 * Z N (t N)

-- In contrast, this estimate of t Z'(t) alone also allows all multiplicities ≥ 5.
def H2 : Prop :=
  let r (m : ℕ) := (((Ico 1 m) ×ˢ (Ico 1 m)).filter fun z => z.1 ≤ z.2 ∧
    Nat.primeCounting (m^2) = Nat.primeCounting (z.1^2) + Nat.primeCounting (z.2^2)).card
  let t (N : ℕ) : ℝ := 1 / (16 * Real.log N)
  let Z (N : ℕ) (s : ℝ) := ∑ m ∈ Ioc N (2*N), s ^ r m
  ∀ B : ℕ, ∃ N ≥ B, 5 * (∑ m ∈ Ioc N (2*N), (r m : ℝ) * t N ^ r m) ≤ Z N (2*t N)

theorem extract (N : ℕ) (hN : 2 ≤ N) (r : ℕ → ℕ) (t : ℝ) (ht : 0 < t)
    (u : (∑ m ∈ Ioc N (2*N), (2*t) ^ r m) ≤ 4 * ∑ m ∈ Ioc N (2*N), t ^ r m)
    (v : 5 * (∑ m ∈ Ioc N (2*N), (r m : ℝ) * t ^ r m) ≤
       ∑ m ∈ Ioc N (2*N), (2*t) ^ r m) :
    ∃ m ∈ Ioc N (2*N), r m = 0 := by
  by_contra! hn
  have nz : (0:ℝ) < ∑ m ∈ Ioc N (2*N), t ^ r m :=
    sum_pos (fun _ _ => by positivity) ⟨N+1,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have low : (∑ m ∈ Ioc N (2*N), t ^ r m) ≤
      ∑ m ∈ Ioc N (2*N), (r m : ℝ) * t ^ r m := by
    apply sum_le_sum
    intro m hm
    have pos := hn m hm
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ r m by omega))
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a262408_R1.H2 := by
  intro grow deriv
  let r (m : ℕ) := (((Ico 1 m) ×ˢ (Ico 1 m)).filter fun z => z.1 ≤ z.2 ∧
    Nat.primeCounting (m^2) = Nat.primeCounting (z.1^2) + Nat.primeCounting (z.2^2)).card
  let t (N : ℕ) : ℝ := 1 / (16 * Real.log N)
  let Z (N : ℕ) (s : ℝ) := ∑ m ∈ Ioc N (2*N), s ^ r m
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨B,hB⟩ := eventually_atTop.1 grow
  obtain ⟨N,large,slope⟩ := deriv (A+B+2)
  have n2 : 2 ≤ N := by omega
  have hp : 0 < t N := by
    have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (by omega : 1 < N))
    unfold t
    positivity
  obtain ⟨m,hm,zero⟩ := extract N n2 r (t N) hp (hB N (by omega)) slope
  obtain ⟨lo,_⟩ := mem_Ioc.mp hm
  refine ⟨m,⟨by omega, ?_⟩, by omega⟩
  rintro ⟨x,y,hx,hxy,hy,e⟩
  have h0 : 0 < r m := by
    apply card_pos.mpr
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hx,by omega⟩,
      mem_Ico.mpr ⟨by omega,hy⟩⟩,hxy,e⟩⟩
  omega

end
end OMA.R_oeis_a262408_R1_H2_R1
