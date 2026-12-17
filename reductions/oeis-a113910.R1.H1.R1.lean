import OMAReductions.R_oeis_a113910_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a113910_R1_H1_R1
open Finset OMA.S_oeis_a113910
open scoped Classical
noncomputable section

open ArithmeticFunction

/-- A lower bound far below the predicted linear main term. -/
def H1 : Prop := ∀ B : ℕ, ∃ N > B,
  4 * Real.sqrt (↑(N+2 : ℕ)) * (Real.log (↑(N+2 : ℕ)))^2 <
    ∑ n ∈ Ioc B N, vonMangoldt n * vonMangoldt (n+2)

/-- Total Mangoldt weight of nonprimes. -/
def H2 : Prop := ∀ M : ℕ, 1 ≤ M →
  (∑ n ∈ Ioc 0 M with ¬ n.Prime, vonMangoldt n) ≤
    2 * Real.sqrt M * Real.log M

theorem main : H1 → H2 → OMA.R_oeis_a113910_R1.H1 := by
  intro corr err
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N,hN,hc⟩ := corr B
  let M := N+2
  let L := Real.log (M:ℝ)
  let E := fun n : ℕ => if ¬n.Prime then vonMangoldt n else (0:ℝ)
  have en (n : ℕ) : 0 ≤ E n := by
    unfold E
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  have lpos : 0 ≤ L := Real.log_nonneg (by unfold M;exact_mod_cast (show 1 ≤ N+2 by omega))
  have ub (n : ℕ) (hn : 0 < n) (hm : n ≤ M) : vonMangoldt n ≤ L :=
    vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hm))
  have tot : (∑ n ∈ Ioc 0 M, E n) ≤ 2 * Real.sqrt M * L := by
    unfold E
    rw [← sum_filter]
    exact err M (by unfold M;omega)
  have left : (∑ n ∈ Ioc B N, E n) ≤ 2 * Real.sqrt M * L := by
    apply le_trans _ tot
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
      rw [mem_Ioc]
      unfold M
      omega
    · exact fun n _ _ => en n
  have right : (∑ n ∈ Ioc B N, E (n+2)) ≤ 2 * Real.sqrt M * L := by
    have inj : Set.InjOn (fun n : ℕ => n+2) ↑(Ioc B N) := by
      intro a _ b _ h
      exact Nat.add_right_cancel h
    rw [← sum_image (f := E) inj]
    apply le_trans _ tot
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      exact mem_Ioc.mpr ⟨by omega,Nat.add_le_add_right (mem_Ioc.mp hk).2 2⟩
    · exact fun n _ _ => en n
  by_contra bad
  apply hc.not_ge
  calc
    _ ≤ ∑ n ∈ Ioc B N, (E n + E (n+2))*L := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hb,hu⟩ := mem_Ioc.mp hn
      by_cases h : n.Prime
      · have h' : ¬ (n+2).Prime := fun p => bad ⟨n,⟨h,p⟩,hb⟩
        rw [mul_comm (vonMangoldt n)]
        apply mul_le_mul _ (ub n (by omega) (by unfold M;omega)) vonMangoldt_nonneg
        · exact add_nonneg (en _) (en _)
        · simp [E,h,h']
      · apply mul_le_mul _ (ub (n+2) (by omega) (by unfold M;omega)) vonMangoldt_nonneg
        · exact add_nonneg (en _) (en _)
        · have e : E n = vonMangoldt n := if_pos h
          exact e.ge.trans (le_add_of_nonneg_right (en _))
    _ ≤ 4 * Real.sqrt M * L^2 := by
      rw [← sum_mul,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_right (add_le_add left right) lpos).trans_eq (by ring)

end
end OMA.R_oeis_a113910_R1_H1_R1

