import OMAStatements.S_oeis_a396340
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a396340_R1
open Finset OMA.S_oeis_a396340
open scoped Classical
noncomputable section

-- Counts of marked translates, not of consecutive prime gaps.
def H1 : Prop :=
  ∀ B : ℕ, ∃ X > B, 4 * (X : ℝ) <
    (#{n ∈ Ico X (2*X) |
      2 ≤ #{d ∈ ({0,2,8} : Finset ℕ) | (n+d).Prime}} : ℝ) * (Real.log X)^2

def H2 : Prop :=
  ∃ M : ℕ, ∀ X ≥ M,
    (#{n ∈ Ico X (2*X) | (n+2).Prime ∧ (n+8).Prime} : ℝ) * (Real.log X)^2
      ≤ 4 * (X : ℝ)

lemma twin (p : ℕ) (h : 3 < p) (hp : p.Prime) :
    ¬ ∃ r : ℕ, r.Prime ∧ p < r ∧ r < p+2 := by
  rintro ⟨r,hr,l,u⟩
  have := hp.eq_two_or_odd
  have := hr.eq_two_or_odd
  omega

lemma eight (p : ℕ) (h : 3 < p) (hp : p.Prime) (hq : (p+8).Prime)
    (a : ¬ (p+2).Prime) (b : ¬ (p+6).Prime) :
    ¬ ∃ r : ℕ, r.Prime ∧ p < r ∧ r < p+8 := by
  rintro ⟨r,hr,l,u⟩
  have e := hp.eq_two_or_odd
  have f := hr.eq_two_or_odd
  have ne : r ≠ p+2 := fun he => a (he ▸ hr)
  have ne' : r ≠ p+6 := fun he => b (he ▸ hr)
  have mid : r = p+4 := by omega
  have h3 (n : ℕ) (hn : 3 < n) (pr : n.Prime) : ¬ 3 ∣ n :=
    fun d => Nat.not_prime_of_dvd_of_lt d (by decide) hn pr
  have a3 := h3 p h hp
  have b3 := h3 r (by omega) hr
  have c3 := h3 (p+8) (by omega) hq
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396340.main := by
  rintro many ⟨M,bad⟩ B
  obtain ⟨X,large,count⟩ := many (M+B+3)
  let A := {n ∈ Ico X (2*X) |
      2 ≤ #{d ∈ ({0,2,8} : Finset ℕ) | (n+d).Prime}}
  let D := {n ∈ Ico X (2*X) | (n+2).Prime ∧ (n+8).Prime}
  have nsub : ¬ A ⊆ D := by
    intro ss
    have le : (A.card : ℝ) ≤ D.card := by exact_mod_cast card_le_card ss
    exact count.not_ge ((mul_le_mul_of_nonneg_right le (sq_nonneg (Real.log X))).trans
      (bad X (by omega)))
  obtain ⟨p,ha,hd⟩ := not_subset.mp nsub
  obtain ⟨h,mask⟩ := mem_filter.mp ha
  have px := (mem_Ico.mp h).1
  have no : ¬ ((p+2).Prime ∧ (p+8).Prime) := fun z => hd (mem_filter.mpr ⟨h,z⟩)
  have hit : p.Prime ∧ ((p+2).Prime ∨ (p+8).Prime) := by
    rw [show ({0,2,8} : Finset ℕ) = insert 0 (insert 2 (insert 8 ∅)) from rfl] at mask
    by_cases a : p.Prime <;> by_cases b : (p+2).Prime <;> by_cases c : (p+8).Prime <;>
      simp only [filter_insert,filter_empty,Nat.add_zero,if_pos, a,b,c] at mask <;>
      simp_all
  obtain ⟨hp,v⟩ := hit
  by_cases l : (p+2).Prime
  · exact ⟨p,p+2,by omega,hp,l,by omega,twin p (by omega) hp,3,by
      rw [Nat.add_sub_cancel_left]; decide⟩
  have hq := v.resolve_left l
  by_cases r : (p+6).Prime
  · exact ⟨p+6,p+8,by omega,r,hq,by omega,twin (p+6) (by omega) r,3,by
      rw [show p+8-(p+6) = 2 by omega]; decide⟩
  exact ⟨p,p+8,by omega,hp,hq,by omega,eight p (by omega) hp hq l r,6,by
    rw [Nat.add_sub_cancel_left]; decide⟩

end
end OMA.R_oeis_a396340_R1
