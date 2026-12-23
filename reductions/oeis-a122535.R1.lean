import OMAStatements.S_oeis_a122535
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a122535_R1
open Finset OMA.S_oeis_a122535
open scoped Classical
noncomputable section

private theorem div3 (i : ℕ) (hi : 4 ≤ i)
    (same : primeGap (i+1) = primeGap i) : 3 ∣ primeGap i := by
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have not3 (j : ℕ) (hj : 4 ≤ j) : ¬3 ∣ p j := by
    have lo : j ≤ p j := mono.id_le j
    have pr : (p j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact fun h => (Nat.not_prime_of_dvd_of_ne h (by decide) (ne_of_lt ((show 3 < j by omega).trans_le lo))) pr
  have h1 := not3 i hi
  have h2 := not3 (i+1) (by omega)
  have h3 := not3 (i+1+1) (by omega)
  have a : p i < p (i+1) := mono (by omega)
  have b : p (i+1) < p (i+1+1) := mono (by omega)
  change p (i+1+1)-p (i+1)=p (i+1)-p i at same
  change 3 ∣ p (i+1)-p i
  have r (u : ℕ) (h : ¬3 ∣ u) : u%3=1 ∨ u%3=2 := by omega
  rcases r _ h1 with u|u <;> rcases r _ h2 with v|v <;>
    rcases r _ h3 with w|w <;> omega

def H1 : Prop := ∀ N : ℕ, ratioCount N 1 1 ≤ 4 +
  ((range N).filter fun i => 3 ∣ primeGap i ∧ primeGap (i+1) = primeGap i).card

theorem localBarrier : H1 := by
  intro N
  let S := (range N).filter fun i => 3 ∣ primeGap i ∧ primeGap (i+1) = primeGap i
  have sub : ((range N).filter fun i => 1*primeGap (i+1)=1*primeGap i) ⊆ range 4 ∪ S := by
    intro i h
    obtain ⟨m,e⟩ := mem_filter.mp h
    simp only [one_mul] at e
    by_cases b : i < 4
    · exact mem_union_left _ (mem_range.mpr b)
    exact mem_union_right _ (mem_filter.mpr ⟨m,div3 i (by omega) e,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_range]))

def H2 : Prop := ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
  ∀ s ∈ ({(1,2),(2,3),(1,3)} : Finset (ℕ × ℕ)),
  let C := ((range N).filter fun i => 3 ∣ primeGap i ∧ primeGap (i+1) = primeGap i).card
  2*C+8+N/(2*(Nat.log 2 N)^2) < ratioCount N s.1 s.2 + ratioCount N s.2 s.1

def H3 : Prop := ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
  ∀ s ∈ ({(1,2),(2,3),(1,3)} : Finset (ℕ × ℕ)),
  Nat.dist (ratioCount N s.1 s.2) (ratioCount N s.2 s.1) ≤ N/(2*(Nat.log 2 N)^2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a122535.main := by
  rintro cap ⟨L,even⟩ ⟨M,odd⟩
  refine ⟨L+M,fun N le => ?_⟩
  have both (s : ℕ × ℕ) (h : s ∈ ({(1,2),(2,3),(1,3)} : Finset (ℕ × ℕ))) :
      ratioCount N 1 1 < ratioCount N s.1 s.2 ∧
      ratioCount N 1 1 < ratioCount N s.2 s.1 := by
    have b := even N (by omega) s h
    have d := odd N (by omega) s h
    have c := cap N
    dsimp only at b
    unfold Nat.dist at d
    omega
  have a := both (1,2) (by decide)
  have b := both (2,3) (by decide)
  have c := both (1,3) (by decide)
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.1
  · exact a.2
  · exact b.2
  · exact b.1
  · exact c.1
  · exact c.2

end
end OMA.R_oeis_a122535_R1
