import OMAReductions.R_oeis_a076957_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a076957_R1_H2_R1
open Finset OMA.S_oeis_a076957
open scoped Classical
noncomputable section

private def age (K m : ℕ) : ℕ :=
  ((Icc 1 K).filter fun i => ∃ j, 1 ≤ j ∧ j ≤ i ∧ m ≤ c j).card

private def missed (K : ℕ) :=
  Icc 2 K \ (Icc 1 K).image c

def H1 : Prop := ∀ m : ℕ, ∃ j, 1 ≤ j ∧ m ≤ c j

def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, B ≤ K ∧ 4 * (∑ m ∈ missed K, age K m ^ 2) < K^2

theorem unbounded : H1 := by
  intro m
  by_contra! h
  have conv : Summable (fun i : ℕ => 1 / (i : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := (m:ℝ) * ∑' i : ℕ, 1/(i:ℝ)^2)
    (fun i => ?_) (fun n => ?_)
  · simp only [Set.indicator_apply];split <;> positivity
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,← sum_filter]
  have maps : ∀ p ∈ (range n).filter Nat.Prime, p.sqrt ∈ range n := by
    intro p hp
    exact mem_range.mpr ((Nat.sqrt_le_self p).trans_lt (mem_range.mp (mem_filter.mp hp).1))
  rw [← sum_fiberwise_of_maps_to maps]
  have v := conv.sum_le_tsum (range n) (fun i _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg m))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let T := ((range n).filter Nat.Prime).filter fun p => p.sqrt = i
  have inside (p : ℕ) (hp : p ∈ T) : p ∈ (Ioo (i^2) ((i+1)^2)).filter Nat.Prime := by
    obtain ⟨a,e⟩ := mem_filter.mp hp
    have u := (mem_filter.mp a).2
    have lo := Nat.sqrt_le p
    have hi := Nat.lt_succ_sqrt' p
    rw [e] at lo hi
    have lt : i * i < p := by
      by_contra! ge
      have eq := le_antisymm lo ge
      have d : i ∣ p := ⟨i,eq.symm⟩
      rcases (Nat.dvd_prime u).mp d with t|t
      · have := u.two_le
        rw [t] at eq
        omega
      · rw [t] at eq
        nlinarith [u.two_le]
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by simpa [sq] using lt,hi⟩,u⟩
  have cnt : T.card ≤ m := by
    by_cases e : T = ∅
    · simp [e]
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr e
    have x := mem_Ioo.mp (mem_filter.mp (inside p hp)).1
    have pos : 1 ≤ i := by by_contra! l; simp [show i=0 by omega] at x;omega
    exact (card_le_card (fun {p} hp => inside p hp)).trans (h i pos).le
  calc
    _ ≤ ∑ _ ∈ T, 1/(i:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have l := (mem_Ioo.mp (mem_filter.mp (inside p hp)).1)
      have pos : 0 < i := by by_contra! q; simp [show i=0 by omega] at l;omega
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l.1.le)
    _ = (T.card:ℝ) * (1/(i:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (by positivity)

theorem main : H1 → H2 → OMA.R_oeis_a076957_R1.H2 := by
  intro unb bound m hm
  obtain ⟨j,hj,cj⟩ := unb m
  obtain ⟨K,l,s⟩ := bound (max m (2*j))
  by_contra! bad
  have mem : m ∈ missed K := by
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hm,by omega⟩,?_⟩
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact bad i (mem_Icc.mp hi).1 eq
  have g : K ≤ 2 * age K m := by
    have sub : Icc j K ⊆ (Icc 1 K).filter (fun i => ∃ u, 1 ≤ u ∧ u ≤ i ∧ m ≤ c u) := by
      intro i hi
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,j,hj,a,cj⟩
    have v : (Icc j K).card ≤ age K m := card_le_card sub
    rw [Nat.card_Icc] at v
    omega
  have a : age K m ^ 2 ≤ ∑ x ∈ missed K, age K x ^ 2 :=
    single_le_sum (f := fun x => age K x ^ 2) (fun _ _ => Nat.zero_le _) mem
  nlinarith [Nat.pow_le_pow_left g 2]

end
end OMA.R_oeis_a076957_R1_H2_R1
