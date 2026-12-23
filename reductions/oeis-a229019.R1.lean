import OMAStatements.S_oeis_a229019
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a229019_R1
open Finset OMA.S_oeis_a229019
open scoped Classical
noncomputable section

open Filter

-- Based on the window observation in @alinamuliak's notes. Neither input
-- asks for any particular position to be a meeting point.
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
  c*N ≤ ∑ j ∈ (Icc 3 N).filter Nat.Prime, ((g 3 (j-2) - g 3 (j-3) : ℕ) : ℝ)

def H2 : Prop := ∀ s : ℕ, s.Prime → 3 ≤ s → ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∃ N ≥ B,
  ∑ j ∈ (Icc 3 N).filter Nat.Prime, ((g s (j-3) - g 3 (j-3) : ℕ) : ℝ)^2 ≤ C*N

theorem spec (s i : ℕ) : IsLeast {m : ℕ | g s i < m ∧ (m.Prime ↔ (i+3).Prime)}
    (g s (i+1)) := by
  let S := {m : ℕ | g s i < m ∧ (m.Prime ↔ (i+3).Prime)}
  have ne : S.Nonempty := by
    by_cases p : (i+3).Prime
    · obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (g s i+1)
      exact ⟨q,hq,iff_of_true pr p⟩
    · exact ⟨2*(g s i+2),by omega,iff_of_false
        (Nat.not_prime_mul (by omega) (by omega)) p⟩
  rw [g]
  exact ⟨Nat.sInf_mem ne,fun m h => Nat.sInf_le h⟩

theorem ordered (s : ℕ) (hs : 3 ≤ s) (i : ℕ) : g 3 i ≤ g s i := by
  induction i with
  | zero => simpa [g] using hs
  | succ j ih =>
    exact (spec 3 j).2 ⟨lt_of_le_of_lt ih (spec s j).1.1,(spec s j).1.2⟩

theorem noCross {s : ℕ} (hs : 3 ≤ s) (miss : ∀ i, g s i ≠ g 3 i) (i : ℕ) :
    g 3 (i+1) ≤ g s i := by
  by_contra! jump
  have h := (spec s i).2 ⟨jump,(spec 3 i).1.2⟩
  exact miss _ (le_antisymm h (ordered s hs _))

theorem sparse (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, (((Icc 3 N).filter Nat.Prime).card:ℝ) * C < c^2 * N := by
  have bound := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have large := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop ((Real.log 4+1)*C/c^2))
  filter_upwards [bound,large,eventually_ge_atTop 2] with N h t ge
  rw [Nat.floor_natCast] at h
  change (Real.log 4+1)*C/c^2 < Real.log N at t
  have logpos := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have small : ((Icc 3 N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
    change _ ≤ Nat.count Nat.Prime (N+1)
    rw [Nat.count_eq_card_filter_range]
    apply card_le_card
    intro x hx
    obtain ⟨e,p⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp e).2),p⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((show (((Icc 3 N).filter Nat.Prime).card:ℝ) ≤ Nat.primeCounting N by
      exact_mod_cast small).trans h) hC.le) ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ logpos]
  have u := (div_lt_iff₀ (by positivity : 0 < c^2)).mp t
  have pos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  linarith [mul_lt_mul_of_pos_right u pos]

theorem meet (speed : H1) (energy : H2) (s : ℕ) (ps : s.Prime) (hs : 3 ≤ s) :
    ∃ i, g s i = g 3 i := by
  obtain ⟨c,hc,v⟩ := speed
  obtain ⟨C,hC,f⟩ := energy s ps hs
  obtain ⟨B,hB⟩ := eventually_atTop.1 (v.and (sparse c C hc hC))
  obtain ⟨N,hN,hE⟩ := f (B+1)
  obtain ⟨hv,ht⟩ := hB N (by omega)
  let J := (Icc 3 N).filter Nat.Prime
  let r (j : ℕ) : ℝ := (g 3 (j-2) - g 3 (j-3) : ℕ)
  let d (j : ℕ) : ℝ := (g s (j-3) - g 3 (j-3) : ℕ)
  by_contra! miss
  have sq : (∑ j ∈ J, r j)^2 ≤ (∑ _j ∈ J, (1:ℝ)) * ∑ j ∈ J, (d j)^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul J (by intros; norm_num) (fun _ _ => sq_nonneg _)
    intro j hj
    have lo := (mem_Icc.mp (mem_filter.mp hj).1).1
    have e := noCross hs miss (j-3)
    rw [show j-3+1 = j-2 by omega] at e
    rw [one_mul]
    exact pow_le_pow_left₀ (by unfold r; positivity)
      (by unfold r d; exact_mod_cast Nat.sub_le_sub_right e (g 3 (j-3))) 2
  simp only [sum_const,nsmul_eq_mul,mul_one] at sq
  have m := sq.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg J.card))
  have w := (pow_le_pow_left₀ (by positivity) hv 2).trans m
  change (c*N)^2 ≤ (J.card:ℝ) * (C*N) at w
  change (J.card:ℝ)*C < c^2*N at ht
  have pos : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  linarith [mul_lt_mul_of_pos_right ht pos]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229019.main := by
  intro speed energy n hn
  let p := Nat.nth Nat.Prime (n-1)
  have high : 3 ≤ p := by
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show 1 ≤ n-1 by omega)
    rw [Nat.nth_prime_one_eq_three] at h
    exact h
  obtain ⟨j,eq⟩ := meet speed energy p (Nat.prime_nth_prime _) high
  let S := {k : ℕ | 2 ≤ k ∧ g p (k-2) = g 3 (k-2)}
  have ne : S.Nonempty := ⟨j+2,by omega,by simpa using eq⟩
  exact lt_of_lt_of_le (by decide : 0 < 2) (Nat.sInf_mem ne).1

end
end OMA.R_oeis_a229019_R1
