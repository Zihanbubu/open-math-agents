import OMAStatements.S_oeis_a389793
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A389793 mentions a sufficient condition with twin primes.
-- Here both radii vary; the hypotheses count ordinary, not consecutive, primes.
namespace OMA.R_oeis_a389793_R1
open Finset OMA.S_oeis_a389793
open scoped Classical
noncomputable section

private def ends (c h : ℕ) : Prop := (c-h).Prime ∧ (c+h).Prime
private def cost (c h : ℕ) : ℕ := ((Ioo (c-h) (c+h)).filter Nat.Prime).card
private def X (k : ℕ) : ℕ := 2^(k^4)
private def boxes (a b k : ℕ) :=
  (Ico (X k) (2*X k) ×ˢ (Icc 1 (k^2) ×ˢ Icc 1 (k^2))).filter
    fun z => ends (2*a*z.1) z.2.1 ∧ ends (2*b*z.1) z.2.2

/-- Extract an indexed consecutive sum from an empty symmetric interval. -/
def H1 : Prop := ∀ c h : ℕ, 0 < h → ends c h → cost c h = 0 →
  ∃ k : ℕ, 0 < k ∧ pr k + pr (k+1) = 2*c

/-- A lower estimate for a four-prime correlation in three variables. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
  X k ≤ k^13 * (boxes a b k).card

/-- An upper estimate with one more prime, counted with multiplicity. -/
def H3 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
  k^13 * (∑ z ∈ boxes a b k, (cost (2*a*z.1) z.2.1 + cost (2*b*z.1) z.2.2)) < X k

-- Related adjacency lemma: https://github.com/lefttosolve2/open-math-agents/blob/7aba634f5ecfdb71c12d8bb614097fdb5dd205d0/proofs/oeis-a128930.R1.H1.lean#L184-L189
-- Here we use order reflection rather than counting a whole interval by induction.
theorem extract_pair : H1 := by
  rintro c h hp ⟨p,q⟩ empty
  have cl := p.two_le
  let i := Nat.count Nat.Prime (c-h)
  let j := Nat.count Nat.Prime (c+h)
  have ei : Nat.nth Nat.Prime i = c-h := Nat.nth_count p
  have ej : Nat.nth Nat.Prime j = c+h := Nat.nth_count q
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ij : i < j := mono.lt_iff_lt.mp (by rw [ei,ej]; omega)
  have eq : i+1 = j := by
    by_contra ne
    have left := mono (Nat.lt_succ_self i)
    have right := mono (show i+1 < j by omega)
    rw [ei] at left
    rw [ej] at right
    have hcost : 0 < cost c h := card_pos.mpr ⟨Nat.nth Nat.Prime (i+1),
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨left,right⟩, Nat.prime_nth_prime _⟩⟩
    omega
  refine ⟨i+1,by omega,?_⟩
  simp only [pr,Nat.add_sub_cancel]
  rw [ei,eq,ej]
  omega

private theorem obtain_pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b)
    (adj : H1) (lower : H2) (upper : H3) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
      (a:ℚ) / b = ((pr k + pr (k+1):ℕ):ℚ) / ((pr m + pr (m+1):ℕ):ℚ) := by
  obtain ⟨B,bound⟩ := upper a b ha hb ne
  obtain ⟨r,hr,dense⟩ := lower a b ha hb ne B
  specialize bound r hr
  let F := fun z : ℕ × ℕ × ℕ => cost (2*a*z.1) z.2.1 + cost (2*b*z.1) z.2.2
  obtain ⟨z,hz,nocost⟩ : ∃ z ∈ boxes a b r, F z = 0 := by
    by_contra! missed
    have cmp : (boxes a b r).card ≤ ∑ z ∈ boxes a b r, F z := by
      calc
        _ = ∑ _z ∈ boxes a b r, 1 := by simp
        _ ≤ _ := sum_le_sum fun z h => Nat.one_le_iff_ne_zero.mpr (missed z h)
    exact bound.not_ge (dense.trans (Nat.mul_le_mul_left _ cmp))
  obtain ⟨mem,both⟩ := mem_filter.mp hz
  obtain ⟨t,pair⟩ := mem_product.mp mem
  obtain ⟨l,v⟩ := mem_product.mp pair
  have tp : 0 < z.1 := lt_of_lt_of_le (show 0 < X r by unfold X; positivity) (mem_Ico.mp t).1
  obtain ⟨z1,z2⟩ := Nat.add_eq_zero_iff.mp nocost
  obtain ⟨k,kp,ke⟩ := adj _ _ (mem_Icc.mp l).1 both.1 z1
  obtain ⟨m,mp,me⟩ := adj _ _ (mem_Icc.mp v).1 both.2 z2
  refine ⟨k,m,kp,mp,?_⟩
  rw [ke,me]
  push_cast
  field_simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a389793.main := by
  intro adj lower upper r rp
  let a := r.num.natAbs
  let b := r.den
  have hp := Rat.num_pos.mpr rp
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := r.den_pos
  have h : r = (a:ℚ) / b := by
    have e : (a:ℚ) = (r.num:ℚ) := by
      have ei : (a:ℤ) = r.num := Int.natAbs_of_nonneg hp.le
      rw [← Int.cast_natCast,ei]
    rw [e]
    exact r.num_div_den.symm
  rw [h]
  by_cases eq : a = b
  · have bp : (b:ℚ) ≠ 0 := by positivity
    have pl : 0 < pr 1 := (Nat.prime_nth_prime _).pos
    refine ⟨1,1,by decide,by decide,?_⟩
    rw [eq,div_self bp,div_self (by positivity)]
  exact obtain_pair a b ha hb eq adj lower upper

end
end OMA.R_oeis_a389793_R1
