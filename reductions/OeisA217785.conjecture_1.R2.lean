import FormalConjectures.OEIS.«217785»

-- Reduction OeisA217785.conjecture_1.R2 of Smallest integer $s > n$ such that $1 + 2s + 3s^2 + \dots + n s^{n-1}$ is prime — conjecture 1
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Weighted prime-power detection with a Pell exception.
For the higher-power cutoff compare Schinzel and Tijdeman, On the equation
y^m=P(x). For squares in degree at least three compare Siegel.
These inputs are stated separately, not assumed available in Mathlib.
The quadratic cannot use the latter input: control spacing instead.
The linear case is elementary (cf. Bazzuri-oss, board 1167278). -/
namespace OMA.R_OeisA217785_conjecture_1_R2
open OeisA217785 Finset
open scoped Classical

private lemma pell (a b y z : ℕ) (hab : a < b) (hb : b ≤ 2*a)
    (ha : a^2+2 = 3*y^2) (hc : b^2+2 = 3*z^2) : False := by
  have gap : 3*(b*y)^2 + 2*a^2 = 3*(a*z)^2 + 2*b^2 := by
    nlinarith only [congrArg (fun w => a^2*w) hc, congrArg (fun w => b^2*w) ha]
  have lt : a*z < b*y := by
    by_contra! he
    nlinarith [Nat.pow_le_pow_left he 2,
      Nat.pow_lt_pow_left hab (by decide : (2:ℕ) ≠ 0)]
  have low : 2*a*z > a*b := by
    nlinarith [Nat.mul_lt_mul_of_pos_left (show b < 2*z by nlinarith) (by omega : 0<a)]
  have bound : 2*b^2 ≤ 2*a^2 + 3*a*b := by nlinarith [Nat.mul_le_mul_left (2*b+a) hb]
  nlinarith [Nat.pow_le_pow_left (show a*z+1 ≤ b*y by omega) 2]

private lemma sep (s t y z : ℕ) (st : s < t) (ts : t ≤ 2*s)
    (h : y^2 = polyP 3 s) (k : z^2 = polyP 3 t) : False := by
  norm_num [polyP, sum_range_succ] at h k
  exact pell (3*s+1) (3*t+1) y z (by omega) (by omega) (by nlinarith) (by nlinarith)

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    Real.log (polyP n (2*X)) <
      2 * ∑ s ∈ Icc X (2*X), ArithmeticFunction.vonMangoldt (polyP n s)

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ B : ℕ, ∀ s : ℕ, B < s →
    ∀ y e : ℕ, 2 ≤ y → 3 ≤ e → y^e ≠ polyP n s

def H3 : Prop := ∀ n : ℕ, 4 ≤ n → ∃ B : ℕ, ∀ s : ℕ, B < s →
    ∀ y : ℕ, y^2 ≠ polyP n s

theorem main : H1 → H2 → H3 → type_of% @OeisA217785.conjecture_1 := by
  intro mass high sq n hn
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_cases nn : n = 2
  · subst n
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (2*B+3)
    have odd := pr.eq_two_or_odd.resolve_left (by omega)
    refine ⟨p/2, ⟨by omega, ?_⟩,by omega⟩
    have eq : polyP 2 (p/2) = p := by
      norm_num [polyP, sum_range_succ]
      omega
    rwa [eq]
  have n3 : 3 ≤ n := by omega
  obtain ⟨U,hu⟩ := high n n3
  obtain ⟨V,hv⟩ : ∃ V : ℕ, n = 3 ∨ ∀ s : ℕ, V < s → ∀ y : ℕ, y^2 ≠ polyP n s := by
    by_cases h : 4 ≤ n
    · obtain ⟨V,v⟩ := sq n h
      exact ⟨V, Or.inr v⟩
    exact ⟨0, Or.inl (by omega)⟩
  obtain ⟨X,hX,h⟩ := mass n n3 (B+U+V)
  let I := Icc X (2*X)
  suffices hz : ∃ s ∈ I, (polyP n s).Prime by
    obtain ⟨s,hs,pr⟩ := hz
    have := (mem_Icc.mp hs).1
    exact ⟨s,⟨by omega,pr⟩,by omega⟩
  by_contra! no
  let S := I.filter fun s => IsPrimePow (polyP n s)
  have special : ∀ s ∈ S, n = 3 ∧ ∃ y : ℕ, y^2 = polyP n s := by
    intro s hs
    obtain ⟨hi,hp⟩ := mem_filter.mp hs
    have := (mem_Icc.mp hi).1
    obtain ⟨y,e,pr,he,eq⟩ := (isPrimePow_nat_iff _).mp hp
    have ne : e ≠ 1 := by rintro rfl; rw [pow_one] at eq; exact no s hi (eq ▸ pr)
    have small : ¬ 3 ≤ e := fun a => hu s (by omega) y e pr.two_le a eq
    have : e = 2 := by omega
    subst e
    have low : ¬ 4 ≤ n := fun a => (hv.resolve_left (by omega)) s (by omega) y eq
    exact ⟨by omega,y,eq⟩
  have card : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hn',y,hy⟩ := special s hs
    obtain ⟨_,z,hz⟩ := special t ht
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hs).1
    obtain ⟨c,d⟩ := mem_Icc.mp (mem_filter.mp ht).1
    rw [hn'] at hy hz
    rcases lt_trichotomy s t with e|e|e
    · exact (sep s t y z e (by omega) hy hz).elim
    · exact e
    · exact (sep t s z y e (by omega) hz hy).elim
  let M := polyP n (2*X)
  have m1 : 1 ≤ M := by
    have z := single_le_sum (f:=fun k : ℕ => (k+1)*(2*X)^k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < n by omega))
    simpa [M, polyP] using z
  have m0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast m1)
  apply (not_le_of_gt h)
  simp_rw [ArithmeticFunction.vonMangoldt_apply]
  rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ _s ∈ S, Real.log M := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hi,hp⟩ := mem_filter.mp hs
      have st := (mem_Icc.mp hi).2
      have mono : polyP n s ≤ M :=
        sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left st k)
      have bound := (Nat.minFac_sq_le_self hp.pos (no s hi)).trans mono
      have hlog := Real.log_le_log (by exact_mod_cast pow_pos (Nat.minFac_pos (polyP n s)) 2 :
        (0:ℝ) < ((polyP n s).minFac:ℝ)^2) (by exact_mod_cast bound :
        ((polyP n s).minFac:ℝ)^2 ≤ (M:ℝ))
      simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
    _ = (S.card:ℝ) * Real.log M := by simp
    _ ≤ Real.log M := mul_le_of_le_one_left m0 (by exact_mod_cast card)




end OMA.R_OeisA217785_conjecture_1_R2
