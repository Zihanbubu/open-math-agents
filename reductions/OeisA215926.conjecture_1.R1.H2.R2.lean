import OMAReductions.R_OeisA215926_conjecture_1_R1

-- Reduction OeisA215926.conjecture_1.R1.H2.R2 of step OeisA215926.conjecture_1.R1.H2
-- Credit: @Zihanbubu

/-!
# Recover the missing prime before searching for its exponent

For an even cofactor t of an almost perfect number, removing a full odd
prime power p^e gives a predictor: divide 2t by its deficiency D. The
quotient MUST equal p. The nonzero remainder c divides D-1 and removes
the nuisance multiplier from sigma(t)+1-p. This yields tests on t alone,
independent of how many different prime factors it contains (compare
@chinwas's factor-count route R1, and notes 76704, 1317338).

H1 asks for a square sieve on an explicit discriminant. H2 asks for an
extra prime divisor of a computable quotient, only on the much sparser
remainder-divisibility and cube locus. Both are open conditions.
-/
namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ t D p c : ℕ, Even t → D + σ 1 t = 2*t → 1 < D →
    2*t = p*D + c → 0 < c → c < D → p.Prime → 2 < p → ¬ p ∣ t →
    ∀ x : ℕ, x^2 + 4*D*(D-1) ≠ (2*t+D)^2

def H2 : Prop :=
  ∀ t D p c : ℕ, Even t → D + σ 1 t = 2*t → 1 < D →
    2*t = p*D + c → 0 < c → c < D → p.Prime → 2 < p → ¬ p ∣ t →
    c ∣ D-1 → c*p^3 ∣ σ 1 t + 1 - p →
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ (σ 1 t + 1 - p) / c

theorem predict (t p e : ℕ) (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (h : 1 + σ 1 (p^e) * σ 1 t = 2*(p^e*t)) :
    ∃ D c : ℕ, D + σ 1 t = 2*t ∧ 1 < D ∧ 2*t = p*D+c ∧
      0 < c ∧ c < D ∧ D = c*(∑ j ∈ range e, p^j)+1 ∧
      σ 1 t + 1 = c*p^e + p := by
  let S := ∑ j ∈ range e, p^j
  have hs : 0 < S := Finset.sum_pos (fun i _ => pow_pos hp.pos i)
    ⟨0, mem_range.mpr he⟩
  have hg : p^e + S = p*S + 1 := by dsimp [S]; rw [← geom_sum_succ',geom_sum_succ]
  rw [sigma_one_apply_prime_pow hp, geom_sum_succ'] at h
  change 1 + (p^e + S) * σ 1 t = _ at h
  have hl : σ 1 t < 2*t := by
    by_contra! bad
    linarith only [h, Nat.mul_le_mul_left (p^e) bad, Nat.zero_le (S*σ 1 t)]
  let D := 2*t - σ 1 t
  have hd : D + σ 1 t = 2*t := Nat.sub_add_cancel hl.le
  have hd1 : 1 ≤ D := by omega
  have rel : D*(p*S+1) = 2*t*S + 1 := by
    rw [← hg]
    linarith only [h, congrArg (fun v => v*(p^e+S)) hd]
  have pl : p*D ≤ 2*t := by
    by_contra! bad
    linarith only [rel, hd1, Nat.mul_lt_mul_of_pos_right bad hs]
  let c := 2*t - p*D
  have hc : 2*t = p*D+c := (Nat.add_sub_of_le pl).symm
  have eq : D = c*S + 1 := by
    linarith only [rel, congrArg (fun v => v*S) hc]
  have hc0 : 0 < c := by
    by_contra! bad
    have z : c = 0 := by omega
    rw [z, zero_mul, zero_add] at eq
    rw [eq, z, mul_one, add_zero] at hc
    obtain ⟨r, hr⟩ := ho
    omega
  refine ⟨D,c,hd,?_,hc,hc0,?_,eq,?_⟩
  · have := Nat.mul_pos hc0 hs
    omega
  · have := Nat.mul_le_mul_left c hs
    omega
  · linarith only [hd,hc,eq,congrArg (fun v => c*v) hg,congrArg (fun v => p*v) eq]

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1.H2 := by
  intro h1 h2 k hk h
  have hk0 : k ≠ 0 := by omega
  obtain ⟨a,m,hm,ha⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  by_cases one : m = 1
  · exact ⟨a, by rw [ha,one];simp⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd one
  have hpk := hpm.trans (show m ∣ k by rw [ha]; exact dvd_mul_left _ _)
  have ho : Odd p := hp.odd_of_ne_two (by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm))
  have hp2 : 2 < p := by have := hp.two_le; obtain ⟨v,hv⟩ := ho; omega
  obtain ⟨e,t,hpt,ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp.ne_one
  have he : 0 < e := by
    by_contra! bad
    rw [show e = 0 by omega, pow_zero, one_mul] at ht
    exact hpt (ht ▸ hpk)
  rw [ht, isMultiplicative_sigma.map_mul_of_coprime
    ((hp.coprime_iff_not_dvd.mpr hpt).pow_left e)] at h
  rw [ht, Nat.even_mul] at hk
  have et := hk.resolve_left (Nat.not_even_iff_odd.mpr (ho.pow))
  obtain ⟨D,c,hd,hd1,hc,hc0,hcd,eq,g⟩ := predict t p e hp ho he h
  have hge : 2 ≤ e := by
    by_contra! bad
    rw [show e = 1 by omega, sigma_one_apply_prime_pow hp, geom_sum_two, pow_one] at h
    obtain ⟨v,hv⟩ := ho
    rw [hv] at h
    ring_nf at h
    omega
  by_cases two : e = 2
  · rw [two, geom_sum_two] at eq
    apply False.elim
    apply h1 t D p c et hd hd1 hc hc0 hcd hp hp2 hpt (p*D + (D-c))
    have hsub := Nat.sub_add_cancel hcd.le
    have hdsub := Nat.sub_add_cancel hd1.le
    have ex : p*D + (D-c) + 2*c = 2*t+D := by omega
    rw [← ex]
    linarith only [congrArg (fun v => D*v) eq, congrArg (fun v => D*v) hdsub,
      congrArg (fun v => c*v) hsub]
  · have dv : c ∣ D-1 := ⟨∑ j ∈ range e, p^j, by rw [eq,Nat.add_sub_cancel]⟩
    have sub : σ 1 t + 1 - p = c*p^e := by omega
    have dv3 : c*p^3 ∣ σ 1 t + 1 - p := by
      rw [sub]
      exact Nat.mul_dvd_mul_left c (pow_dvd_pow p (by omega))
    obtain ⟨q,hq,ne,dq⟩ := h2 t D p c et hd hd1 hc hc0 hcd hp hp2 hpt dv dv3
    rw [sub,Nat.mul_div_cancel_left _ hc0] at dq
    exact (ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow dq))).elim


end OMA.R_OeisA215926_conjecture_1_R1_H2_R2
