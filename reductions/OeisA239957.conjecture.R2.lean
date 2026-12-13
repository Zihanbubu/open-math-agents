import FormalConjectures.OEIS.«239957»

-- Reduction OeisA239957.conjecture.R2 of Zhi-Wei Sun's Conjecture (A239957)
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
For each admissible k let I be the index of the cyclic subgroup generated
by k^2+1. Count d | I, then invert. At a random point of the cyclic group
the probability of this event is 1/d. The two error estimates below ask
for cancellation AFTER summing with Moebius weights on each side of the
hyperbola. Summing absolute errors term by term is much more costly.
No distribution law or independence assumption is used in the implication.
-/
namespace OMA.R_OeisA239957_conjecture_R2

open Finset ArithmeticFunction

private theorem cancelIndex (m a : ℕ) (ha : a ∣ m) (hne : a ≠ m) :
    (∑ d ∈ m.divisors, moebius d * (if d ∣ m / a then (1:ℤ) else 0)) = 0 := by
  by_cases hm : m = 0
  · subst m; simp
  have hdiv : m / a ∣ m := Nat.div_dvd_of_dvd ha
  have hn : m / a ≠ 1 := by
    intro h
    have he := Nat.div_mul_cancel ha
    rw [h, one_mul] at he
    exact hne he
  have hx : m / a ≠ 0 := by
    intro h
    have he := Nat.div_mul_cancel ha
    rw [h, zero_mul] at he
    exact hm he.symm
  have heq : (m.divisors.filter (fun d => d ∣ m/a)) = (m/a).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hx⟩, fun h => ⟨⟨h.1.trans hdiv,hm⟩,h.1⟩⟩
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, heq]
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hn]

private theorem vanish (p : ℕ) (hp : p.Prime) (hn : ¬ OeisA239957.A p) :
    (∑ d ∈ (p-1).divisors, moebius d *
      (∑ k ∈ range ((p-2).sqrt + 1),
        if d ∣ (p-1) / orderOf ((k : ZMod p)^2 + 1) then (1:ℤ) else 0)) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  have h := Nat.le_sqrt'.mp (Nat.le_of_lt_succ (mem_range.mp hk))
  have hlt : k^2 + 1 < p := by have := hp.two_le; omega
  have hnz : (k : ZMod p)^2 + 1 ≠ 0 := by
    have hy : ((k^2+1 : ℕ) : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
    simpa using hy
  apply cancelIndex _ _ (ZMod.orderOf_dvd_card_sub_one hnz)
  intro he
  exact hn ⟨(k : ℤ), by exact_mod_cast hlt, by simpa using he⟩

/-- Finite seed, separate from the distribution estimates. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 65536 → OeisA239957.A p

/-- A one-sided discrepancy estimate for large subgroups (small index divisors). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 65536 < p →
    let m := p-1
    let K := (p-2).sqrt + 1
    let C : ℕ → ℤ := fun d => ∑ k ∈ range K,
      if d ∣ m / orderOf ((k : ZMod p)^2 + 1) then (1:ℤ) else 0
    let M : ℤ := (K : ℤ) * ∑ d ∈ m.divisors, moebius d * ((m / d : ℕ) : ℤ)
    2 * (∑ d ∈ m.divisors.filter (fun d => d ≤ m.sqrt),
      moebius d * ((K : ℤ) * ((m / d : ℕ) : ℤ) - (m : ℤ) * C d)) < M

/-- A one-sided discrepancy estimate for small subgroups (large index divisors). -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 65536 < p →
    let m := p-1
    let K := (p-2).sqrt + 1
    let C : ℕ → ℤ := fun d => ∑ k ∈ range K,
      if d ∣ m / orderOf ((k : ZMod p)^2 + 1) then (1:ℤ) else 0
    let M : ℤ := (K : ℤ) * ∑ d ∈ m.divisors, moebius d * ((m / d : ℕ) : ℤ)
    2 * (∑ d ∈ m.divisors.filter (fun d => d > m.sqrt),
      moebius d * ((K : ℤ) * ((m / d : ℕ) : ℤ) - (m : ℤ) * C d)) < M

theorem main : H1 → H2 → H3 → type_of% @OeisA239957.conjecture := by
  intro seed lo hi p hp
  by_cases hs : p ≤ 65536
  · exact seed p hp hs
  by_contra hn
  let m := p-1
  let K := (p-2).sqrt + 1
  let C : ℕ → ℤ := fun d => ∑ k ∈ range K,
    if d ∣ m / orderOf ((k : ZMod p)^2 + 1) then (1:ℤ) else 0
  let E : ℕ → ℤ := fun d =>
    moebius d * ((K : ℤ) * ((m / d : ℕ) : ℤ) - (m : ℤ) * C d)
  let M : ℤ := (K : ℤ) * ∑ d ∈ m.divisors, moebius d * ((m / d : ℕ) : ℤ)
  have a : 2 * (∑ d ∈ m.divisors.filter (fun d => d ≤ m.sqrt), E d) < M :=
    lo p hp (by omega)
  have b : 2 * (∑ d ∈ m.divisors.filter (fun d => ¬ d ≤ m.sqrt), E d) < M := by
    simp only [not_le]
    exact hi p hp (by omega)
  have v : (∑ d ∈ m.divisors, moebius d * C d) = 0 := vanish p hp hn
  have e : (∑ d ∈ m.divisors, E d) = M := by
    calc
      _ = (∑ d ∈ m.divisors, ((K:ℤ) * (moebius d * ((m/d : ℕ) : ℤ)) -
          (m:ℤ) * (moebius d * C d))) := by
        apply sum_congr rfl
        intro d _
        dsimp only [E]
        ring
      _ = M := by rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, v, mul_zero, sub_zero]
  rw [← sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ m.sqrt) E] at e
  omega

end OMA.R_OeisA239957_conjecture_R2
