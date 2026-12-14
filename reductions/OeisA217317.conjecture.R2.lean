import FormalConjectures.OEIS.«217317»

-- Reduction OeisA217317.conjecture.R2 of Number of primes between $n^2$ and $n^2 + (\log_2 n)^2$
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A Chebyshev increment versus clustering of perfect powers.
The second estimate counts all bases and uses only integer endpoints.
The first keeps the real endpoint of the question. -/
namespace OMA.R_OeisA217317_conjecture_R2
open Finset
open scoped Classical

private noncomputable def U (n : ℕ) : ℕ :=
  Int.toNat ⌊(n : ℝ) ^ 2 + (Real.logb 2 n) ^ 2⌋

private lemma dyadic (k : ℕ) (hk : 8 ≤ k) : (k+1)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 2 k]; nlinarith

private lemma width (n : ℕ) (hn : 4765516 < n) :
    U n ≤ n^2+(Nat.log 2 n+1)^2 ∧ (Nat.log 2 n+1)^2 ≤ n := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h : 8 ≤ Nat.log 2 n := by
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (Nat.log 2 n).succ ≤ 8 by omega)
    omega
  refine ⟨?_,(dyadic _ h).trans (Nat.pow_log_le_self _ (by omega))⟩
  have lo : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have z := Real.logb_nonneg (by norm_num : (1:ℝ)<2) lo
  have b : Real.logb 2 (n:ℝ) < ((Nat.log 2 n + 1 : ℕ):ℝ) := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by linarith : 0<(n:ℝ))).2
    rw [Real.rpow_natCast]
    exact_mod_cast t
  unfold U
  rw [Int.toNat_le]
  apply (Int.cast_le (R:=ℝ)).mp
  refine (Int.floor_le _).trans ?_
  push_cast
  push_cast at b
  nlinarith

def H1 : Prop := ∀ n : ℕ, 4765516 < n →
    2*Real.log n < ∑ x ∈ Ioc (n^2) (U n), ArithmeticFunction.vonMangoldt x

def H2 : Prop := ∀ n : ℕ, 4765516 < n →
    ((Ioc (n^2) (n^2+(Nat.log 2 n+1)^2)).filter fun x =>
      ∃ y e : ℕ, 2 ≤ y ∧ 2 ≤ e ∧ y^e=x).card ≤ 2

theorem main : H1 → H2 → type_of% @OeisA217317.conjecture := by
  intro jump gap n hn
  have wn := width n hn
  have nonneg : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let S := Ioc (n^2) (U n)
  suffices h : ∃ p ∈ S, Nat.Prime p by
    obtain ⟨p,hp,pr⟩ := h
    obtain ⟨a,b⟩ := mem_Ioc.mp hp
    have sub : (n^2).primesLE ⊂ (U n).primesLE := by
      refine ⟨Nat.primesLE_mono (a.le.trans b),fun h => ?_⟩
      exact (not_le_of_gt a) (Nat.mem_primesLE.mp (h (Nat.mem_primesLE.mpr ⟨b,pr⟩))).1
    have lt := card_lt_card sub
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at lt
    rw [OeisA217317.a, if_neg (by omega)]
    exact Nat.sub_pos_of_lt lt
  by_contra! no
  let E := S.filter IsPrimePow
  have ex : E.card ≤ 2 := by
    refine (card_le_card ?_).trans (gap n hn)
    intro x hx
    obtain ⟨hs,hp⟩ := mem_filter.mp hx
    obtain ⟨y,e,pr,pos,eq⟩ := (isPrimePow_nat_iff _).mp hp
    have ne : e ≠ 1 := by rintro rfl; rw [pow_one] at eq; exact no x hs (eq ▸ pr)
    obtain ⟨a,b⟩ := mem_Ioc.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨a,b.trans wn.1⟩,y,e,pr.two_le,by omega,eq⟩
  apply (not_le_of_gt (jump n hn))
  change (∑ x ∈ S, ArithmeticFunction.vonMangoldt x) ≤ _
  simp_rw [ArithmeticFunction.vonMangoldt_apply]
  rw [← sum_filter]
  calc
    _ ≤ ∑ _x ∈ E, Real.log n := by
      apply sum_le_sum
      intro x hx
      have hs := (mem_filter.mp hx).1
      obtain ⟨a,b⟩ := mem_Ioc.mp hs
      have xp : 0 < x := by omega
      have sq := Nat.minFac_sq_le_self xp (no x hs)
      have mn : x.minFac ≤ n := by nlinarith
      exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos x) (by exact_mod_cast mn)
    _ = (E.card:ℝ)*Real.log n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ex) nonneg


end OMA.R_OeisA217317_conjecture_R2
