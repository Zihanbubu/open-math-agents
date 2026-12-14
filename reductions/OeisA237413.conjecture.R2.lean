import FormalConjectures.OEIS.«237413»

-- Reduction OeisA237413.conjecture.R2 of Ways to write $n = k + m$ with $p_k^2 - 2$, $p_m^2 - 2$, and $p_{p_m}^2 - 2$ all prime
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A prime-power correlation and a separate Lebesgue-Nagell sparsity
problem. H2 concerns all integer bases, not just primes, and does
not need the equation to have no solutions. -/
namespace OMA.R_OeisA237413_conjecture_R2
open Finset
open scoped Classical

private noncomputable abbrev P (k : ℕ) := Nat.nth Nat.Prime (k-1)

private lemma mono {i j : ℕ} (h : i ≤ j) : P i ≤ P j :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

private lemma inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (e : P i = P j) : i = j := by
  have t : i-1 = j-1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e
  omega

private lemma exception {x : ℕ} (h : IsPrimePow (x^2-2)) (b : ¬ (x^2-2).Prime) :
    ∃ y e : ℕ, 2 ≤ y ∧ 3 ≤ e ∧ Odd e ∧ x^2 = y^e+2 := by
  obtain ⟨y,e,hy,he,eq⟩ := (isPrimePow_nat_iff _).mp h
  have hh : 1 < y^e := one_lt_pow₀ hy.one_lt he.ne'
  have ne : e ≠ 1 := by rintro rfl; rw [pow_one] at eq; exact b (eq ▸ hy)
  have odd : Odd e := by
    by_contra hn
    obtain ⟨m,rfl⟩ := Nat.not_odd_iff_even.mp hn
    rw [pow_add] at eq hh
    have eq2 : x^2 = y^m * y^m + 2 := by omega
    have small : y^m < x := by nlinarith only [eq2]
    have pos : 0 < y^m := pow_pos hy.pos _
    have z := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 2
    nlinarith only [eq2, z, pos]
  have h3 : 3 ≤ e := by
    obtain ⟨k,hk⟩ := odd
    omega
  exact ⟨y,e,hy.two_le,h3,odd,by omega⟩

def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
    3*(n.sqrt / 500) < ((Ico 1 n).filter fun k =>
      IsPrimePow (P k ^ 2 - 2) ∧ IsPrimePow (P (n-k) ^ 2 - 2) ∧
        IsPrimePow (P (P (n-k)) ^ 2 - 2)).card

def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    ((range (P (P n) + 1)).filter fun x =>
      ∃ y e : ℕ, 2 ≤ y ∧ 3 ≤ e ∧ Odd e ∧ x^2 = y^e+2).card ≤ n.sqrt / 500

theorem main : H1 → H2 → type_of% @OeisA237413.conjecture := by
  intro supply sparse n hn
  let S := (Ico 1 n).filter fun k =>
      IsPrimePow (P k ^ 2 - 2) ∧ IsPrimePow (P (n-k) ^ 2 - 2) ∧
        IsPrimePow (P (P (n-k)) ^ 2 - 2)
  let bad (f : ℕ → ℕ) := S.filter fun k => ¬ ((f k)^2-2).Prime
  have mem {k} (hk : k ∈ S) : 1 ≤ k ∧ k < n := mem_Ico.mp (mem_filter.mp hk).1
  have count (f : ℕ → ℕ) (hf : Set.InjOn f S)
      (top : ∀ k ∈ S, f k ≤ P (P n))
      (good : ∀ k ∈ S, IsPrimePow ((f k)^2-2)) :
      (bad f).card ≤ n.sqrt / 500 := by
    refine le_trans ?_ (sparse n hn)
    apply card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hs,hb⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (top k hs)),
        exception (good k hs) hb⟩
    · exact hf.mono (filter_subset _ _)
  let g := fun k => P (n-k)
  let j := fun k => P (g k)
  have r : n ≤ P n := by unfold P; have := Nat.add_two_le_nth_prime (n-1); omega
  have ig : Set.InjOn g S := by
    intro k hk l hl e
    have := mem hk
    have := mem hl
    have z : n-k = n-l := inj (by omega) (by omega) e
    omega
  have a := count P (fun _ hk _ hl => inj (mem hk).1 (mem hl).1)
    (fun _ hk => mono ((mem hk).2.le.trans r)) (fun _ h => (mem_filter.mp h).2.1)
  have b := count g ig (fun _ _ => mono (le_trans (Nat.sub_le _ _) r))
    (fun _ h => (mem_filter.mp h).2.2.1)
  have c := count j (fun _ hk _ hl e => ig hk hl
    (inj (Nat.prime_nth_prime _).pos (Nat.prime_nth_prime _).pos e))
    (fun _ _ => mono (mono (Nat.sub_le _ _))) (fun _ h => (mem_filter.mp h).2.2.2)
  by_contra fail
  have sub : S ⊆ bad P ∪ bad g ∪ bad j := by
    intro k hk
    by_cases x : (P k ^ 2 - 2).Prime
    · by_cases y : (g k ^ 2 - 2).Prime
      · by_cases z : (j k ^ 2 - 2).Prime
        · exfalso
          apply fail
          unfold OeisA237413.a
          apply sum_pos' (fun _ _ => Nat.zero_le _)
          refine ⟨k,(mem_filter.mp hk).1,?_⟩
          rw [if_pos ⟨x,y,z⟩]
          decide
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hk,z⟩))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hk,y⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hk,x⟩))))
  have upper := (card_le_card sub).trans (card_union_le _ _)
  have pair := card_union_le (bad P) (bad g)
  have lower : 3*(n.sqrt / 500) < S.card := supply n hn
  omega


end OMA.R_OeisA237413_conjecture_R2
