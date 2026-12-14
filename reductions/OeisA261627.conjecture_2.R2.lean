import FormalConjectures.OEIS.«261627»

-- Reduction OeisA261627.conjecture_2.R2 of Primes $p$ such that $n - (p n' - 1)$ and $n + (p n' - 1)$ are both prime — conjecture 2
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! The finite cutoff comes from samuelmichelich's experiment (board
1785928), retained as an obligation. Both shifted values can be
relaxed to powers with exponent one or at least three. Charge failures
on BOTH sides injectively to one set of possible exponents. -/
namespace OMA.R_OeisA261627_conjecture_2_R2
open Finset
open scoped Classical

private def k (n p : ℕ) := p * (if n%2 = 1 then 1 else 2) - 1
private def ok (x : ℕ) : Prop := x.Prime ∨ ∃ y e : ℕ, y.Prime ∧ 3≤e ∧ y^e=x
private noncomputable def S (n : ℕ) :=
  (range (n+1)).filter fun p => p.Prime ∧ p ≤ 8*n.sqrt ∧ k n p<n ∧
    ok (n-k n p) ∧ ok (n+k n p)
private def T (n : ℕ) :=
  (range (n+1)).filter fun p => p.Prime ∧ k n p<n ∧
    (n-k n p).Prime ∧ (n+k n p).Prime

private lemma separated {n y z e : ℕ} (hn : 1500000000<n) (he : 3≤e)
    (hy : 2≤y) (lt : y<z) (lo : n≤y^e+16*n.sqrt) (hi : z^e≤n+16*n.sqrt) :
    False := by
  let t := n.sqrt
  have ht : 38000 ≤ t := Nat.le_sqrt.mpr (by omega)
  have big : t^2 ≤ y^e+16*t := (Nat.sqrt_le' n).trans lo
  have cube : (32*t)^3 < (y^e)^2 := by
    have h : 32768*t < (t-16)^2 := by
      have h' : 32768*((t-16)+16) < (t-16)^2 := by
        have low : 37984 ≤ t-16 := by omega
        nlinarith [Nat.mul_le_mul_right (t-16) low]
      simpa [Nat.sub_add_cancel (show 16≤t by omega)] using h'
    have l : (t-16)*t ≤ y^e := by rw [Nat.sub_mul, ←sq]; omega
    have m := Nat.mul_lt_mul_of_pos_right h (show 0<t^2 by positivity)
    nlinarith only [m,Nat.pow_le_pow_left l 2]
  have large : 32*t < y^(e-1) := by
    by_contra! h
    have bound : (y^e)^2 ≤ (y^(e-1))^3 := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (not_le_of_gt cube) (bound.trans (Nat.pow_le_pow_left h 3))
  have growth : y^e+y^(e-1) ≤ z^e := by
    have m := Nat.mul_le_mul (Nat.pow_le_pow_left lt.le (e-1)) lt
    rw [Nat.mul_succ,←pow_succ,←pow_succ,Nat.sub_add_cancel (by omega : 1≤e)] at m
    exact m
  omega

private lemma errorBound {n : ℕ} (hn : 1500000000<n) :
    (S n \ T n).card ≤ Nat.log 2 (2*n) + 1 := by
  let B := S n \ T n
  have tag : ∀ p ∈ B, ∃ e : ℕ, 3 ≤ e ∧ e ≤ Nat.log 2 (2*n) ∧
      ∃ y : ℕ, 2≤y ∧ n≤y^e+16*n.sqrt ∧ y^e≤n+16*n.sqrt ∧
        (y^e=n-k n p ∨ y^e=n+k n p) := by
    intro p h
    obtain ⟨s,t⟩ := mem_sdiff.mp h
    obtain ⟨i,hp,lim,l,a,b⟩ := mem_filter.mp s
    have w : k n p ≤ 16*n.sqrt := by unfold k; split <;> omega
    have key : ∃ y e : ℕ, y.Prime ∧ 3≤e ∧ (y^e=n-k n p ∨ y^e=n+k n p) := by
      rcases a with u|⟨y,e,v,w',q⟩
      · rcases b with v|⟨y,e,v,w',q⟩
        · exact (t (mem_filter.mpr ⟨i,hp,l,u,v⟩)).elim
        · exact ⟨y,e,v,w',.inr q⟩
      · exact ⟨y,e,v,w',.inl q⟩
    obtain ⟨y,e,pr,he,eq⟩ := key
    have high := (Nat.pow_le_pow_left pr.two_le e).trans (show y^e ≤ 2*n by omega)
    exact ⟨e,he,Nat.le_log_of_pow_le (by decide) high,y,pr.two_le,by omega,by omega,eq⟩
  choose! f h using tag
  rw [←card_range (Nat.log 2 (2*n)+1)]
  apply card_le_card_of_injOn f
  · intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (h p hp).2.1)
  intro p hp q hq eq
  obtain ⟨he,_,y,hy,l,u,a⟩ := h p hp
  have g := h q hq
  rw [←eq] at g
  obtain ⟨_,_,z,hz,l',u',b⟩ := g
  have yz : y=z := by
    rcases lt_trichotomy y z with lt|eq'|gt
    · exact (separated hn he hy lt l u').elim
    · exact eq'
    · exact (separated hn he hz gt l' u).elim
  rw [←yz] at b
  have pp := (mem_filter.mp (mem_sdiff.mp hp).1).2.1.two_le
  have qq := (mem_filter.mp (mem_sdiff.mp hq).1).2.1.two_le
  have kp := (mem_filter.mp (mem_sdiff.mp hp).1).2.2.2.1
  have kq := (mem_filter.mp (mem_sdiff.mp hq).1).2.2.2.1
  unfold k at a b kp kq
  by_cases par : n%2=1 <;> simp only [par, if_true, if_false] at a b kp kq <;> omega

def H1 : Prop := ∀ n : ℕ, n ≤ 1500000000 →
  (OeisA261627.a n = 1 ↔ n ∈ OeisA261627.singletons)
def H2 : Prop := ∀ n : ℕ, 1500000000 < n →
  Nat.log 2 (2*n) + 2 < (S n).card

theorem main : H1 → H2 → type_of% @OeisA261627.conjecture_2 := by
  intro small supply n
  by_cases l : n ≤ 1500000000
  · exact small n l
  have b := lt_of_not_ge l
  have e := errorBound b
  have m := supply n b
  have c : (S n).card ≤ (S n \ T n).card + (T n).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    by_cases ht : p ∈ T n
    · exact mem_union.mpr (.inr ht)
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hp,ht⟩))
  have a : OeisA261627.a n = (T n).card := rfl
  constructor
  · omega
  · simp [OeisA261627.singletons]; omega


end OMA.R_OeisA261627_conjecture_2_R2
