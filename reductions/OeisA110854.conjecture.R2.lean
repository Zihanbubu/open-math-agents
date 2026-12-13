import FormalConjectures.OEIS.«110854»

/-!
# Two scales for overlapping prime windows
Credit: @Zihanbubu
The offset pattern is due to @MMexicann, board 2485182.
Instead of a CRT filter depending on the gap, sum over a growing
family of gaps and sieve the sixth-point incidences separately.
-/
namespace OMA.R_OeisA110854_conjecture_R2
open Finset

def H1 : Prop :=
  ∀ d : ℕ, Even d → ∀ B : ℕ, ∃ t ≥ B,
    let X : ℕ := 2^(t^4)
    let S := ((Icc X (2*X)) ×ˢ (Icc (t^2) (2*t^2))).filter fun z =>
      let x := z.1
      let r := 30*z.2
      x.Prime ∧ (x+r).Prime ∧ (x+2*r).Prime ∧ (x+3*r+d).Prime ∧ (x+4*r).Prime
    X ≤ t^19 * S.card

def H2 : Prop :=
  ∀ d : ℕ, Even d → ∃ B : ℕ, ∀ t ≥ B,
    let X : ℕ := 2^(t^4)
    let S := ((Icc X (2*X)) ×ˢ (Icc (t^2) (2*t^2))).filter fun z =>
      let x := z.1
      let r := 30*z.2
      x.Prime ∧ (x+r).Prime ∧ (x+2*r).Prime ∧ (x+3*r+d).Prime ∧ (x+4*r).Prime
    let T := fun z : ℕ × ℕ =>
      let x := z.1
      let r := 30*z.2
      (Ioo x (x+4*r)).filter fun y => y.Prime ∧ y ≠ x+r ∧ y ≠ x+2*r ∧ y ≠ x+3*r+d
    2*t^19 * (∑ z ∈ S, (T z).card) ≤ X

lemma nextPrime {i p q : ℕ} (h : Nat.nth Nat.Prime i = p)
    (lt : p < q) (hq : q.Prime)
    (gap : ∀ y : ℕ, y.Prime → p < y → y < q → False) :
    Nat.nth Nat.Prime (i+1) = q := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have e := Nat.nth_count hq
  have hle := mono.le_iff_le.mpr (show i+1 ≤ Nat.count Nat.Prime q from
    mono.lt_iff_lt.mp (by rwa [h,e]))
  rw [e] at hle
  exact hle.eq_or_lt.resolve_right (gap _ (Nat.prime_nth_prime _) (by rw [← h]; exact mono (by omega)))

lemma windows (x r d : ℕ) (hd : d < r) (hx : x.Prime) (h1 : (x+r).Prime)
    (h2 : (x+2*r).Prime) (h3 : (x+3*r+d).Prime) (h4 : (x+4*r).Prime)
    (gap : ∀ y : ℕ, y.Prime → x < y → y < x+4*r → y ≠ x+r → y ≠ x+2*r → y ≠ x+3*r+d → False) :
    ∃ n > 0, d = (OeisA110854.a n).natAbs := by
  let i := Nat.count Nat.Prime x
  have e0 : Nat.nth Nat.Prime i = x := Nat.nth_count hx
  have e1 := nextPrime e0 (by omega : x < x+r) h1 (by intro y hy l u; exact gap y hy l (by omega) (by omega) (by omega) (by omega))
  have e2 := nextPrime e1 (by omega : x+r < x+2*r) h2 (by intro y hy l u; exact gap y hy (by omega) (by omega) (by omega) (by omega) (by omega))
  have e3 := nextPrime e2 (by omega : x+2*r < x+3*r+d) h3 (by intro y hy l u; exact gap y hy (by omega) (by omega) (by omega) (by omega) (by omega))
  have e4 := nextPrime e3 (by omega : x+3*r+d < x+4*r) h4 (by intro y hy l u; exact gap y hy (by omega) (by omega) (by omega) (by omega) (by omega))
  let n := (i+1)/2+1
  refine ⟨n,by omega,?_⟩
  simp only [OeisA110854.a, if_neg (show n ≠ 0 by omega)]
  rcases show i = 2*n-2 ∨ i+1 = 2*n-2 by omega with h|h
  · rw [show 2*n+2-1=i+3 by omega, show 2*n+1-1=i+2 by omega,
        show 2*n-1=i+1 by omega, show i+1-1=i by omega,e3,e2,e1,e0]
    omega
  · rw [show 2*n+2-1=i+4 by omega, show 2*n+1-1=i+3 by omega,
        show 2*n-1=i+2 by omega, show i+2-1=i+1 by omega,e4,e3,e2,e1]
    omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OeisA110854.conjecture := by
  intro h₁ h₂ d hd
  rcases hd with rfl|he
  · exact ⟨1,by decide,by rw [OeisA110854.a_1]; rfl⟩
  obtain ⟨B,hB⟩ := h₂ d he
  obtain ⟨t,ht,lo⟩ := h₁ d he (B+d+1)
  have hi := hB t (by omega)
  let X : ℕ := 2^(t^4)
  let S := ((Icc X (2*X)) ×ˢ (Icc (t^2) (2*t^2))).filter fun z =>
    let x := z.1
    let r := 30*z.2
    x.Prime ∧ (x+r).Prime ∧ (x+2*r).Prime ∧ (x+3*r+d).Prime ∧ (x+4*r).Prime
  let T := fun z : ℕ × ℕ =>
    let x := z.1
    let r := 30*z.2
    (Ioo x (x+4*r)).filter fun y => y.Prime ∧ y ≠ x+r ∧ y ≠ x+2*r ∧ y ≠ x+3*r+d
  change X ≤ t^19*S.card at lo
  change 2*t^19*(∑ z ∈ S, (T z).card) ≤ X at hi
  have pos : 0 < X := by unfold X; positivity
  obtain ⟨⟨x,j⟩,hs,hz⟩ : ∃ z ∈ S, (T z).card = 0 := by
    by_contra! h
    have e : (∑ _z ∈ S, 1 : ℕ) ≤ ∑ z ∈ S, (T z).card :=
      sum_le_sum fun z hz => Nat.one_le_iff_ne_zero.mpr (h z hz)
    simp at e
    rw [mul_assoc] at hi
    have := Nat.mul_le_mul_left (t^19) e
    omega
  obtain ⟨hm,hx,h1,h2,h3,h4⟩ := mem_filter.mp hs
  have hj : t^2 ≤ j := (mem_Icc.mp (mem_product.mp hm).2).1
  apply windows x (30*j) d (by nlinarith) hx h1 h2 h3 h4
  intro y hy l u ne1 ne2 ne3
  have mem : y ∈ T (x,j) := mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,u⟩,hy,ne1,ne2,ne3⟩
  exact (card_pos.mpr ⟨y,mem⟩).ne' hz

end OMA.R_OeisA110854_conjecture_R2
