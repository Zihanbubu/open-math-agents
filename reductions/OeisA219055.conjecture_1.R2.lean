import FormalConjectures.OEIS.«219055»

-- Reduction OeisA219055.conjecture_1.R2 of Representations of $n$ using prime pairs with prime gaps of $6$ — conjecture 1
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Approximate matching at polylogarithmic modulus followed by a
one-sided variation estimate across dyadic refinements. Compare
R1.H2.R1, which separates admissible classes modulo three instead.
A collision uses two independent locations, not a prescribed sum. -/
namespace OMA.R_OeisA219055_conjecture_1_R2
open Finset

private def first (n : ℕ) :=
  (range n).filter fun q => ((1+n%2)+1)*q < n ∧ q.Prime ∧ (q+6).Prime
private def second (n : ℕ) :=
  (range n).filter fun q => ((1+n%2)+1)*q < n ∧
    (n-(1+n%2)*q).Prime ∧ (n-(1+n%2)*q-6).Prime

private def scale (n j : ℕ) := (n.log2+1)^7*2^j
private def mass (n j : ℕ) :=
  scale n j * (((first n) ×ˢ (second n)).filter fun xy =>
    xy.1 % scale n j = xy.2 % scale n j).card

private lemma pay (f : ℕ → ℕ) (m : ℕ) :
    f 0 ≤ f m + ∑ j ∈ range m, (f j - f (j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    omega

private lemma recover {n : ℕ} (pos : 0 < mass n n) : 0 < OeisA219055.a n := by
  have big : n < scale n n := by
    unfold scale
    exact n.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  unfold mass at pos
  obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨h,e⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨i,a,b,c⟩ := mem_filter.mp hx
  obtain ⟨j,_,d,f⟩ := mem_filter.mp hy
  change x % scale n n = y % scale n n at e
  rw [Nat.mod_eq_of_lt ((mem_range.mp i).trans big),
    Nat.mod_eq_of_lt ((mem_range.mp j).trans big)] at e
  change x = y at e
  subst y
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨i,a,b,c,d,f⟩⟩

def H1 : Prop := ∀ n : ℕ, ((Even n ∧ 8012<n) ∨ (Odd n ∧ 15727<n)) →
    n^2/(4*(n.log2+1)^4) < mass n 0

def H2 : Prop := ∀ n : ℕ, 8012<n →
    (∑ j ∈ range n, (mass n j - mass n (j+1))) ≤ n^2/(4*(n.log2+1)^4)

theorem main : H1 → H2 → type_of% @OeisA219055.conjecture_1 := by
  intro lower osc n hn
  have h := lower n hn
  have e := osc n (by omega)
  have t := pay (mass n) n
  apply recover
  omega


end OMA.R_OeisA219055_conjecture_1_R2
