import FormalConjectures.OEIS.«233544»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA233544_conjecture_2_R2

/- Near odd powers of arbitrary bases, independently of the totient.
Square and twice-square coordinates inspired by perturbedmuffin #487829. -/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ n : ℕ, 1 < n → n < 2^20 →
  ∃ k ∈ Ico 1 n, Nat.Prime (σ 1 k ^ 2 + (n-k).totient)

open scoped Classical in
def H2 : Prop := ∀ n : ℕ, 2^20 ≤ n →
  n.sqrt.sqrt / 6 <
    ((Ico 1 n).filter fun k =>
      (IsSquare k ∨ ∃ a : ℕ, k = 2*a^2) ∧ n-k ≤ 2 * σ 1 k ∧
      ∃ p j : ℕ, p.Prime ∧ σ 1 k ^ 2 + (n-k).totient = p^(j+1)).card

open scoped Classical in
def H3 : Prop := ∀ n : ℕ, 2^20 ≤ n →
  ((Ico 1 n).filter fun k =>
    (IsSquare k ∨ ∃ a : ℕ, k = 2*a^2) ∧ n-k ≤ 2 * σ 1 k ∧
    ∃ b j : ℕ, σ 1 k ^ 2 < b^(2*j+3) ∧ b^(2*j+3) ≤ σ 1 k ^ 2 + (n-k)).card ≤
      n.sqrt.sqrt / 6

lemma odd_only {s h p j : ℕ} (lo : 0 < h) (hi : h ≤ 2*s)
    (hp : p.Prime) (he : s^2+h = p^(j+1)) (bad : ¬(s^2+h).Prime) :
    ∃ i : ℕ, s^2+h = p^(2*i+3) := by
  by_cases ev : (j+1)%2 = 0
  · let u := p^((j+1)/2)
    have hu : s^2+h = u^2 := by
      unfold u
      rw [← pow_mul, show (j+1)/2*2=j+1 by omega]
      exact he
    have su : s+1 ≤ u := by
      by_contra! h
      have := Nat.pow_le_pow_left (show u ≤ s by omega) 2
      omega
    nlinarith [Nat.pow_le_pow_left su 2]
  have nz : j ≠ 0 := by
    rintro rfl
    simp only [zero_add,pow_one] at he
    apply bad; rw [he]; exact hp
  exact ⟨(j-2)/2,by rw [show 2*((j-2)/2)+3=j+1 by omega]; exact he⟩

theorem main : H1 → H2 → H3 → type_of% @OeisA233544.conjecture_2 := by
  classical
  intro finite supply near n hn
  by_contra miss
  have fail (k : ℕ) (hk : k ∈ Ico 1 n) : ¬ Nat.Prime (σ 1 k ^ 2 + (n-k).totient) := by
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    exact fun h => miss ⟨k,n-k,a,by omega,by omega,h⟩
  by_cases low : n < 2^20
  · obtain ⟨k,hk,h⟩ := finite n hn low
    exact fail k hk h
  replace low := le_of_not_gt low
  apply not_le_of_gt (supply n low)
  refine le_trans (card_le_card ?_) (near n low)
  intro k hk
  obtain ⟨hi,hform,hb,p,j,hp,he⟩ := mem_filter.mp hk
  have pos : 0 < (n-k).totient := Nat.totient_pos.mpr (Nat.sub_pos_of_lt (mem_Ico.mp hi).2)
  have ht := Nat.totient_le (n-k)
  obtain ⟨i,eq⟩ := odd_only pos (ht.trans hb) hp he (fail k hi)
  exact mem_filter.mpr ⟨hi,hform,hb,p,i,by omega,by omega⟩

end OMA.R_OeisA233544_conjecture_2_R2
