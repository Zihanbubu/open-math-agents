import FormalConjectures.OEIS.«237720»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA237720_conjecture_3_R2
open Finset
/- Count empty intervals globally. No uniform prime gap bound is needed. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 10002 →
  ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n+p)).Prime

def H2 : Prop := ∀ n : ℕ, 10002 < n →
  Nat.nthRoot 3 n / 6 <
    ((range n).filter fun q => q.Prime ∧ n < q^2 ∧ q^2+2*q < 2*n).card

def H3 : Prop := ∀ n : ℕ, 10002 < n →
  ((range n).filter fun j => ((Icc j (j+n.sqrt)).filter Nat.Prime) = ∅).card ≤
    Nat.nthRoot 3 n / 6 * n.sqrt

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OeisA237720.conjecture_3 := by
  intro h a b n hn
  by_cases small : n ≤ 10002
  · exact h n hn small
  have big := Nat.lt_of_not_ge small
  let Q := (range n).filter fun q => q.Prime ∧ n < q^2 ∧ q^2+2*q < 2*n
  let B := (range n).filter fun j => ((Icc j (j+n.sqrt)).filter Nat.Prime) = ∅
  let f : ℕ × ℕ → ℕ := fun z => z.1^2-n+z.2
  have step (q i : ℕ) (hq : q ∈ Q) (hi : i < n.sqrt) :
      n+f (q,i) = q^2+i ∧ i+n.sqrt ≤ 2*q ∧ f (q,i)+n.sqrt < n := by
    obtain ⟨_,_,l,u⟩ := mem_filter.mp hq
    have := Nat.sqrt_lt'.mpr l
    simp only [f]
    omega
  by_contra miss
  have bound : (Q ×ˢ range n.sqrt).card ≤ B.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨q,i⟩ hz
      obtain ⟨hq,hi⟩ := mem_product.mp hz
      obtain ⟨e,t,w⟩ := step q i hq (mem_range.mp hi)
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),eq_empty_iff_forall_notMem.mpr ?_⟩
      intro p hp
      obtain ⟨hI,hp⟩ := mem_filter.mp hp
      obtain ⟨l,u⟩ := mem_Icc.mp hI
      have eq : q = (n+p).sqrt := Nat.eq_sqrt'.mpr ⟨by nlinarith,by nlinarith⟩
      exact miss ⟨p,hp,by omega,by rw [← eq]; exact (mem_filter.mp hq).2.1⟩
    · rintro ⟨q,i⟩ hz ⟨r,j⟩ hw he
      obtain ⟨hq,hi⟩ := mem_product.mp hz
      obtain ⟨hr,hj⟩ := mem_product.mp hw
      obtain ⟨e,t,_⟩ := step q i hq (mem_range.mp hi)
      obtain ⟨e',t',_⟩ := step r j hr (mem_range.mp hj)
      have hqr : q = r := by
        rcases lt_trichotomy q r with l|l|l
        · nlinarith [Nat.pow_le_pow_left l 2]
        · exact l
        · nlinarith [Nat.pow_le_pow_left l 2]
      subst r
      exact Prod.ext rfl (show i = j by omega)
  rw [card_product,card_range] at bound
  exact (Nat.not_lt_of_le (bound.trans (b n big)))
    (Nat.mul_lt_mul_of_pos_right (a n big) (Nat.sqrt_pos.mpr (by omega)))
end OMA.R_OeisA237720_conjecture_3_R2
