import OMAReductions.R_oeis_a180481_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a180481_R1_H2_R1
open Finset OMA.S_oeis_a180481
open scoped Classical
noncomputable section

/- H1 concerns three linear forms only. H2 is a relative lower
   bound with both quadratic values allowed to be prime powers. -/
def H1 : Prop := ∀ n : ℕ, 500 < n → ∀ B : ℕ, ∃ t ≥ B,
  let p := nthPrime n
  t^11 ≤ ((Ico (t^12) (2*t^12)).filter fun q =>
    q.Prime ∧ (p*(q-p)+q).Prime ∧ (p*(q-p)-q).Prime).card

def H2 : Prop := ∀ n : ℕ, 500 < n → ∃ B : ℕ, ∀ t ≥ B,
  let p := nthPrime n
  let S := (Ico (t^12) (2*t^12)).filter fun q =>
    q.Prime ∧ (p*(q-p)+q).Prime ∧ (p*(q-p)-q).Prime
  let P := fun m : ℕ => ∃ a k : ℕ, a.Prime ∧ 1 ≤ k ∧ k ≤ t ∧ m = a^k
  S.card ≤ t * (S.filter fun q => P (q*(q-p)+p) ∧ P (q*(q-p)-p)).card

lemma gap (p q : ℕ) (odd : Odd p) (big : p+p^2 < q) (m : ℕ)
    (side : m = q*(q-p)+p ∨ m = q*(q-p)-p) (x : ℕ) : m ≠ x^2 := by
  obtain ⟨h,he⟩ := odd
  have lb : (q-(h+1))^2 + p < q*(q-p) := by
    have hq : q-(h+1)+(h+1) = q := by omega
    have low : (h+1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) _
    have e : q-p+p = q := by omega
    have ep := congrArg (fun t : ℕ => q*t) e
    have es := congrArg (fun t : ℕ => t^2) hq
    have ed := congrArg (fun t : ℕ => q*t) he
    nlinarith [congrArg (fun t : ℕ => t*(h+1)) hq]
  have ub : q*(q-p)+p < (q-h)^2 := by
    have hq : q-h+h = q := by omega
    have e : q-p+p = q := by omega
    have ep := congrArg (fun t : ℕ => q*t) e
    have es := congrArg (fun t : ℕ => t^2) hq
    have ed := congrArg (fun t : ℕ => q*t) he
    nlinarith [congrArg (fun t : ℕ => t*h) hq]
  intro eq
  by_cases small : x ≤ q-(h+1)
  · have := Nat.pow_le_pow_left small 2
    omega
  · have := Nat.pow_le_pow_left (show q-h ≤ x by omega) 2
    omega

lemma bound {q p m t a k : ℕ} (lt : q < 2*t^12) (pq : p < q) (hk : 3 ≤ k)
    (ha : a.Prime) (eq : m = a^k) (u : m ≤ q*(q-p)+p) : a < 3*t^8 := by
  by_contra! high
  have lo := (Nat.pow_le_pow_left high 3).trans (Nat.pow_le_pow_right ha.pos hk)
  have up : q*(q-p) ≤ (2*t^12)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul lt.le ((Nat.sub_le _ _).trans lt.le)
  have h : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at lt
  have h1 : t^12 ≤ t^24 := Nat.pow_le_pow_right h (by decide)
  have h2 : 0 < t^24 := by positivity
  rw [show (3*t^8)^3 = 27*t^24 by ring] at lo
  rw [show (2*t^12)^2 = 4*t^24 by ring] at up
  omega

theorem main : H1 → H2 → OMA.R_oeis_a180481_R1.H2 := by
  intro lin corr n hn
  let p := nthPrime n
  have hp : p.Prime := Nat.prime_nth_prime _
  have lb : n-1 ≤ p := Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨B,hB⟩ := corr n hn
  obtain ⟨t,ht,lo⟩ := lin n hn (B+p+p^2+20)
  have tt : 20 ≤ t := by omega
  have tp : t ≤ t^12 := Nat.le_self_pow (by decide) _
  let S := (Ico (t^12) (2*t^12)).filter fun q =>
    q.Prime ∧ (p*(q-p)+q).Prime ∧ (p*(q-p)-q).Prime
  let P := fun m : ℕ => ∃ a k : ℕ, a.Prime ∧ 1 ≤ k ∧ k ≤ t ∧ m = a^k
  let R := S.filter fun q => P (q*(q-p)+p) ∧ P (q*(q-p)-p)
  have many : t^11 ≤ t * R.card := lo.trans (hB t (by omega))
  have hx : ∃ q, goodQ p q := by
    by_contra bad
    let f := fun q : ℕ => q*(q-p)
    let W := ((range (3*t^8)) ×ˢ (range (t+1))).image fun z => z.1^z.2
    have inc {q r : ℕ} (b : p < q) (lt : q < r) : f q < f r :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < q-p))
        (Nat.mul_le_mul_left _ (by omega))
    have big {q} (hq : q ∈ R) : p+p^2 < q := by
      have := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      omega
    have inj : Set.InjOn f ↑R := by
      intro q hq r hr eq
      obtain h|h|h := lt_trichotomy q r
      · exact ((inc (by have := big hq; omega) h).ne eq).elim
      · exact h
      · exact ((inc (by have := big hr; omega) h).ne eq.symm).elim
    have sub : R.image f ⊆ (W.image fun w => w-p) ∪ (W.image fun w => w+p) := by
      intro y hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      have strong := big hq
      obtain ⟨hs,one,two⟩ := mem_filter.mp hq
      obtain ⟨iv,pr,pa,pb⟩ := mem_filter.mp hs
      have pq : p < q := by omega
      have pow (m : ℕ) (hm : P m) (side : m = f q+p ∨ m = f q-p)
          (fail : ¬m.Prime) : m ∈ W := by
        obtain ⟨a,k,ha,lk,hk,eq⟩ := hm
        have k1 : k ≠ 1 := by intro h; rw [eq,h,pow_one] at fail; exact fail ha
        have k2 : k ≠ 2 := by intro h; exact gap p q odd strong m side a (h ▸ eq)
        have l := bound (mem_Ico.mp iv).2 pq (by omega : 3 ≤ k) ha eq
          (by change m ≤ f q+p; omega)
        exact mem_image.mpr ⟨(a,k),mem_product.mpr ⟨mem_range.mpr l,mem_range.mpr (by omega)⟩,eq.symm⟩
      by_cases pp : (f q+p).Prime
      · have np : ¬(f q-p).Prime := fun mp => bad ⟨q,pr,pq,pa,pb,pp,mp⟩
        have fp : p ≤ f q := pq.le.trans (Nat.le_mul_of_pos_right _ (by omega))
        exact mem_union_right _ (mem_image.mpr ⟨_,pow _ two (Or.inr rfl) np,Nat.sub_add_cancel fp⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨_,pow _ one (Or.inl rfl) pp,Nat.add_sub_cancel _ _⟩)
    have wt : W.card ≤ 3*t^8*(t+1) := by
      exact card_image_le.trans (by rw [card_product,card_range,card_range])
    have upper := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injOn inj] at upper
    have sm := upper.trans (Nat.add_le_add (card_image_le.trans wt) (card_image_le.trans wt))
    have hh : t^11 ≤ 12*t^10 := calc
      _ ≤ t * R.card := many
      _ ≤ t * (3*t^8*(2*t) + 3*t^8*(2*t)) := Nat.mul_le_mul_left t (sm.trans
        (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))))
      _ = _ := by ring
    rw [show t^11 = t*t^10 by ring] at hh
    exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
  change (if h : ∃ q, goodQ p q then Nat.find h else 0) ≠ 0
  rw [dif_pos hx]
  exact (Nat.find_spec hx).1.ne_zero

end
end OMA.R_oeis_a180481_R1_H2_R1
