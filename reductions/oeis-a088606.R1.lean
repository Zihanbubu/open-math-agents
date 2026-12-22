import OMAStatements.S_oeis_a088606
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a088606_R1
open Finset OMA.S_oeis_a088606
open scoped Classical
noncomputable section

-- k and n are fixed; the distance between the two progressions varies with d.
-- The square root gives a common scale strictly between the two expected sizes.
def H1 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ A : ℕ, ∃ d : ℕ, 1 ≤ d ∧
    let S := (2*n).factorial
    A * 10^d < d^(2*n) * Nat.sqrt d * ((range (10^d)).filter fun r =>
      ∀ j < n, (Nat.digits 10 (r + j*S)).length = d ∧
        (r + j*S).Prime ∧ (k * 10^d + (r + j*S)).Prime).card

def H2 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∃ C : ℕ, ∀ d : ℕ, 1 ≤ d →
    let S := (2*n).factorial
    ∀ u t : ℕ, u < k → t < n*S → (u ≠ 0 ∨ ¬ S ∣ t) →
      d^(2*n) * Nat.sqrt d *
        (((range (10^d)).filter fun r =>
      ∀ j < n, (Nat.digits 10 (r + j*S)).length = d ∧
        (r + j*S).Prime ∧ (k * 10^d + (r + j*S)).Prime).filter
          fun r => (u * 10^d + (r + t)).Prime).card ≤ C * 10^d

lemma removeExtras {α : Type} [DecidableEq α] (I : Finset α) (G : Finset ℕ)
    (bad : α → Finset ℕ) (w b : ℕ) (large : I.card * b < w * G.card)
    (small : ∀ i ∈ I, w * (bad i).card ≤ b) :
    ∃ r ∈ G, ∀ i ∈ I, r ∉ bad i := by
  by_contra! h
  have sub : G ⊆ I.biUnion bad := by
    intro r hr
    exact mem_biUnion.mpr (h r hr)
  apply large.not_ge
  calc
    w * G.card ≤ w * ∑ i ∈ I, (bad i).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i ∈ I, w * (bad i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ I, b := sum_le_sum small
    _ = I.card * b := by simp

lemma consecutive {n r S : ℕ} (hs : 0 < S) (hn : 1 ≤ n)
    (hit : ∀ j < n, (r + j*S).Prime)
    (miss : ∀ t < n*S, ¬ S ∣ t → ¬ (r+t).Prime) :
    ∃ i, 1 ≤ i ∧ ∀ j < n, prime (i+j) = r+j*S := by
  have inf : (Set.ofPred Nat.Prime).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (B+1)
    exact ⟨p,pp,by omega⟩
  let i := Nat.count Nat.Prime r
  have base : Nat.nth Nat.Prime i = r := Nat.nth_count (by simpa using hit 0 hn)
  refine ⟨i+1,by omega,?_⟩
  intro j hj
  rw [prime, show i+1+j-1 = i+j by omega]
  induction j with
  | zero => simpa using base
  | succ j ih =>
    have prev := ih (by omega)
    have lt := Nat.nth_strictMono inf (show i+j < i+j.succ by omega)
    rw [prev] at lt
    have target := Nat.nth_count (hit _ hj)
    have hlt : i+j < Nat.count Nat.Prime (r+j.succ*S) := by
      apply (Nat.nth_lt_nth inf).mp
      rw [prev, target, Nat.succ_mul]; omega
    have le := (Nat.nth_le_nth inf).mpr (show i+j.succ ≤ Nat.count Nat.Prime (r+j.succ*S) by omega)
    rw [target] at le
    apply le_antisymm le
    apply le_of_not_gt
    intro h
    let t := Nat.nth Nat.Prime (i+j.succ) - r
    have ts : j*S < t := by unfold t; omega
    have te : t < j.succ*S := by
      suffices r + t < r + j.succ*S from Nat.lt_of_add_lt_add_left this
      rw [show r + t = Nat.nth Nat.Prime (i+j.succ) by unfold t; omega]
      exact h
    have nd : ¬ S ∣ t := by
      rintro ⟨b,hb⟩
      rw [mul_comm] at hb
      have : j < b := lt_of_mul_lt_mul_right (by rwa [← hb] : j*S < b*S) (by omega)
      have := Nat.mul_le_mul_right S (show j.succ ≤ b by omega)
      omega
    apply miss t (te.trans_le (Nat.mul_le_mul_right S hj.le)) nd
    rw [show r + t = Nat.nth Nat.Prime (i+j.succ) by unfold t; omega]
    exact Nat.nth_mem_of_infinite inf _

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088606.main := by
  intro h₁ h₂
  have joint : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
      ∃ i, 1 ≤ i ∧ ∀ j < n, a (i+j) = k ∧ (concat k (prime (i+j))).Prime := by
    intro k hk n hn
    let S := (2*n).factorial
    have hs : 0 < S := Nat.factorial_pos _
    let I := (range k ×ˢ range (n*S)).filter fun z => z.1 ≠ 0 ∨ ¬ S ∣ z.2
    obtain ⟨C,hC⟩ := h₂ k n hk hn
    obtain ⟨d,hd,hg⟩ := h₁ k n hk hn (I.card * C)
    let G := ((range (10^d)).filter fun r =>
      ∀ j < n, (Nat.digits 10 (r + j*S)).length = d ∧
        (r + j*S).Prime ∧ (k * 10^d + (r + j*S)).Prime)
    let bad := fun z : ℕ × ℕ => G.filter fun r => (z.1 * 10^d + (r+z.2)).Prime
    have large : I.card * (C * 10^d) < d^(2*n) * Nat.sqrt d * G.card := by
      rw [← mul_assoc]; exact hg
    have small : ∀ z ∈ I, d^(2*n) * Nat.sqrt d * (bad z).card ≤ C * 10^d := by
      intro z hz
      simp only [I, mem_filter, mem_product, mem_range] at hz
      exact hC d hd _ _ hz.1.1 hz.1.2 hz.2
    obtain ⟨r,hr,avoid⟩ := removeExtras I G bad _ _ large small
    have good := (mem_filter.mp hr).2
    have miss : ∀ u t, u < k → t < n*S → (u ≠ 0 ∨ ¬ S ∣ t) →
        ¬ (u * 10^d + (r+t)).Prime := by
      intro u t hu ht h hpr
      exact avoid (u,t) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hu, mem_range.mpr ht⟩,h⟩)
        (mem_filter.mpr ⟨hr,hpr⟩)
    obtain ⟨i,hi,row⟩ := consecutive (r := r) hs hn (fun j hj => (good j hj).2.1)
      (fun t ht nd => by simpa using miss 0 t hk ht (.inr nd))
    refine ⟨i,hi,?_⟩
    intro j hj
    have cat : ∀ u, concat u (prime (i+j)) = u * 10^d + (r+j*S) := by
      intro u
      rw [concat, row j hj, (good j hj).1]
    have ok : (concat k (prime (i+j))).Prime := by rw [cat]; exact (good j hj).2.2
    have ex : ∃ u : ℕ, 0 < u ∧ (concat u (prime (i+j))).Prime := ⟨k,hk,ok⟩
    refine ⟨?_,ok⟩
    rw [a, dif_pos ex]
    apply le_antisymm (Nat.find_min' ex ⟨hk,ok⟩)
    by_contra! h
    obtain ⟨hu,hp⟩ := Nat.find_spec ex
    rw [cat] at hp
    exact miss _ _ h (Nat.mul_lt_mul_of_pos_right hj hs) (.inl hu.ne') hp
  constructor
  · intro k hk n hn
    obtain ⟨i,hi,h⟩ := joint k hk n hn
    exact ⟨i,hi,fun j hj => (h j hj).1⟩
  · intro k hk n hn
    obtain ⟨i,hi,h⟩ := joint k hk n hn
    exact ⟨i,hi,fun j hj => (h j hj).2⟩

end
end OMA.R_oeis_a088606_R1
