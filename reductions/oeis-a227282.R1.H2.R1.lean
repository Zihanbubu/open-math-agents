import OMAReductions.R_oeis_a227282_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a227282_R1_H2_R1
open Finset OMA.S_oeis_a227282
open scoped Classical
noncomputable section

-- Modular index argument adapted from @vmancier's parent reduction.
def H1 : Prop := ∀ k d : ℕ, 7 < k → (∀ i : ℕ, i < k → (k + i*d).Prime) →
  primorial (k-1) ∣ d

-- Exclude each small multiplier by a short complementary index interval.
def H2 : Prop := ∀ k : ℕ, 7 < k → k.Prime → ∀ m : ℕ, 0 < m → m < k →
  ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ 3*k ∧ q < k + primorial (k-1) ∧
    ∀ i : ℕ, k ≤ i → i < q → ¬ q ∣ k + i*(primorial (k-1)*m)

private theorem idx (q k d : ℕ) (hq : q.Prime) (hqd : ¬ q ∣ d) :
    ∃ i : ℕ, i < q ∧ q ∣ k + i*d := by
  have : Fact q.Prime := ⟨hq⟩
  have hd : (d : ZMod q) ≠ 0 := fun h => hqd ((ZMod.natCast_eq_zero_iff d q).mp h)
  refine ⟨(-(k : ZMod q) * (d : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

theorem forced : H1 := by
  intro k d hk ha
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (mem_filter.mp hp).2.prime
  intro q hq
  obtain ⟨ht,pr⟩ := mem_filter.mp hq
  have hqk : q < k := by have := mem_range.mp ht; omega
  by_contra nd
  obtain ⟨i,hi,hdv⟩ := idx q k d pr nd
  rcases (ha i (by omega)).eq_one_or_self_of_dvd q hdv with h|h
  · exact pr.one_lt.ne' h
  · omega

private theorem split (k : ℕ) (hk : k.Prime) :
    primorial k = primorial (k-1) * k := by
  unfold primorial
  rw [show k-1+1=k by have := hk.two_le; omega, range_add_one, filter_insert, if_pos hk,
    prod_insert (by simp), mul_comm]

theorem main : H1 → H2 → OMA.R_oeis_a227282_R1.H2 := by
  intro h1 h2 k hk kp d hd ap
  obtain ⟨m,rfl⟩ := h1 k d hk ap
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hd
  rw [split k kp]
  apply Nat.mul_le_mul_left
  by_contra! hmk
  obtain ⟨q,hq,lt,_,bound,miss⟩ := h2 k hk kp m hm hmk
  have nd : ¬ q ∣ primorial (k-1) * m := by
    intro h
    rcases hq.dvd_mul.mp h with h|h
    · have f := (Nat.mem_primeFactors.mpr ⟨hq,h,primorial_ne_zero _⟩)
      rw [primeFactors_primorial] at f
      have := (Nat.mem_primesLE.mp f).1
      omega
    · have := Nat.le_of_dvd hm h
      omega
  obtain ⟨i,hi,v⟩ := idx q k _ hq nd
  have ik : i < k := lt_of_not_ge fun h => miss i h hi v
  have ip : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    rw [this,zero_mul,add_zero] at v
    have := Nat.le_of_dvd (by omega : 0 < k) v
    omega
  have le : primorial (k-1) ≤ i * (primorial (k-1)*m) :=
    (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_mul_of_pos_left _ ip)
  rcases (ap i ik).eq_one_or_self_of_dvd q v with h|h
  · exact hq.one_lt.ne' h
  · omega

end
end OMA.R_oeis_a227282_R1_H2_R1
