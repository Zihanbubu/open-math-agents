import OMAStatements.S_oeis_a180646
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a180646_R1
open Finset OMA.S_oeis_a180646
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n : ℕ, 0 < n → n % 2 = 0 → ∀ y e : ℕ,
  2 ≤ e → e < 5 → n^3+3 ≠ y^e

def H2 : Prop := ∀ K : ℕ, ∃ k > K,
  2^(3*k+1) * (15*k+4) <
    ((Ico (2^(5*k)) (2^(5*k+1))).filter fun n =>
      (n+1).Prime ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^3+3 = p^e).card

theorem smallExponents : H1 := by
  intro n hn he y e hl hu eq
  have ns : ∀ z : ℕ, n^3+3 ≠ z^2 := by
    intro z hz
    have hz4 := congrArg (· % 4) hz
    have a : n % 4 = 0 ∨ n % 4 = 2 := by omega
    have b : z % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod z] at hz4
    rcases a with h | h <;> rw [h] at hz4 <;> interval_cases z % 4 <;> norm_num at hz4
  interval_cases e
  · exact ns y eq
  · by_cases h : y ≤ n
    · have := Nat.pow_le_pow_left h 3
      omega
    · have := Nat.pow_le_pow_left (show n+1 ≤ y by omega) 3
      nlinarith
  · exact ns (y^2) (by rw [← pow_mul]; exact eq)

theorem box (hs : H1) {n p e k : ℕ} (lo : 2^(5*k) ≤ n) (hi : n < 2^(5*k+1))
    (ev : n % 2 = 0) (pr : p.Prime) (pos : 0 < e) (eq : n^3+3 = p^e)
    (np : ¬ Nat.Prime (n^3+3)) : p < 2^(3*k+1) ∧ e < 15*k+4 := by
  have nn : 0 < n := lt_of_lt_of_le (by positivity) lo
  have h1 : e ≠ 1 := by
    intro he
    rw [he,pow_one] at eq
    exact np (eq.symm ▸ pr)
  have h5 : 5 ≤ e := by
    by_contra! h
    exact hs n nn ev p e (by omega) h eq
  have top : p^e < 2^(15*k+4) := by
    rw [← eq, show 15*k+4=(5*k+1)*3+1 by omega, pow_succ (2:ℕ) ((5*k+1)*3), pow_mul]
    have u := Nat.pow_le_pow_left (show n+1 ≤ 2^(5*k+1) from hi) 3
    exact lt_of_lt_of_le (show n^3+3 < (n+1)^3*2 by nlinarith [Nat.zero_le (n^3)]) (Nat.mul_le_mul_right 2 u)
  constructor
  · by_contra! big
    have fifth := (Nat.pow_le_pow_left big 5).trans (Nat.pow_le_pow_right pr.pos h5)
    rw [← pow_mul] at fifth
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 15*k+4 ≤ (3*k+1)*5)).trans fifth)
  · by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) big).trans (Nat.pow_le_pow_left pr.two_le _))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a180646.main := by
  intro hs many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let I := (Ico (2^(5*k)) (2^(5*k+1))).filter fun n =>
    (n+1).Prime ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^3+3 = p^e
  let f (n : ℕ) := n^3+3
  let E := (range (2^(3*k+1)) ×ˢ range (15*k+4)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have sub : I.image f ⊆ E := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,hp,p,e,pr,pos,eq⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : 5*k < n := lt_of_lt_of_le Nat.lt_two_pow_self lo
    have ev : n % 2 = 0 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    have np : ¬ Nat.Prime (n^3+3) := by
      intro h
      have q := none (n+1) ⟨hp,by rw [Nat.totient_prime hp, Nat.add_sub_cancel, add_comm]; exact h⟩
      omega
    obtain ⟨bp,be⟩ := box hs lo hi ev pr pos eq np
    exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,eq.symm⟩
  have sm : StrictMono f := by
    intro a b h
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)) _
  have le := card_le_card sub
  rw [card_image_of_injective _ sm.injective] at le
  have size : E.card ≤ 2^(3*k+1) * (15*k+4) := by
    unfold E
    apply le_trans card_image_le
    simp
  exact count.not_ge (le.trans size)

end
end OMA.R_oeis_a180646_R1
