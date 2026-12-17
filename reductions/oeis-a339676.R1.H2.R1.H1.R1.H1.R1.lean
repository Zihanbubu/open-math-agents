import OMAReductions.R_oeis_a339676_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a339676_R1_H2_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a339676
open scoped Classical
noncomputable section

/- A low modular power predicts a short interval on the real line.
   Use the padded digit inverse so zeroes inside the suffix are retained. -/
private def width (k : ℕ) := min k (2 * Nat.log 10 k + 5)
private def code (x w : ℕ) :=
  Nat.ofDigits 10 (Nat.digitsAppend 10 w (x % 10^w)).reverse

private lemma predict {x : ℕ} (pal : IsPalindrome x) (w : ℕ)
    (hw : w ≤ (Nat.digits 10 x).length) :
    x / 10^((Nat.digits 10 x).length - w) = code x w := by
  let l := Nat.digits 10 x
  have hl : l.reverse = l := pal
  have he : Nat.digitsAppend 10 w (x % 10^w) = l.take w := by
    rw [Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 10)]
    apply (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) w).1
    refine ⟨by simp [List.length_take, Nat.min_eq_left hw], ?_⟩
    intro a ha
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take ha)
  unfold code
  rw [he, Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10)]
  change Nat.ofDigits 10 (l.drop (l.length-w)) = _
  have h : l.drop (l.length-w) = (l.take w).reverse := by
    calc
      _ = l.reverse.drop (l.length-w) := by rw [hl]
      _ = _ := by rw [List.drop_reverse, Nat.sub_sub_self hw]
  rw [h]

def H1 : Prop := ∀ n : Fin 61, 40 < n.val → ∀ k : Fin 12, 5 ≤ k.val →
  (Nat.digits 10 (n.val ^ k.val)).reverse ≠ Nat.digits 10 (n.val ^ k.val)

def H2 : Prop := ∀ n k : ℕ, 40 < n → n ≤ 60 → 12 ≤ k →
  let w := width k
  let a := code (n^k) w
  ∀ j : ℕ, 10^(j+w-1) ≤ n^k → n^k < 10^(j+w) → n^k < a*10^j ∨ (a+1)*10^j ≤ n^k

theorem main : H1 → H2 → OMA.R_oeis_a339676_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k hn hu hk hp
  by_cases hs : k < 12
  · exact h1 ⟨n,by omega⟩ hn ⟨k,hs⟩ hk hp
  have hd : k ≤ (Nat.digits 10 (n^k)).length := by
    have h := (Nat.lt_digits_length_iff (k := k) (by decide : 1 < 10) (n^k)).mpr
      (Nat.pow_le_pow_left (show 10 ≤ n by omega) k)
    omega
  have hw : width k ≤ (Nat.digits 10 (n^k)).length := by
    exact (min_le_left _ _).trans hd
  let j := (Nat.digits 10 (n^k)).length - width k
  have eq : n^k / 10^j = code (n^k) (width k) := predict hp _ hw
  have hj : j + width k = (Nat.digits 10 (n^k)).length := Nat.sub_add_cancel hw
  have lo := (Nat.lt_digits_length_iff (k := j+width k-1) (by decide : 1 < 10) (n^k)).mp (by omega)
  have hi := (Nat.digits_length_le_iff (k := j+width k) (by decide : 1 < 10) (n^k)).mp hj.ge
  have h := h2 n k hn hu (by omega) j lo hi
  rw [← eq] at h
  rcases h with h|h
  · exact (not_lt_of_ge (Nat.div_mul_le_self _ _)) h
  · have t := (Nat.le_div_iff_mul_le (by positivity : 0 < (10:ℕ)^j)).mpr h
    omega

end
end OMA.R_oeis_a339676_R1_H2_R1_H1_R1_H1_R1

