import OMAReductions.R_oeis_a083462_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a083462_R1_H1_R1
open Finset OMA.S_oeis_a083462
open scoped Classical
noncomputable section

/- The decimal split and short leading-block certificate adapt the ideas of
   reductions/oeis-a083462.R2.lean (PR #140257). In the tail we discard
   the low decimal block entirely and use a growing dyadic projection. -/
private def rev (q : ℕ) := Nat.ofDigits 10 (Nat.digits 10 q).reverse

def H1 : Prop := ∀ j : Fin 72, 33 ≤ j.val → j.val % 2 = 0 →
  let x := 2 ^ j.val
  let cut := Nat.log 10 x - 3
  let q := x / 10 ^ cut
  1000 ≤ q ∧ q < 10000 ∧ (1000 + x) / 10 ^ cut = q ∧
    1000 < (rev q + 10000 - x % 10000) % 10000

def H2 : Prop := ∀ e : ℕ, 72 ≤ e → Even e →
  let q := 2 ^ e / (10 ^ 10)
  1000 < rev q % (2 ^ min e (Nat.digits 10 q).length)

private lemma project {x c q : ℕ} (h : x / 10 ^ c = q) (hq : 0 < q)
    (pal : isPalindrome x) : x % 10 ^ (Nat.digits 10 q).length = rev q := by
  have lo : x % 10^c < 10^c := Nat.mod_lt _ (by positivity)
  have len := (Nat.digits_length_le_iff (k := c) (by decide : 1 < 10) _).mpr lo
  have step := Nat.digits_append_zeroes_append_digits
    (k := c - (Nat.digits 10 (x % 10^c)).length) (n := x % 10^c)
    (m := x / 10^c) (by decide : 1 < 10) (by omega)
  rw [Nat.add_sub_of_le len, Nat.mod_add_div, h] at step
  unfold isPalindrome at pal
  rw [Nat.self_mod_pow_eq_ofDigits_take _ x (by decide : 2 ≤ 10), ← pal,
    ← step, List.reverse_append, List.take_left' (show (Nat.digits 10 q).reverse.length = (Nat.digits 10 q).length from List.length_reverse)]
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a083462_R1.H1 := by
  intro h1 h2 e n he ev hn _ pal
  by_cases hs : e < 72
  · let x : ℕ := 2^e
    let c := Nat.log 10 x - 3
    let q := x / 10^c
    have cert : 1000 ≤ q ∧ q < 10000 ∧ (1000+x)/10^c = q ∧
        1000 < (rev q + 10000 - x % 10000) % 10000 :=
      h1 ⟨e,hs⟩ he (Nat.even_iff.mp ev)
    have same : (n+x)/10^c = q := le_antisymm
      ((Nat.div_le_div_right (show n+x ≤ 1000+x by omega)).trans_eq cert.2.2.1)
      (Nat.div_le_div_right (Nat.le_add_left x n))
    have eq := project same (by omega) pal
    have hlow := (Nat.lt_digits_length_iff (k := 3) (by decide : 1 < 10) q).mpr cert.1
    have hup := (Nat.digits_length_le_iff (k := 4) (by decide : 1 < 10) q).mpr cert.2.1
    rw [show (Nat.digits 10 q).length = 4 by omega] at eq
    change (n+x)%10000 = rev q at eq
    have := cert.2.2.2
    omega
  · have hdiv : 1024 ∣ 2^e := Nat.pow_dvd_pow 2 (show 10 ≤ e by omega)
    let q := 2^e / 10000000000
    have same : (n+2^e) / 10^10 = q := by
      change (n+2^e) / 10000000000 = 2^e / 10000000000
      omega
    have pos : 0 < q := by
      have hb : 2^72 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide) (by omega)
      unfold q
      omega
    have eq := project same pos pal
    let w := min e (Nat.digits 10 q).length
    have hd : 2^w ∣ 10^(Nat.digits 10 q).length :=
      dvd_trans (Nat.pow_dvd_pow 2 (min_le_right _ _))
        (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)
    have hz : 2^w ∣ 2^e := Nat.pow_dvd_pow 2 (min_le_left _ _)
    have test : 1000 < rev q % 2^w := h2 e (by omega) ev
    rw [← eq, Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hz,
      add_zero, Nat.mod_mod] at test
    exact (not_lt_of_ge ((Nat.mod_le n _).trans hn)) test

end
end OMA.R_oeis_a083462_R1_H1_R1

