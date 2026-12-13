import FormalConjectures.OEIS.«87571»

/-!
# Two blocks via progression counts at the square scale
Credit: @Zihanbubu

For Q = 10^(d+1), count primes -1 mod Q+1 up to Q(Q+1).
Separate a lower bound along a subsequence from the short initial
segment (an upper-bound sieve objective, cf. Brun--Titchmarsh).
The latter uses the SAME modulus, not the digit length of the small j.
-/

namespace OMA.R_OeisA87571_conjecture_R2

open OeisA87571

def H1 : Prop := ∀ B : ℕ, ∃ d ≥ B,
  let Q := 10 ^ (d+1)
  Q^2 ≤ 6 * (d+1) * (Q+1).totient *
    ((Finset.Icc 2 (Q/2)).filter fun j => Nat.Prime (2*j-1 + Q*(2*j))).card

def H2 : Prop := ∃ B : ℕ, ∀ d ≥ B,
  let Q := 10 ^ (d+1)
  6 * (d+1) * (Q+1).totient *
    ((Finset.Icc 2 (10^d/2)).filter fun j => Nat.Prime (2*j-1 + Q*(2*j))).card < Q^2

lemma readDigits (l : List ℕ) (v : ℕ) :
    l.reverse.foldl (fun acc d => acc * 10 + d) v = Nat.ofDigits 10 l + 10^l.length*v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Nat.ofDigits_cons, List.length_cons, pow_succ]
    ring

lemma twoBlocks (n : ℕ) :
    concatNum n 1 = n-1 + 10^(Nat.digits 10 (n-1)).length * n := by
  have h : List.range (1+1) = [0,1] := by decide
  simp only [concatNum, getAllDigitsMsf, ofDigitsMsf, h, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, Nat.sub_zero, List.foldl_append,
    readDigits, Nat.ofDigits_digits, Nat.mul_zero, Nat.add_zero]

lemma positiveHit (n : ℕ) (hn : 1 < n) (hp : (concatNum n 1).Prime) : a n ≠ 0 := by
  unfold a
  have hm : concatNum n 1 ∈ (List.range n).map (concatNum n) :=
    List.mem_map.mpr ⟨1, List.mem_range.mpr hn, rfl⟩
  cases h : ((List.range n).map (concatNum n)).find? Nat.Prime with
  | some p =>
    have he := List.find?_some h
    have h' : p.Prime := of_decide_eq_true he
    exact h'.ne_zero
  | none =>
    have hh := List.find?_eq_none.mp h _ hm
    simp [hp] at hh

theorem main : H1 → H2 → type_of% @OeisA87571.conjecture := by
  rintro h₁ ⟨B,h₂⟩ M
  obtain ⟨d,hd,hfull⟩ := h₁ (B+M)
  have hshort := h₂ d (by omega)
  let Q : ℕ := 10^(d+1)
  let S := (Finset.Icc 2 (Q/2)).filter fun j => Nat.Prime (2*j-1 + Q*(2*j))
  have hex : ∃ j ∈ S, 10^d < 2*j := by
    by_contra! h
    apply (not_lt_of_ge hfull)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) hshort
    intro j hj
    have hle := h j hj
    obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by omega⟩, hp⟩
  obtain ⟨j,hj,hl⟩ := hex
  obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp ha
  have hb : d < 10^d := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) d)
  refine ⟨2*j, by omega, by omega, ?_, positiveHit _ (by omega) ?_⟩
  · intro hprime
    have := hprime.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 j)
    omega
  · have hlog : Nat.log 10 (2*j-1) = d :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by change 2*j-1 < Q; omega)
    rw [twoBlocks, Nat.length_digits _ _ (by decide) (by omega), hlog]
    exact hp

end OMA.R_OeisA87571_conjecture_R2
