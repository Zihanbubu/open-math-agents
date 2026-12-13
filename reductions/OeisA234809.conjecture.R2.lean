import FormalConjectures.OEIS.«234809»

-- Reduction OeisA234809.conjecture.R2 of Number of integers $0 < k < n$ such that $p = k + \phi(n - k)$ and $2(n - p) + 1$ are both prime
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Fixed-coefficient prime correlations for A234809. -/

namespace OMA.R_OeisA234809_conjecture_R2

/- Write t=n-k and D=t-phi(t). For fixed a and prime r coprime to a,
D(ar)=(a-phi(a))*r+phi(a). This eliminates the inverse cototient
problem. Unlike the semiprime family in R1.H2.R1, one can use just
one slope for odd n and two for even n, with no exceptional n-1 or
n-2 prime clause. The short segment is discharged here. -/

private theorem hit {n t d : ℕ} (ht : 0 < t) (hn : t < n)
    (hd : t.totient + d = t) (hp : (n-d).Prime) (hq : (2*d+1).Prime) :
    0 < OeisA234809.a n := by
  unfold OeisA234809.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨n-t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  dsimp only
  rw [show n-(n-t) = t by omega, show n-t+t.totient = n-d by omega,
    show n-(n-d) = d by omega, if_pos ⟨hp,hq⟩]
  decide

private theorem mulhit {n a r d : ℕ} (ha : 0 < a) (hr : r.Prime)
    (hc : a.Coprime r) (hn : a*r < n) (hd : a.totient*(r-1)+d = a*r)
    (hp : (n-d).Prime) (hq : (2*d+1).Prime) : 0 < OeisA234809.a n :=
  hit (Nat.mul_pos ha hr.pos) hn (by rw [Nat.totient_mul hc, Nat.totient_prime hr]; exact hd) hp hq

private theorem block {n a len : ℕ} (tab : List (ℕ × ℕ))
    (meta_ok : tab.all (fun z => decide (0 < z.1 ∧ z.1.totient + z.2 = z.1 ∧ (2*z.2+1).Prime)) = true)
    (ok : (List.range len).all (fun j => tab.any (fun z =>
      decide (z.1 < a+j ∧ 2 ≤ a+j-z.2) && (List.range 54).all (fun b => decide ((a+j-z.2) % (b+2) ≠ 0 ∨ a+j-z.2 = b+2)))) = true)
    (cap : n < 3136) (lo : a ≤ n) (hi : n < a+len) : 0 < OeisA234809.a n := by
  have ht := List.all_eq_true.mp ok (n-a) (List.mem_range.mpr (by omega))
  obtain ⟨z,hz,h⟩ := List.any_eq_true.mp ht
  have hz' := of_decide_eq_true (List.all_eq_true.mp meta_ok z hz)
  rw [Nat.add_sub_of_le lo] at h
  obtain ⟨hc,hpr⟩ := Bool.and_eq_true_iff.mp h
  have hh := of_decide_eq_true hc
  refine hit hz'.1 hh.1 hz'.2.1 (Nat.prime_def_le_sqrt.mpr ⟨hh.2, ?_⟩) hz'.2.2
  intro m hm hu hd
  have hlt : m < 56 := lt_of_le_of_lt hu (Nat.sqrt_lt.mpr (by omega))
  have hstrict : m < n-z.2 := lt_of_le_of_lt hu (Nat.sqrt_lt_self hh.2)
  have hq := of_decide_eq_true (List.all_eq_true.mp hpr (m-2) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel hm] at hq
  rcases hq with hq | hq
  · exact hq (Nat.mod_eq_zero_of_dvd hd)
  · omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small (n : ℕ) (h : 2 < n) (h' : n ≤ 3101) : 0 < OeisA234809.a n := by
  let tab : List (ℕ × ℕ) := [(2, 1), (4, 2), (9, 3), (10, 6), (12, 8), (21, 9), (25, 5), (26, 14), (34, 18), (35, 11), (38, 20), (39, 15), (42, 30), (45, 21), (54, 36), (60, 44), (72, 48), (75, 35), (78, 54), (93, 33), (95, 23), (98, 56), (99, 39), (114, 78), (126, 90), (134, 68), (144, 96), (146, 74), (161, 29), (168, 120), (185, 41), (189, 81), (192, 128), (194, 98), (195, 99), (198, 138), (204, 140), (240, 176), (305, 65), (329, 53), (350, 230), (395, 83), (539, 119)]
  have htab : tab.all (fun z => decide (0 < z.1 ∧ z.1.totient + z.2 = z.1 ∧ (2*z.2+1).Prime)) = true := by
    decide +kernel
  by_cases c3 : n < 83
  · exact block (a := 3) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c83 : n < 163
  · exact block (a := 83) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c163 : n < 243
  · exact block (a := 163) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c243 : n < 323
  · exact block (a := 243) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c323 : n < 403
  · exact block (a := 323) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c403 : n < 483
  · exact block (a := 403) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c483 : n < 563
  · exact block (a := 483) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c563 : n < 643
  · exact block (a := 563) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c643 : n < 723
  · exact block (a := 643) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c723 : n < 803
  · exact block (a := 723) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c803 : n < 883
  · exact block (a := 803) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c883 : n < 963
  · exact block (a := 883) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c963 : n < 1043
  · exact block (a := 963) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1043 : n < 1123
  · exact block (a := 1043) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1123 : n < 1203
  · exact block (a := 1123) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1203 : n < 1283
  · exact block (a := 1203) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1283 : n < 1363
  · exact block (a := 1283) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1363 : n < 1443
  · exact block (a := 1363) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1443 : n < 1523
  · exact block (a := 1443) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1523 : n < 1603
  · exact block (a := 1523) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1603 : n < 1683
  · exact block (a := 1603) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1683 : n < 1763
  · exact block (a := 1683) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1763 : n < 1843
  · exact block (a := 1763) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1843 : n < 1923
  · exact block (a := 1843) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c1923 : n < 2003
  · exact block (a := 1923) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2003 : n < 2083
  · exact block (a := 2003) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2083 : n < 2163
  · exact block (a := 2083) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2163 : n < 2243
  · exact block (a := 2163) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2243 : n < 2323
  · exact block (a := 2243) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2323 : n < 2403
  · exact block (a := 2323) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2403 : n < 2483
  · exact block (a := 2403) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2483 : n < 2563
  · exact block (a := 2483) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2563 : n < 2643
  · exact block (a := 2563) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2643 : n < 2723
  · exact block (a := 2643) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2723 : n < 2803
  · exact block (a := 2723) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2803 : n < 2883
  · exact block (a := 2803) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2883 : n < 2963
  · exact block (a := 2883) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c2963 : n < 3043
  · exact block (a := 2963) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  by_cases c3043 : n < 3123
  · exact block (a := 3043) (len := 80) tab htab (by decide +kernel) (by omega) (by omega) (by omega)
  omega

/-- An odd target, using t = 8r. -/
def H1 : Prop :=
  ∀ n : ℕ, 3101 < n → ¬ Even n →
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 8*r < n ∧ (n-(4*r+4)).Prime ∧ (8*r+9).Prime

/-- An even target, using t = 7r or 9r. -/
def H2 : Prop :=
  ∀ n : ℕ, 1530 < n → Even n →
    ∃ r : ℕ, r.Prime ∧
     ((r ≠ 7 ∧ 7*r < n ∧ (n-(r+6)).Prime ∧ (2*r+13).Prime) ∨
      (r ≠ 3 ∧ 9*r < n ∧ (n-(3*r+6)).Prime ∧ (6*r+13).Prime))

theorem main : H1 → H2 → type_of% @OeisA234809.conjecture := by
  intro h1 h2 n hn
  by_cases hs : n ≤ 3101
  · exact small n hn hs
  by_cases he : Even n
  · obtain ⟨r,hr,h | h⟩ := h2 n (by omega) he
    · have hc := (Nat.coprime_primes (by decide : Nat.Prime 7) hr).mpr (Ne.symm h.1)
      refine mulhit (d := r+6) (by decide) hr hc h.2.1 ?_ h.2.2.1 ?_
      · rw [show Nat.totient 7 = 6 by decide]; have := hr.pos; omega
      · rw [show 2*(r+6)+1 = 2*r+13 by omega]; exact h.2.2.2
    · have hc := (Nat.coprime_primes (by decide : Nat.Prime 3) hr).mpr (Ne.symm h.1)
      refine mulhit (d := 3*r+6) (by decide) hr (show Nat.Coprime 9 r from hc.pow_left 2) h.2.1 ?_ h.2.2.1 ?_
      · rw [show Nat.totient 9 = 6 by decide]; have := hr.pos; omega
      · rw [show 2*(3*r+6)+1 = 6*r+13 by omega]; exact h.2.2.2
  · obtain ⟨r,hr,h,hlt,hp,hq⟩ := h1 n (by omega) he
    have hc := (Nat.coprime_primes (by decide : Nat.Prime 2) hr).mpr (by omega)
    refine mulhit (d := 4*r+4) (by decide) hr (show Nat.Coprime 8 r from hc.pow_left 3) hlt ?_ hp ?_
    · rw [show Nat.totient 8 = 4 by decide]; omega
    · rw [show 2*(4*r+4)+1 = 8*r+9 by omega]; exact hq

end OMA.R_OeisA234809_conjecture_R2
