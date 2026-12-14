import FormalConjectures.OEIS.«119591»

-- Reduction OeisA119591.conjecture.R2 of Least $k \ge 1$ such that $2 \cdot n^k - 1$ is prime
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Replace prime supply with prime-power supply. A prime divisor r of
the exponent gives an element of order r modulo the smooth neighbour,
so r is bounded in terms of the original base alone. H2 is the
finite-family case of the classical greatest-prime-factor theorem
for polynomials with two distinct roots (see Shorey and Tijdeman, Compositio
Math. 33 (1976), 187 ff.). No such theorem is assumed by the kernel.
-/
namespace OMA.R_OeisA119591_conjecture_R2

def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ k p e : ℕ, 0 < k ∧ p.Prime ∧ 0 < e ∧
    p^e + 1 = 2*b^k

def H2 : Prop :=
  ∀ L : ℕ, ∃ B : ℕ, ∀ r x : ℕ, r.Prime → r ≤ L → B < x →
    ∃ q : ℕ, q.Prime ∧ q ∣ x^r + 1 ∧ L < q

theorem small (n j q : ℕ) (hn : 2 ≤ n) (hq : q.Prime)
    (hd : q ∣ 2*n^j) : q ≤ n := by
  rcases hq.dvd_mul.mp hd with d | d
  · exact (Nat.le_of_dvd (by decide) d).trans hn
  exact Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow d)

theorem bounded (x r n j : ℕ) (hx : 1 < x) (hr : r.Prime) (hn : 2 ≤ n)
    (eq : x^r + 1 = 2*n^j) : r ≤ n := by
  let M := x^r + 1
  have lo : 1 < x^2 := Nat.one_lt_pow (by decide) hx
  have hi : x^2 < M := Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) hr.two_le)
  let y := ((x^2 : ℕ) : ZMod M)
  have e : (x : ZMod M)^r = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod M), ← Nat.cast_add]
    exact ZMod.natCast_self M
  have h : y^r = 1 := by
    unfold y
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm, pow_mul, e]
    norm_num
  have hy : y ≠ 1 := by
    intro a
    have hh := congrArg ZMod.val a
    rw [show y.val = x^2 from ZMod.val_natCast_of_lt hi, ZMod.val_one'' (by omega)] at hh
    omega
  have hh : y^(r-1)*y = 1 := by rw [← pow_succ, Nat.sub_add_cancel hr.pos, h]
  let u : (ZMod M)ˣ := ⟨y, y^(r-1), by rw [mul_comm]; exact hh, hh⟩
  have hu : u^r = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact h
  have huv : u ≠ 1 := fun a => hy (congrArg Units.val a)
  have : Fact r.Prime := ⟨hr⟩
  have o : orderOf u = r := orderOf_eq_prime_iff.mpr ⟨hu,huv⟩
  have div : r ∣ M.totient := o ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_totient u)
  have d := dvd_mul_of_dvd_left div (∏ p ∈ M.primeFactors, p)
  rw [Nat.totient_mul_prod_primeFactors] at d
  rcases hr.dvd_mul.mp d with d | d
  · exact small n j r hn hr (by rw [← eq]; exact d)
  obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p-1)).mp d
  have pp := Nat.prime_of_mem_primeFactors hp
  have pl := small n j p hn pp (by rw [← eq]; exact Nat.dvd_of_mem_primeFactors hp)
  have pl' := pp.two_le
  have := Nat.le_of_dvd (show 0 < p-1 by omega) dp
  omega

theorem main : H1 → H2 → type_of% @OeisA119591.conjecture := by
  intro supply escape n hn
  obtain ⟨B,hB⟩ := escape n
  let t := B^n+1
  have ht : B^n < n^t := by
    have : t < 2^t := Nat.lt_two_pow_self
    exact Nat.lt_trans (show B^n < t by exact Nat.lt_succ_self _) (this.trans_le (Nat.pow_le_pow_left hn t))
  have pt : 0 < t := Nat.succ_pos _
  obtain ⟨k,p,e,hk,hp,he,h⟩ := supply (n^t) (Nat.one_lt_pow pt.ne' hn)
  rw [← pow_mul] at h
  have single : e = 1 := by
    by_contra ne
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨s,hs⟩ := dr
    have ps : s ≠ 0 := by
      intro he'
      rw [he',mul_zero] at hs
      omega
    rw [hs, mul_comm r s, pow_mul] at h
    have rb := bounded (p^s) r n (t*k) (Nat.one_lt_pow ps hp.one_lt) hr hn h
    have lb : B < p^s := by
      by_contra! low
      have ub := (Nat.pow_le_pow_right hp.pos (show s*r ≤ s*n by gcongr))
      rw [pow_mul, pow_mul] at ub
      have up := ub.trans (Nat.pow_le_pow_left low n)
      have high := ht.trans_le (Nat.pow_le_pow_right (show 0 < n by omega) (Nat.le_mul_of_pos_right t hk))
      omega
    obtain ⟨q,hq,dq,hi⟩ := hB r (p^s) hr rb lb
    rw [h] at dq
    exact hi.not_ge (small _ _ _ hn hq dq)
  rw [single,pow_one] at h
  exact ⟨t*k, Nat.mul_pos pt hk, by rw [← h, Nat.add_sub_cancel]; exact hp⟩



end OMA.R_OeisA119591_conjecture_R2
