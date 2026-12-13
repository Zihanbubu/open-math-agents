import FormalConjectures.OEIS.«219023»

/-!
# Rough symmetric shifts: isolate marginal bias from two-point correlation
Credit: @Zihanbubu

Sun's second conjecture (OEIS A219023, n < p < 2n).
Keep primes and sufficiently balanced semiprimes at both shifts.
The two estimates concern Liouville signs on this common sifted set.
Neither is asserted to follow from known averaged correlation results.
-/

namespace OMA.R_OeisA219023_conjecture_2_R2

def H1 : Prop := ∀ n : ℕ, 3512 < n →
  let u := fun p : ℕ => n^2 - n + p
  let v := fun p : ℕ => n^2 + n - p
  let rough := fun x : ℕ => x^4 < x.minFac^9
  let S := (Finset.Ioo n (2*n)).filter fun p => p.Prime ∧ rough (u p) ∧ rough (v p)
  let L := fun x : ℕ => (-1 : ℤ)^x.primeFactorsList.length
  8 * (∑ p ∈ S, (L (u p) + L (v p))) ≤ (S.card : ℤ)

def H2 : Prop := ∀ n : ℕ, 3512 < n →
  let u := fun p : ℕ => n^2 - n + p
  let v := fun p : ℕ => n^2 + n - p
  let rough := fun x : ℕ => x^4 < x.minFac^9
  let S := (Finset.Ioo n (2*n)).filter fun p => p.Prime ∧ rough (u p) ∧ rough (v p)
  let L := fun x : ℕ => (-1 : ℤ)^x.primeFactorsList.length
  (-(7 * (S.card : ℤ)) < 8 * (∑ p ∈ S, L (u p) * L (v p)))

lemma shortFactorization {x : ℕ} (hx : 1 < x) (hr : x^4 < x.minFac^9) :
    x.primeFactorsList.length = 1 ∧ x.Prime ∨ x.primeFactorsList.length = 2 := by
  have ht : x < x.minFac^3 := by
    by_contra! hc
    apply (not_le.mpr hr)
    calc
      x.minFac^9 ≤ x.minFac^(3*4) :=
        Nat.pow_le_pow_right (Nat.minFac_pos x) (by decide)
      _ = (x.minFac^3)^4 := pow_mul _ _ _
      _ ≤ x^4 := Nat.pow_le_pow_left hc _
  have hp := Nat.prod_primeFactorsList (n := x) (by omega)
  have bound : ∀ a ∈ x.primeFactorsList, x.minFac ≤ a :=
    fun _ h => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
      (Nat.dvd_of_mem_primeFactorsList h)
  match h : x.primeFactorsList with
  | [] => simp [h] at hp; omega
  | [a] =>
    have ha := Nat.prime_of_mem_primeFactorsList (n := x) (p := a) (by simp [h])
    simp [h] at hp
    exact Or.inl ⟨rfl, hp ▸ ha⟩
  | [a,b] => exact Or.inr rfl
  | a::b::c::l =>
    rw [h, List.prod_cons, List.prod_cons, List.prod_cons] at hp
    have hl : 1 ≤ l.prod := by
      by_contra! h0
      have : l.prod = 0 := by omega
      simp [this] at hp
      omega
    apply False.elim (not_le.mpr ht ?_)
    calc
      x.minFac^3 = x.minFac*(x.minFac*(x.minFac*1)) := by ring
      _ ≤ a*(b*(c*l.prod)) := Nat.mul_le_mul (bound a (by simp [h]))
        (Nat.mul_le_mul (bound b (by simp [h])) (Nat.mul_le_mul (bound c (by simp [h])) hl))
      _ = x := hp

theorem main : H1 → H2 → type_of% @OeisA219023.conjecture_2 := by
  intro h₁ h₂ n hn
  let u := fun p : ℕ => n^2 - n + p
  let v := fun p : ℕ => n^2 + n - p
  let rough := fun x : ℕ => x^4 < x.minFac^9
  let S := (Finset.Ioo n (2*n)).filter fun p => p.Prime ∧ rough (u p) ∧ rough (v p)
  let L := fun x : ℕ => (-1 : ℤ)^x.primeFactorsList.length
  have ha : 8 * (∑ p ∈ S, (L (u p) + L (v p))) ≤ (S.card : ℤ) := h₁ n hn
  have hb : -(7 * (S.card : ℤ)) < 8 * (∑ p ∈ S, L (u p) * L (v p)) := h₂ n hn
  by_contra h
  have eq : ∑ p ∈ S, (L (u p) + L (v p)) =
      ∑ p ∈ S, (1 + L (u p) * L (v p)) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hi,hp',hu,hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp hi
    have hv' : 1 < v p := by
      dsimp [v]
      have : 2*n ≤ n^2 := by nlinarith
      omega
    rcases shortFactorization (show 1 < u p by dsimp [u]; omega) hu with ⟨hx,hpx⟩ | hx <;>
      rcases shortFactorization hv' hv with ⟨hy,hpy⟩ | hy
    · exact (h ⟨p,hp',hl,hr,hpx,hpy⟩).elim
    all_goals norm_num [L, hx, hy]
  rw [Finset.sum_add_distrib (f := fun _ => (1 : ℤ)), Finset.sum_const, nsmul_eq_mul, mul_one] at eq
  omega

end OMA.R_OeisA219023_conjecture_2_R2
