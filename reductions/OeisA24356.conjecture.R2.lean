import FormalConjectures.OEIS.«24356»

-- Credit: @Zihanbubu
/-! Separating archimedean growth from the content of an integer matrix pencil.
The corner is arbitrary: if its two coefficients meet the estimates, even an
adversarial integer in place of the last prime cannot create a zero. -/
namespace OMA.R_OeisA24356_conjecture_R2
open OeisA24356 Matrix Finset

theorem rightCert {m : ℕ} (M B : Matrix (Fin m) (Fin m) ℤ) (k : ℤ)
    (hk : k ≠ 0) (e : M * B = k • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    M.det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det e
  rw [det_mul, h, zero_mul, det_smul, det_one, mul_one] at he
  exact pow_ne_zero _ hk he.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem nonsing3 : a 3 ≠ 0 := by
  unfold a
  have hM : (Matrix.of fun (i j : Fin 3) => (Nat.nth Nat.Prime (i.val + j.val) : ℤ)) =
      (!![2, 3, 5; 3, 5, 7; 5, 7, 11] : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
        Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  rw [hM]
  refine rightCert _ !![6, 2, -4; 2, -3, 1; -4, 1, 1] (-2) (by decide) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem nonsing5 : a 5 ≠ 0 := by
  unfold a
  have p5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (show Nat.Prime 13 by decide)
  have p6 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (show Nat.Prime 17 by decide)
  have p7 : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (show Nat.Prime 19 by decide)
  have p8 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (show Nat.Prime 23 by decide)
  have hM : (Matrix.of fun (i j : Fin 5) => (Nat.nth Nat.Prime (i.val + j.val) : ℤ)) =
      (!![2, 3, 5, 7, 11; 3, 5, 7, 11, 13; 5, 7, 11, 13, 17; 7, 11, 13, 17, 19; 11, 13, 17, 19, 23] : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
        Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, p5, p6, p7, p8]
  rw [hM]
  refine rightCert _ !![0, 6, -6, -6, 6; 6, -9, -3, 9, -3; -6, -3, 10, -1, -2; -6, 9, -1, -3, 1; 6, -3, -2, 1, 0] (12) (by decide) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem nonsing6 : a 6 ≠ 0 := by
  unfold a
  have p5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (show Nat.Prime 13 by decide)
  have p6 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (show Nat.Prime 17 by decide)
  have p7 : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (show Nat.Prime 19 by decide)
  have p8 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (show Nat.Prime 23 by decide)
  have p9 : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (show Nat.Prime 29 by decide)
  have p10 : Nat.nth Nat.Prime 10 = 31 := Nat.nth_count (show Nat.Prime 31 by decide)
  have hM : (Matrix.of fun (i j : Fin 6) => (Nat.nth Nat.Prime (i.val + j.val) : ℤ)) =
      (!![2, 3, 5, 7, 11, 13; 3, 5, 7, 11, 13, 17; 5, 7, 11, 13, 17, 19; 7, 11, 13, 17, 19, 23; 11, 13, 17, 19, 23, 29; 13, 17, 19, 23, 29, 31] : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
        Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, p5, p6, p7, p8, p9, p10]
  rw [hM]
  refine rightCert _ !![72, -90, -6, 102, -18, -36; -90, 99, 57, -105, 9, 18; -6, 57, -40, -31, -12, 30; 102, -105, -31, 59, 15, -24; -18, 9, -12, 15, 18, -18; -36, 18, 30, -24, -18, 18] (-108) (by decide) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem affine (n : ℕ) :
    let A := Matrix.of fun i j : Fin (n+1) => (Nat.nth Nat.Prime (i.val + j.val) : ℤ)
    let z := Fin.last n
    a (n+1) = A z z * a n +
      ∑ j ∈ univ.erase z, (-1 : ℤ)^(n+j.val) * A z j * (A.submatrix z.succAbove j.succAbove).det := by
  intro A z
  change A.det = _
  rw [Matrix.det_succ_row A z, ← add_sum_erase _ _ (mem_univ z)]
  have eq : (A.submatrix z.succAbove z.succAbove).det = a n := by
    dsimp [z]
    rw [Fin.succAbove_last]
    rfl
  rw [eq]
  have h : z.val = n := rfl
  rw [h, ← two_mul, pow_mul, show (-1:ℤ)^2 = 1 by decide, one_pow, one_mul]

/-- Every rational singular completion (numerator t and denominator q) has
denominator at least the absolute leading determinant divided by the content. -/
theorem denominator (D B t : ℤ) (q : ℕ) (hq : 0 < q) (hD : D ≠ 0)
    (h : t * D + (q : ℤ) * B = 0) :
    D.natAbs ≤ q * Nat.gcd D.natAbs B.natAbs := by
  have e : (q : ℤ) * B = -t * D := by rw [neg_mul]; omega
  have d : D.natAbs ∣ q * B.natAbs := by
    have s := congrArg Int.natAbs e
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul] at s
    rw [s]
    exact dvd_mul_left _ _
  have hd := Int.natAbs_pos.mpr hD
  apply Nat.le_of_dvd (Nat.mul_pos hq (Nat.gcd_pos_of_pos_left _ hd))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) d

theorem robust (D B : ℤ) (L : ℕ) (lower : L < D.natAbs)
    (content : Nat.gcd D.natAbs B.natAbs ≤ L) (t : ℤ) : t * D + B ≠ 0 := by
  intro h
  have hd := Int.natAbs_pos.mp (Nat.zero_lt_of_lt lower)
  have bound := denominator D B t 1 Nat.one_pos hd (by simpa using h)
  omega

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → a n ≠ 0 → 3^n < (a n).natAbs

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → a n ≠ 0 →
    let A := Matrix.of fun i j : Fin (n+1) => (Nat.nth Nat.Prime (i.val + j.val) : ℤ)
    let z := Fin.last n
    let B := ∑ j ∈ univ.erase z, (-1 : ℤ)^(n+j.val) * A z j *
      (A.submatrix z.succAbove j.succAbove).det
    Nat.gcd (a n).natAbs B.natAbs ≤ 3^n

theorem main : H1 → H2 → type_of% @OeisA24356.conjecture := by
  intro h₁ h₂
  have tail (n : ℕ) (h : 6 ≤ n) : a n ≠ 0 := by
    induction n, h using Nat.le_induction with
    | base => exact nonsing6
    | succ n hn ih =>
      rw [affine n]
      exact robust _ _ _ (h₁ n hn ih) (h₂ n hn ih) _
  intro n
  constructor
  · intro hn
    by_cases h : 6 ≤ n
    · exact (tail n h hn).elim
    interval_cases n <;> simp_all only [a_0,a_1,a_2,nonsing3,nonsing5,ne_eq] <;> omega
  · rintro rfl
    exact a_4

end OMA.R_OeisA24356_conjecture_R2
