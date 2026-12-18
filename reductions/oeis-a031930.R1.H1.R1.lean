import OMAReductions.R_oeis_a031930_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a031930_R1_H1_R1
open Finset OMA.S_oeis_a031930
open scoped Classical
noncomputable section

-- The parity problem for sieves motivates using two one-coordinate
-- Liouville sums on a common support, rather than a prime-pair estimate.

/-- Lower sieve on a sequence of cubic blocks, with no primality condition. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, k^2 ≤ ((Icc (k^3) (2*k^3)).filter fun t =>
    (∀ p ∈ (2310*t+1).primeFactorsList, 18*k < p) ∧
    (∀ p ∈ (2310*t+13).primeFactorsList, 18*k < p)).card

/-- A negative Liouville bias at the left coordinate. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let S := (Icc (k^3) (2*k^3)).filter fun t =>
      (∀ p ∈ (2310*t+1).primeFactorsList, 18*k < p) ∧
      (∀ p ∈ (2310*t+13).primeFactorsList, 18*k < p)
    10*(∑ t ∈ S, (-1:ℤ)^((2310*t+1).primeFactorsList.length)) + S.card ≤ 0

/-- The right coordinate, without any sign condition on the left. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let S := (Icc (k^3) (2*k^3)).filter fun t =>
      (∀ p ∈ (2310*t+1).primeFactorsList, 18*k < p) ∧
      (∀ p ∈ (2310*t+13).primeFactorsList, 18*k < p)
    10*(∑ t ∈ S, (-1:ℤ)^((2310*t+13).primeFactorsList.length)) + S.card ≤ 0

theorem rough {n z : ℕ} (lo : 1 < n) (hi : n < z^3)
    (s : ∀ p ∈ n.primeFactorsList, z < p) :
    ((-1:ℤ)^n.primeFactorsList.length = -1 ∧ n.Prime) ∨
    (-1:ℤ)^n.primeFactorsList.length = 1 := by
  have prod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have pos (l : List ℕ) (h : ∀ p ∈ l, z < p) : 1 ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (Nat.zero_lt_of_lt (h a (by simp)))
        (ih (fun b hb => h b (by simp [hb])))
  match e : n.primeFactorsList with
  | [] => rw [e,List.prod_nil] at prod; omega
  | [a] =>
    have p := Nat.prime_of_mem_primeFactorsList (show a ∈ n.primeFactorsList by simp [e])
    rw [e,List.prod_singleton] at prod
    exact Or.inl ⟨by norm_num, prod ▸ p⟩
  | [a,b] => right; norm_num
  | a::b::c::l =>
    rw [e] at s prod
    simp only [List.prod_cons] at prod
    have ha := (s a (by simp)).le
    have hb := (s b (by simp)).le
    have hc := (s c (by simp)).le
    have tail := pos l (fun x hx => s x (by simp [hx]))
    have bad : z^3 ≤ n := by
      rw [← prod,show z^3 = z*(z*(z*1)) by ring]
      exact Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc tail))
    omega

theorem wheel {t : ℕ} (ht : 0 < t) (a : Nat.Prime (2310*t+1)) (b : Nat.Prime (2310*t+13)) :
    IsTerm (2310*t+1) := by
  refine ⟨a,b,?_⟩
  intro q lo hi hq
  have cut (d : ℕ) (hd : 1 < d) (small : d ≤ 11) : ¬d ∣ q := by
    intro e
    have := hq.eq_one_or_self_of_dvd _ e
    omega
  obtain ⟨j,hj⟩ : ∃ j, q = 2310*t+j := ⟨q-2310*t,by omega⟩
  have l : 2 ≤ j := by omega
  have r : j ≤ 12 := by omega
  interval_cases j
  · exact cut 2 (by decide) (by decide) ⟨1155*t+1,by omega⟩
  · exact cut 3 (by decide) (by decide) ⟨770*t+1,by omega⟩
  · exact cut 2 (by decide) (by decide) ⟨1155*t+2,by omega⟩
  · exact cut 5 (by decide) (by decide) ⟨462*t+1,by omega⟩
  · exact cut 2 (by decide) (by decide) ⟨1155*t+3,by omega⟩
  · exact cut 7 (by decide) (by decide) ⟨330*t+1,by omega⟩
  · exact cut 2 (by decide) (by decide) ⟨1155*t+4,by omega⟩
  · exact cut 3 (by decide) (by decide) ⟨770*t+3,by omega⟩
  · exact cut 2 (by decide) (by decide) ⟨1155*t+5,by omega⟩
  · exact cut 11 (by decide) (by decide) ⟨210*t+1,by omega⟩
  · exact cut 2 (by decide) (by decide) ⟨1155*t+6,by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a031930_R1.H1 := by
  rintro hs ⟨u,hu⟩ ⟨v,hv⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨m,cap⟩
  obtain ⟨k,hk,size⟩ := hs (max (m+1) (max u v))
  specialize hu k (by omega)
  specialize hv k (by omega)
  let S := (Icc (k^3) (2*k^3)).filter fun t =>
      (∀ p ∈ (2310*t+1).primeFactorsList, 18*k < p) ∧
      (∀ p ∈ (2310*t+13).primeFactorsList, 18*k < p)
  let f := fun t : ℕ => (-1:ℤ)^((2310*t+1).primeFactorsList.length)
  let g := fun t : ℕ => (-1:ℤ)^((2310*t+13).primeFactorsList.length)
  change k^2 ≤ S.card at size
  change 10*(∑ t ∈ S, f t) + S.card ≤ 0 at hu
  change 10*(∑ t ∈ S, g t) + S.card ≤ 0 at hv
  have kt : 0 < k := by omega
  have kz : k ≤ k^3 := Nat.le_self_pow (by decide) _
  have total : 0 ≤ ∑ t ∈ S, (f t + g t) := by
    apply sum_nonneg
    intro t ht
    obtain ⟨mem,x,y⟩ := mem_filter.mp ht
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    have h : 2310*t+13 < (18*k)^3 := by nlinarith
    have l := rough (show 1 < 2310*t+1 by omega) (by omega : 2310*t+1 < (18*k)^3) x
    have r := rough (show 1 < 2310*t+13 by omega) h y
    unfold f g
    rcases l with ⟨a,pa⟩|a <;> rcases r with ⟨b,pb⟩|b
    · have : 2310*t+1 ≤ m := cap (wheel (by omega) pa pb)
      omega
    all_goals omega
  rw [sum_add_distrib] at total
  have kp : 0 < k^2 := by positivity
  omega

end
end OMA.R_oeis_a031930_R1_H1_R1
