import OMAStatements.S_oeis_a262766
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a262766_R1
open Finset OMA.S_oeis_a262766
open scoped Classical
noncomputable section

private theorem sqmod (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
  rw [sq,Nat.mul_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases x%4 <;> decide

private theorem good (r : ℕ) (res : r%4 = 1)
    (cut : ∀ p ∈ r.primeFactors, p%4 = 3 → r < p^2) : ∃ x y : ℕ, r=x^2+y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp bad
  exfalso
  have gt := cut p hp bad
  obtain ⟨pr,div,nz⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨s,hs⟩ := div
  have pos : 0 < s := by by_contra! e; simp [show s=0 by omega] at hs; omega
  have lt : s < p := by rw [hs,sq] at gt; exact lt_of_mul_lt_mul_left gt (Nat.zero_le _)
  have hs2 : ∃ x y : ℕ, s = x^2+y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq modq
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
    have le := Nat.le_of_dvd pos dq
    have mem := Nat.mem_primeFactors.mpr ⟨pq,dvd_trans dq (show s ∣ r by rw [hs]; exact dvd_mul_left _ _),nz⟩
    have lo := cut q mem modq
    exact (lo.not_ge (by rw [sq,hs]; exact Nat.mul_le_mul (by omega) le)).elim
  obtain ⟨x,y,e⟩ := hs2
  rw [hs,Nat.mul_mod,bad,e,Nat.add_mod] at res
  rcases sqmod x with hx|hx <;> rcases sqmod y with hy|hy <;> omega

private theorem two (b : ℕ) : ∃ x y : ℕ, 2^b=x^2+y^2 := by
  induction b with
  | zero => exact ⟨1,0,by decide⟩
  | succ b ih =>
    obtain ⟨x,y,h⟩ := ih
    rw [pow_succ]
    exact Nat.sq_add_sq_mul h (show (2:ℕ)=1^2+1^2 by decide)

private theorem phi (m : ℕ) (h : 0 < m) : m ≤ Nat.totient (m^2) := by
  have t := Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self, mul_assoc] at t
  have pos := Nat.totient_pos.mpr h
  rw [sq,Nat.eq_of_mul_eq_mul_left pos t]
  exact Nat.le_mul_of_pos_left _ pos

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 16384 →
  ∃ z : ℕ, 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k^2) < n) ∧
    ∃ x y : ℤ, (n:ℤ) - Nat.totient (z^2) = x^2+y^2 ∧ Even (x*y*z)

def H2 : Prop := ∀ n : ℕ, 16384 ≤ n →
  3 ≤ ((Icc 1 (Nat.sqrt n)).filter fun z =>
    let d := n-Nat.totient (z^2)
    (Even z ∨ d%4 ≠ 2) ∧ ∃ b r : ℕ, d = 2^b*r ∧ r%4 = 1 ∧
      ∀ p ∈ r.primeFactors, p%4 = 3 → n < p^4).card

def H3 : Prop := ∀ n : ℕ, 16384 ≤ n →
  let U := (Icc 1 (Nat.sqrt n)).filter fun z =>
    let d := n-Nat.totient (z^2)
    (Even z ∨ d%4 ≠ 2) ∧ ∃ b r : ℕ, d = 2^b*r ∧ r%4 = 1 ∧
      ∀ p ∈ r.primeFactors, p%4 = 3 → n < p^4
  10 * (U.filter fun z => ∃ b r : ℕ, n-Nat.totient (z^2) = 2^b*r ∧ r%4=1 ∧
    ∃ p ∈ r.primeFactors, p%4=3 ∧ n < p^4 ∧ p^2 ≤ r).card ≤ 9 * U.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262766.main := by
  intro base hit loss n hn
  unfold a
  apply (Set.ncard_pos ?_).mpr
  · by_cases big : 16384 ≤ n
    · let U := (Icc 1 (Nat.sqrt n)).filter fun z =>
          let d := n-Nat.totient (z^2)
          (Even z ∨ d%4 ≠ 2) ∧ ∃ b r : ℕ, d = 2^b*r ∧ r%4 = 1 ∧
            ∀ p ∈ r.primeFactors, p%4 = 3 → n < p^4
      let V := U.filter fun z => ∃ b r : ℕ, n-Nat.totient (z^2) = 2^b*r ∧ r%4=1 ∧
        ∃ p ∈ r.primeFactors, p%4=3 ∧ n < p^4 ∧ p^2 ≤ r
      have c : 3 ≤ U.card := hit n big
      have l : 10*V.card ≤ 9*U.card := loss n big
      obtain ⟨z,hz,miss⟩ := show ∃ z ∈ U, z ∉ V from by
        by_contra! all
        have := card_le_card (show U ⊆ V from fun z a => all z a)
        omega
      obtain ⟨sz,par,b,r,eq,modr,sieve⟩ := mem_filter.mp hz
      obtain ⟨pos,bd⟩ := mem_Icc.mp sz
      have zz : z^2 ≤ n := by rw [sq]; exact Nat.le_sqrt.mp bd
      have le := (Nat.totient_le _).trans zz
      obtain ⟨u,v,h⟩ := good r modr (by
        intro p hp bad
        exact lt_of_not_ge fun e => miss (mem_filter.mpr ⟨hz,b,r,eq,modr,p,hp,bad,sieve p hp bad,e⟩))
      obtain ⟨i,j,f⟩ := two b
      obtain ⟨x,y,e⟩ := Nat.sq_add_sq_mul f h
      have d : n-Nat.totient (z^2)=x^2+y^2 := eq.trans e
      refine ⟨z,pos,fun k _ hk => (Nat.totient_le _).trans_lt
        (lt_of_lt_of_le (Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)) zz),x,y,?_,?_⟩
      · exact_mod_cast (show (n:ℤ) - Nat.totient (z^2) = (x:ℤ)^2+(y:ℤ)^2 by
          rw [← Nat.cast_sub le,d];push_cast;rfl)
      · rcases par with hz'|bad
        · exact Even.mul_left (by exact_mod_cast hz' : Even (z:ℤ)) _
        · have ev : Even x ∨ Even y := by
            rw [Nat.even_iff,Nat.even_iff]
            by_contra! no
            have a1 : x%4=1 ∨ x%4=3 := by omega
            have a2 : y%4=1 ∨ y%4=3 := by omega
            apply bad
            rw [d,Nat.add_mod,sq,sq,Nat.mul_mod,Nat.mul_mod y y]
            rcases a1 with a1|a1 <;> rcases a2 with a2|a2 <;> simp [a1,a2]
          rcases ev with hx|hy
          · exact ((show Even (x:ℤ) by exact_mod_cast hx).mul_right _).mul_right _
          · exact ((show Even (y:ℤ) by exact_mod_cast hy).mul_left _).mul_right _
    · exact base n hn (by omega)
  · apply (Set.finite_Iic n).subset
    intro z hz
    have k := hz.2.1
    change z ≤ n
    by_contra! high
    have b := k n hn high
    exact (phi n hn).not_gt b

end
end OMA.R_oeis_a262766_R1
