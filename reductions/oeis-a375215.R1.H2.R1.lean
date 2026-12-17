import OMAReductions.R_oeis_a375215_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a375215_R1_H2_R1
open Finset OMA.S_oeis_a375215
open scoped Classical
noncomputable section

/-- Local constraint on every odd prime divisor, even for composite bases. -/
def H1 : Prop := ∀ k p q : ℕ, q.Prime → 2 < q →
  q ∣ 2^(2^k) + p^(2^k) → 2^(k+1) ∣ q-1

/-- Sift only to the cube root in the indicated progression. -/
def H2 : Prop := ∀ k B : ℕ, ∃ X > B, 
    ((Ioc X (2*X)).filter fun p => p.Prime ∧ 2 < p ∧
      ∀ j : ℕ, 0 < j → (2^(k+1)*j+1).Prime →
        (2^(k+1)*j+1)^3 ≤ 2^(2^k)+p^(2^k) →
        ¬ (2^(k+1)*j+1) ∣ 2^(2^k)+p^(2^k)).Nonempty

/-- A quantitative upper bound on the balanced part. -/
def H3 : Prop := ∀ k : ℕ, ∃ B : ℕ, ∀ X > B,
  4 * ((Ioc X (2*X)).filter fun p => p.Prime ∧ 2 < p ∧
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ q^3 > 2^(2^k)+p^(2^k) ∧
        q*r = 2^(2^k)+p^(2^k)).card ≤
    3 * ((Ioc X (2*X)).filter fun p => p.Prime ∧ 2 < p ∧
      ∀ j : ℕ, 0 < j → (2^(k+1)*j+1).Prime →
        (2^(k+1)*j+1)^3 ≤ 2^(2^k)+p^(2^k) →
        ¬ (2^(k+1)*j+1) ∣ 2^(2^k)+p^(2^k)).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a375215_R1.H2 := by
  intro localize sift bound k
  by_contra small
  have fin : (solutions (2^k)).Finite := Set.not_infinite.mp small
  obtain ⟨B,cap⟩ := (fin.image (fun z => z.2.1)).bddAbove
  obtain ⟨C,hC⟩ := bound k
  obtain ⟨X,lt,ne⟩ := sift k (max B C)
  have h := hC X ((le_max_right _ _).trans_lt lt)
  let rough := fun k X : ℕ => ((Ioc X (2*X)).filter fun p => p.Prime ∧ 2 < p ∧
      ∀ j : ℕ, 0 < j → (2^(k+1)*j+1).Prime →
        (2^(k+1)*j+1)^3 ≤ 2^(2^k)+p^(2^k) →
        ¬ (2^(k+1)*j+1) ∣ 2^(2^k)+p^(2^k))
  let pairs := fun k X : ℕ => ((Ioc X (2*X)).filter fun p => p.Prime ∧ 2 < p ∧
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ q^3 > 2^(2^k)+p^(2^k) ∧
        q*r = 2^(2^k)+p^(2^k))
  change 4*(pairs k X).card ≤ 3*(rough k X).card at h
  change (rough k X).Nonempty at ne
  have fewer : (pairs k X).card < (rough k X).card := by
    have := card_pos.mpr ne
    omega
  obtain ⟨p,mem,out⟩ := exists_mem_notMem_of_card_lt_card fewer
  obtain ⟨range,pr,gt,test⟩ := mem_filter.mp mem
  have big := (le_max_left _ _).trans_lt (lt.trans (mem_Ioc.mp range).1)
  let N := 2^(2^k)+p^(2^k)
  have exp : 0 < 2^k := by positivity
  have pos : 1 < N := by
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) exp.ne'
    unfold N
    omega
  have odd : Odd N := by
    exact (even_two.pow_of_ne_zero exp.ne').add_odd ((pr.odd_of_ne_two gt.ne').pow)
  have prime : N.Prime := by
    by_contra bad
    let q := N.minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have d : q ∣ N := Nat.minFac_dvd _
    have qgt : 2 < q := by
      have nq : q ≠ 2 := by
        intro eq
        rw [eq] at d
        exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)
      have := qp.two_le
      omega
    obtain ⟨j,hj⟩ := localize k p q qp qgt d
    have jp : 0 < j := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hj;omega)
    have eq : 2^(k+1)*j+1 = q := by omega
    specialize test j jp
    rw [eq] at test
    have large : N < q^3 := lt_of_not_ge fun h => test qp h d
    obtain ⟨r,e⟩ := d
    have le : q ≤ r := by
      have sq : q*q ≤ q*r := by
        rw [←sq,←e]
        exact Nat.minFac_sq_le_self (by omega : 0 < N) bad
      exact le_of_mul_le_mul_left sq qp.pos
    have rp : r.Prime := by
      by_contra comp
      have rp : 0 < r := qp.pos.trans_le le
      have l : q ≤ r.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (show r ≠ 1 by omega)).two_le
        (dvd_trans (Nat.minFac_dvd r) (e.symm ▸ dvd_mul_left r q : r ∣ N))
      apply large.not_ge
      calc
        q^3 = q*q^2 := by ring
        _ ≤ q*r := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left l 2).trans
          (Nat.minFac_sq_le_self rp comp))
        _ = N := e.symm
    exact out (mem_filter.mpr ⟨range,pr,gt,q,r,qp,rp,le,large,e.symm⟩)
  have mem : (2,p,N) ∈ solutions (2^k) := ⟨Nat.prime_two,pr,prime,rfl⟩
  exact big.not_ge (cap (Set.mem_image_of_mem _ mem))

end
end OMA.R_oeis_a375215_R1_H2_R1
