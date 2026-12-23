import OMAReductions.R_oeis_a057768_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a057768_R2_H2_R1
open Finset OMA.S_oeis_a057768
open scoped Classical
noncomputable section

private def pool (n : ℕ) : Finset ℕ :=
  let O := sieve ((List.range n).map fun i => 2*i+1)
  let E := sieve ((List.range (n+1)).map fun i => 2*i+2)
  O.toFinset.filter fun x =>
    let q := 2*n-1-x
    2 ≤ x ∧ x < 2*n ∧ E.contains q = true ∧
      (E.contains (q+2) || E.contains (q-2)) = true

private def unscreened (n : ℕ) : Prop :=
  ∀ x ∈ pool n, x ≤ 500 → ¬ x.Prime

private def rough (n : ℕ) : Finset ℕ :=
  (pool n).filter fun x => ∀ d : ℕ, d.Prime → d ∣ x → d < x → n < d^2

private def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2*n)) ×ˢ (range (2*n))).filter fun u =>
    u.1.Prime ∧ u.2.Prime ∧ n < u.1^2 ∧ u.1 ≤ u.2 ∧ u.2 < 2*u.1 ∧ u.1*u.2 ∈ pool n

def H1 : Prop := ∀ n x : ℕ, x ∈ rough n → ¬ x.Prime →
  ∃ p q : ℕ, (p,q) ∈ pairs n ∧ p*q = x

theorem balanced : H1 := by
  intro n x hx composite
  obtain ⟨m,r⟩ := mem_filter.mp hx
  obtain ⟨_,lo,hi,_,_⟩ := mem_filter.mp m
  let p := x.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have lt : p < x := (Nat.not_prime_iff_minFac_lt lo).mp composite
  have d : p ∣ x := Nat.minFac_dvd x
  have large := r p pp d lt
  obtain ⟨q,eq⟩ := d
  have q2 : 2 ≤ q := by
    by_contra! bad
    have : p*q ≤ p*1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have dv : q ∣ x := ⟨p,by rw [mul_comm];exact eq⟩
  have pq : p ≤ q := Nat.minFac_le_of_dvd q2 dv
  have gap : q < 2*p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left p h]
  have qp : q.Prime := by
    by_contra bad
    have small := Nat.minFac_sq_le_self (show 0 < q by omega) bad
    have pr := Nat.minFac_prime (show q ≠ 1 by omega)
    have le : p ≤ q.minFac := Nat.minFac_le_of_dvd pr.two_le ((Nat.minFac_dvd q).trans dv)
    nlinarith [pp.two_le]
  have qlt := (Nat.le_of_dvd (show 0 < x by omega) dv).trans_lt hi
  refine ⟨p,q,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (lt.trans hi),
    mem_range.mpr qlt⟩,pp,qp,large,pq,gap,?_⟩,eq.symm⟩
  exact eq ▸ m

def H2 : Prop := ∀ n : ℕ, 150 < n → Odd n → unscreened n →
  6*(n:ℝ) < ((rough n).card:ℝ) * (Real.log n)^4

def H3 : Prop := ∀ n : ℕ, 150 < n → Odd n → unscreened n →
  ((pairs n).card:ℝ) * (Real.log n)^4 ≤ 6*(n:ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a057768_R2.H2 := by
  intro split count cap n hn odd
  have goal (x : ℕ) (m : x ∈ pool n) (p : x.Prime) : 0 < a n := by
    obtain ⟨u,_,_,h,k⟩ := mem_filter.mp m
    apply List.length_pos_iff_exists_mem.mpr
    refine ⟨x,List.mem_filter.mpr ⟨List.mem_toFinset.mp u,?_⟩⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨p,h⟩,k⟩
  by_contra no
  have np (x : ℕ) (m : x ∈ pool n) : ¬x.Prime := fun p => no (goal x m p)
  have un : unscreened n := fun x m _ => np x m
  have sub : rough n ⊆ (pairs n).image (fun u => u.1*u.2) := by
    intro x hx
    obtain ⟨p,q,h,e⟩ := split n x hx (np x (mem_filter.mp hx).1)
    exact mem_image.mpr ⟨(p,q),h,e⟩
  have le : ((rough n).card:ℝ) ≤ (pairs n).card := by
    exact_mod_cast (card_le_card sub).trans card_image_le
  exact (count n hn odd un).not_ge ((mul_le_mul_of_nonneg_right le (by positivity :
    0 ≤ (Real.log n)^4)).trans (cap n hn odd un))

end
end OMA.R_oeis_a057768_R2_H2_R1
