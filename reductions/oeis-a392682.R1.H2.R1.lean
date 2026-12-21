import OMAReductions.R_oeis_a392682_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a392682_R1_H2_R1
open Finset OMA.S_oeis_a392682
open scoped Classical
noncomputable section

-- The dense regime is the reciprocal specialization of the restricted
-- sumset theorem of Dias da Silva and Hamidoune: inversion is injective
-- on the nonzero residues. Here that specialization remains an assumption.
/-- A general dense-set bound without primes among the denominators. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset ℕ, (∀ q ∈ A, 0 < q ∧ q < p) →
    ∀ m : ℕ, m ≤ A.card → p ≤ m * (A.card - m) + 1 →
      ∃ S : Finset ℕ, S ⊆ A ∧ S.card = m ∧
        (p : ℤ) ∣ (∑ q ∈ S, (1 : ℚ) / q).num

/-- Sparse witnesses only, above the twin pair and at most halfway. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p - 2).Prime →
    let P := (range p).filter Nat.Prime
    (p : ℤ) ∣ (∑ q ∈ P, (1 : ℚ) / q).num →
    ∀ m : ℕ, 3 ≤ m → 2 * m ≤ P.card → m * (P.card - m) + 1 < p →
      ∃ S : Finset ℕ, S ⊆ P ∧ S.card = m ∧
        (p : ℤ) ∣ (∑ q ∈ S, (1 : ℚ) / q).num

lemma unit_den {p : ℕ} (hp : p.Prime) {x : ℚ} (h : (p : ℤ) ∣ x.num) :
    ¬ (p : ℤ) ∣ (x.den : ℤ) := by
  intro hd
  have hn : p ∣ x.num.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr h
  have hf : p ∣ x.den := by exact_mod_cast hd
  have := Nat.dvd_gcd hn hf
  rw [show x.num.natAbs.gcd x.den = 1 from x.reduced] at this
  exact hp.ne_one (Nat.eq_one_of_dvd_one this)

lemma add_num_dvd {p : ℕ} (hp : p.Prime) (x y : ℚ)
    (hx : ¬ (p : ℤ) ∣ (x.den : ℤ)) (hy : ¬ (p : ℤ) ∣ (y.den : ℤ))
    (h : (p : ℤ) ∣ x.num * y.den + y.num * x.den) :
    (p : ℤ) ∣ (x+y).num := by
  have h' := dvd_mul_of_dvd_left h ((x+y).den : ℤ)
  rw [← Rat.add_num_den'] at h'
  have pp := Nat.prime_iff_prime_int.mp hp
  exact (pp.dvd_mul.mp ((pp.dvd_mul.mp h').resolve_right hy)).resolve_right hx

lemma sub_num_dvd {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : (p : ℤ) ∣ x.num) (hy : (p : ℤ) ∣ y.num) : (p : ℤ) ∣ (x-y).num := by
  have hn : (p : ℤ) ∣ (-y).num := by simpa using hy
  rw [sub_eq_add_neg]
  exact add_num_dvd hp _ _ (unit_den hp hx) (unit_den hp hn)
    (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hn _))

lemma pair_dvd {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (h : a+b=p) :
    (p : ℤ) ∣ ((1 : ℚ) / a + 1 / b).num := by
  simp only [one_div]
  apply add_num_dvd hp
  · rw [Rat.inv_natCast_den_of_pos ha]
    exact_mod_cast Nat.not_dvd_of_pos_of_lt ha (show a < p by omega)
  · rw [Rat.inv_natCast_den_of_pos hb]
    exact_mod_cast Nat.not_dvd_of_pos_of_lt hb (show b < p by omega)
  · rw [Rat.inv_natCast_num_of_pos ha,Rat.inv_natCast_num_of_pos hb,
      Rat.inv_natCast_den_of_pos ha,Rat.inv_natCast_den_of_pos hb,one_mul,one_mul,add_comm]
    exact_mod_cast (show p ∣ a + b by rw [h])

theorem main : H1 → H2 → OMA.R_oeis_a392682_R1.H2 := by
  intro dense sparse p h
  obtain ⟨⟨hp,ht⟩,_,htotal⟩ := h
  have large := ht.two_le
  have hp5 : 5 ≤ p := by
    by_contra! hlt
    have : p = 4 := by omega
    subst p
    exact (by decide : ¬Nat.Prime 4) hp
  let P := (range p).filter Nat.Prime
  have pc : Nat.primeCounting p = P.card + 1 := by
    change Nat.count Nat.Prime (p+1) = P.card + 1
    rw [Nat.count_eq_card_filter_range,range_add_one,filter_insert,if_pos hp]
    exact card_insert_of_notMem (by simp)
  have memP : ∀ q ∈ P, q.Prime ∧ q < p := by
    intro q hq
    obtain ⟨r,s⟩ := mem_filter.mp hq
    exact ⟨s,mem_range.mp r⟩
  have small : ∀ n : ℕ, 2 ≤ n → 2*n ≤ P.card →
      ∃ S : Finset ℕ, S ⊆ P ∧ S.card = n ∧
        (p : ℤ) ∣ (∑ q ∈ S, (1 : ℚ) / q).num := by
    intro n hn half
    by_cases e : n = 2
    · subst n
      have ne : 2 ≠ p-2 := by omega
      refine ⟨{2,p-2},?_,by simp [ne],?_⟩
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
        · exact mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩
      rw [sum_pair ne]
      exact pair_dvd hp (by omega) (by omega) (by omega)
    rcases le_or_gt p (n*(P.card-n)+1) with hd|hs
    · exact dense p hp P (fun q hq => ⟨(memP q hq).1.pos,(memP q hq).2⟩) n (by omega) hd
    · exact sparse p hp ht htotal n (by omega) half hs
  refine ⟨hp,by omega,?_⟩
  intro m hm hmk he
  by_cases em : m = P.card
  · exact ⟨P,em.symm,memP,htotal⟩
  by_cases lo : 2*m ≤ P.card
  · obtain ⟨S,hs,hc,hv⟩ := small m hm lo
    exact ⟨S,hc,fun q hq => memP q (hs hq),hv⟩
  have bound : 2 ≤ P.card - m := by
    by_cases h5 : p = 5
    · subst p
      have : Nat.primeCounting 5 = 3 := by decide +kernel
      omega
    have := he (by omega)
    omega
  obtain ⟨S,hs,hc,hv⟩ := small (P.card-m) bound (by omega)
  refine ⟨P \ S,by rw [card_sdiff_of_subset hs,hc]; omega,
    fun q hq => memP q (mem_sdiff.mp hq).1,?_⟩
  rw [sum_sdiff_eq_sub hs]
  exact sub_num_dvd hp htotal hv

end
end OMA.R_oeis_a392682_R1_H2_R1
