import OMAReductions.R_oeis_a295741_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a295741_R1_H2_R1
open OMA.S_oeis_a295741

open Finset
open scoped Classical

/-- Lower bound after sieving N+d² above K through both cutoffs. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    let K := pr n
    let N := primorial K
    let D := (range (K^2)).filter fun d => d ∣ N
    let S := D.filter fun d => ∀ p : ℕ, p.Prime → K < p →
      p ≤ 2*K^2 ∨ p^5 ≤ N^2 → ¬ p ∣ N+d^2
    D.card * Nat.log 2 K < K * S.card

/-- Bound on the number of distinct large prime obstructions, not on pairs. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    let K := pr n
    let N := primorial K
    let D := (range (K^2)).filter fun d => d ∣ N
    let S := D.filter fun d => ∀ p : ℕ, p.Prime → K < p →
      p ≤ 2*K^2 ∨ p^5 ≤ N^2 → ¬ p ∣ N+d^2
    let R := S.biUnion fun d => (N+d^2).primeFactors.filter fun p =>
      2*K^2 < p ∧ N^2 < p^5 ∧ p^2*d ≤ N+d^2
    K * R.card ≤ D.card * Nat.log 2 K

theorem small {K d e p : ℕ} (h : d*e=primorial K)
    (hp : p.Prime) (hs : p ∣ d+e) : K < p := by
  by_contra! hle
  have ha := hp.dvd_primorial_iff.mpr hle
  rw [← h] at ha
  have hboth : p ∣ d ∧ p ∣ e := by
    rcases hp.dvd_mul.mp ha with a|a
    · exact ⟨a,(Nat.dvd_add_right a).mp hs⟩
    · exact ⟨(Nat.dvd_add_left a).mp hs,a⟩
  have hu := squarefree_primorial K p
    (show p*p ∣ primorial K by rw [← h]; exact Nat.mul_dvd_mul hboth.1 hboth.2)
  exact hp.ne_one (Nat.isUnit_iff.mp hu)

/-- A large prime cannot hit two candidates, even before the sieve. -/
theorem uniqueHit {N K p a b : ℕ} (hp : p.Prime) (hbig : 2*K^2 < p)
    (ha : a < K^2) (hb : b < K^2) (h1 : p ∣ N+a^2) (h2 : p ∣ N+b^2) : a = b := by
  suffices h : ∀ x y : ℕ, x < y → y < K^2 → p ∣ N+x^2 → p ∣ N+y^2 → False by
    rcases lt_trichotomy a b with e|e|e
    · exact (h a b e hb h1 h2).elim
    · exact e
    · exact (h b a e ha h2 h1).elim
  intro x y hxy hy hx' hy'
  have hd := Nat.dvd_sub hy' hx'
  have he : N+y^2-(N+x^2) = (y-x)*(y+x) := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hxy.le
    rw [show y-x=z by omega,hz]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with e|e
  · have := Nat.le_of_dvd (by omega : 0 < y-x) e
    omega
  · have := Nat.le_of_dvd (by omega : 0 < y+x) e
    omega

theorem main : H1 → H2 → OMA.R_oeis_a295741_R1.H2 := by
  intro h1 h2 n hn
  let K := pr n
  let N := primorial K
  let D := (range (K^2)).filter fun d => d ∣ N
  let S := D.filter fun d => ∀ p : ℕ, p.Prime → K < p →
      p ≤ 2*K^2 ∨ p^5 ≤ N^2 → ¬ p ∣ N+d^2
  let R := S.biUnion fun d => (N+d^2).primeFactors.filter fun p =>
      2*K^2 < p ∧ N^2 < p^5 ∧ p^2*d ≤ N+d^2
  have hl : D.card * Nat.log 2 K < K * S.card := h1 n hn
  have hu : K * R.card ≤ D.card * Nat.log 2 K := h2 n hn
  by_contra bad
  let f := fun d : ℕ => (d+N/d).minFac
  have obs : ∀ d ∈ S, d < K^2 ∧ (f d).Prime ∧ 2*K^2 < f d ∧
      f d ∣ N+d^2 ∧ f d ∈ R := by
    intro d hd
    obtain ⟨hdD,hs⟩ := mem_filter.mp hd
    obtain ⟨hb,hdiv⟩ := mem_filter.mp hdD
    have hdK := mem_range.mp hb
    have hN : 0 < N := primorial_pos _
    have hd0 := Nat.pos_of_dvd_of_pos hdiv hN
    have he : d*(N/d)=N := Nat.mul_div_cancel' hdiv
    have he0 : 0 < N/d := Nat.div_pos (Nat.le_of_dvd hN hdiv) hd0
    have hval : 1 < d+N/d := by omega
    have hnp : ¬(d+N/d).Prime := fun h => bad ⟨d,hdiv,h,hdK⟩
    have hp : (f d).Prime := Nat.minFac_prime (by omega)
    have hf : f d ∣ d+N/d := Nat.minFac_dvd _
    have hK : K < f d := small he hp hf
    have hid : (d+N/d)*d = N+d^2 := by nlinarith
    have hfd : f d ∣ N+d^2 := by rw [← hid]; exact dvd_mul_of_dvd_left hf d
    have hbig : 2*K^2 < f d := lt_of_not_ge fun h => hs (f d) hp hK (Or.inl h) hfd
    have hbig' : N^2 < (f d)^5 := lt_of_not_ge fun h => hs (f d) hp hK (Or.inr h) hfd
    have hsq : (f d)^2 ≤ d+N/d := Nat.minFac_sq_le_self (by omega) hnp
    refine ⟨hdK,hp,hbig,hfd,mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨?_,hbig,hbig',?_⟩⟩⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp,hfd,by omega⟩
    · exact (Nat.mul_le_mul_right d hsq).trans hid.le
  have hle : S.card ≤ R.card := by
    refine card_le_card_of_injOn f (fun d hd => (obs d hd).2.2.2.2) ?_
    intro a ha b hb he
    obtain ⟨haK,hp,hbig,hda,_⟩ := obs a ha
    obtain ⟨hbK,_,_,hdb,_⟩ := obs b hb
    rw [← he] at hdb
    exact uniqueHit hp hbig haK hbK hda hdb
  exact hl.not_ge ((Nat.mul_le_mul_left K hle).trans hu)

end OMA.R_oeis_a295741_R1_H2_R1

