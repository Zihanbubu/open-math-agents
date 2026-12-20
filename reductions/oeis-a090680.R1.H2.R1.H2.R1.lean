import OMAReductions.R_oeis_a090680_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a090680_R1_H2_R1_H2_R1
open OMA.S_oeis_a090680

/-- A consecutive-gap envelope with leading constant 5/4. -/
def H1 : Prop :=
  ∀ p q : ℕ, 241 ≤ p → p.Prime → q.Prime → p < q →
    (∀ t, p < t → t < q → ¬ Nat.Prime t) → 
      4*(q-p) ≤ 5*(Nat.sqrt p+1)

/-- Only for exceptional gaps exceeding the width, exclude
the last quarter of each possible residue interval. -/
def H2 : Prop :=
  ∀ p q : ℕ, 241 ≤ p → p.Prime → q.Prime → p < q →
    (∀ t, p < t → t < q → ¬ Nat.Prime t) → 
      ∀ d : ℕ, p < d*d → d < q-p → 4*(p%d) ≤ 3*d

theorem bracket (n : ℕ) (hn : 250 < n) :
    ∃ p q : ℕ, 241 ≤ p ∧ p.Prime ∧ q.Prime ∧ p ≤ n ∧ n < q ∧
      ∀ t, p < t → t < q → ¬ Nat.Prime t := by
  let p := Nat.findGreatest Nat.Prime n
  have h241 : Nat.Prime 241 := by norm_num
  have hp : p.Prime := Nat.findGreatest_spec (by omega : 241 ≤ n) h241
  have hp241 : 241 ≤ p := Nat.le_findGreatest (by omega : 241 ≤ n) h241
  have hpn : p ≤ n := Nat.findGreatest_le _
  have he : ∃ x, n+1 ≤ x ∧ Nat.Prime x := Nat.exists_infinite_primes _
  obtain ⟨hqn,hq⟩ := Nat.find_spec he
  refine ⟨p,Nat.find he,hp241,hp,hq,hpn,hqn,?_⟩
  intro t hpt htq ht
  by_cases h : t ≤ n
  · exact hpt.not_ge (Nat.le_findGreatest h ht)
  · exact htq.not_ge (Nat.find_min' he ⟨by omega,ht⟩)

/-- Distance from an integer below a multiple to that multiple. -/
theorem firstMultiple {p n d : ℕ} (h : p < n) (hd : d ∣ n) :
    p+d ≤ n+p%d := by
  have hdiv : d ∣ n-d*(p/d) := Nat.dvd_sub hd (dvd_mul_right _ _)
  have := Nat.mod_add_div p d
  have := Nat.le_of_dvd (by omega : 0 < n-d*(p/d)) hdiv
  omega

theorem main : H1 → H2 → OMA.R_oeis_a090680_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨p,q,hp0,hp,hq,hpn,hnq,hgap⟩ := bracket n hn
  have hpq := hpn.trans_lt hnq
  have hg := h1 p q hp0 hp hq hpq hgap
  let d := A033677 n
  have hd : d ∣ n ∧ n ≤ d*d := by
    apply Nat.sInf_mem (s := {v : ℕ | v ∣ n ∧ n ≤ v*v})
    exact ⟨n,dvd_refl _,by nlinarith⟩
  have hdn := hd.1
  have hsq := hd.2
  have hd2 : 2 ≤ d := by
    by_contra! h
    nlinarith
  have hend : q ≠ n+d := by
    intro e
    have hdiv : d ∣ q := by rw [e]; exact dvd_add hdn (dvd_refl _)
    rcases hq.eq_one_or_self_of_dvd d hdiv with h|h <;> omega
  refine ⟨q,hq,hnq,?_⟩
  by_cases he : p = n
  · have heq : d=n := by
      rw [he] at hp
      rcases hp.eq_one_or_self_of_dvd d hdn with h|h <;> omega
    have hs : 2*(Nat.sqrt p+1) ≤ p := by
      by_contra! e
      have : 10 ≤ Nat.sqrt p := by omega
      nlinarith [Nat.sqrt_le p]
    omega
  have hlt : p < n := by omega
  have hpd := hlt.trans_le hsq
  have hs : Nat.sqrt p < d := Nat.sqrt_lt.mpr hpd
  by_contra! h
  have hmod := h2 p q hp0 hp hq hpq hgap d hpd (by omega)
  have hfirstMultiple := firstMultiple hlt hdn
  omega

end OMA.R_oeis_a090680_R1_H2_R1_H2_R1

