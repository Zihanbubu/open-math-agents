import OMAReductions.R_OeisA76495_conjecture_R1

-- Reduction OeisA76495.conjecture.R1.H1.R2 of step OeisA76495.conjecture.R1.H1
-- Credit: @Zihanbubu

/-!
Recover the largest prime power from the cofactor.

For m obtained by stripping p^e with p the largest prime, put s = sigma(m)
and d = m - s%m. A telescoping abundancy estimate forces the multiplier
to be s/m + 1. For e=1 there is one possible quotient prime.
For e>=2 even the base and the entire prime power are determined:
p = s/d + 1 and p^e = (p-1) * ((d+5)/(s%d)) + 1.
The hypotheses concern two tests on m only. Neither searches over
extensions of m or invokes sigma at the putative extended number.
-/
namespace OMA.R_OeisA76495_conjecture_R1_H1_R2

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
    let s := sigma 1 m
    let d := m - s % m
    let b := (s-5)/d
    d ∣ s-5 → (∀ q ∈ m.primeFactors, q < b) → ¬ b.Prime

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
    let s := sigma 1 m
    let d := m - s % m
    let b := s/d+1
    let h := s%d
    let w := (b-1)*((d+5)/h)+1
    b.Prime → (∀ q ∈ m.primeFactors, q < b) → h ∣ d+5 →
      b ^ Nat.log b w ≠ w

theorem strip {n : ℕ} (hn : 1 < n) :
    ∃ p m e : ℕ, p.Prime ∧ 0 < m ∧ 0 < e ∧ n = p^e*m ∧
      (∀ q ∈ m.primeFactors, q < p) ∧
      n.primeFactors ⊆ insert p m.primeFactors ∧ p ∈ n.primeFactors ∧
      sigma 1 n = (∑ j ∈ range (e+1), p^j)*sigma 1 m := by
  have h0 : n ≠ 0 := by omega
  have ht := Nat.nonempty_primeFactors.mpr hn
  let p := n.primeFactors.max' ht
  have hp : p ∈ n.primeFactors := max'_mem _ _
  have pi := Nat.prime_of_mem_primeFactors hp
  let m := n / p^(n.factorization p)
  have hm : 0 < m := Nat.ordCompl_pos p h0
  have he : 0 < n.factorization p :=
    (pi.dvd_iff_one_le_factorization h0).mp (Nat.dvd_of_mem_primeFactors hp)
  have hn' : p^n.factorization p*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : p.Coprime m := Nat.coprime_ordCompl pi h0
  refine ⟨p,m,n.factorization p,pi,hm,he,hn'.symm,?_,?_,hp,?_⟩
  · intro q hq
    have hqn := (Nat.dvd_of_mem_primeFactors hq).trans (show m ∣ n from Nat.ordCompl_dvd n p)
    have hu := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,hqn,h0⟩
    exact lt_of_le_of_ne (le_max' _ _ hu) (fun e => Nat.not_dvd_ordCompl pi h0
      (show p ∣ m by rw [← e]; exact Nat.dvd_of_mem_primeFactors hq))
  · intro q hq
    have h := Nat.dvd_of_mem_primeFactors hq
    have hpi := Nat.prime_of_mem_primeFactors hq
    rw [← hn'] at h
    rcases hpi.dvd_mul.mp h with a|a
    · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hpi pi).mp (hpi.dvd_of_dvd_pow a)))
    · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hpi,a,hm.ne'⟩)
  · calc
      sigma 1 n = sigma 1 (p^n.factorization p*m) := congrArg (sigma 1) hn'.symm
      _ = _ := by rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
        sigma_one_apply_prime_pow pi]

theorem smooth (P m : ℕ) (hp : 2 ≤ P) (hm : 0 < m)
    (hf : ∀ q ∈ m.primeFactors, q < P) : sigma 1 m ≤ (P-1)*m := by
  induction P using Nat.strong_induction_on generalizing m with
  | h P ih =>
    by_cases h : m = 1
    · subst m
      rw [isMultiplicative_sigma.map_one, mul_one]
      omega
    obtain ⟨q,t,e,hq,ht,_,eq,hq',_,hqmem,hs⟩ := strip (show 1 < m by omega)
    have hlt := hf q hqmem
    have hb := ih q hlt t hq.two_le ht hq'
    have hg : (∑ j ∈ range (e+1), q^j)*(q-1) ≤ q*q^e := by
      rw [geom_sum_mul_of_one_le (by have := hq.two_le; omega), pow_succ', Nat.sub_le_iff_le_add]
      omega
    rw [hs]
    calc
      _ ≤ (∑ j ∈ range (e+1), q^j)*((q-1)*t) := Nat.mul_le_mul_left _ hb
      _ ≤ q*q^e*t := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hg
      _ ≤ (P-1)*m := by rw [mul_assoc, ← eq]; exact Nat.mul_le_mul_right _ (by omega)

theorem gap {s m p a g k : ℕ} (hm : 0 < m) (_ha : 0 < a) (hg : 0 < g)
    (hs : 5 < s) (hu : s ≤ (p-1)*m) (hgeo : g*(p-1)+1 = a)
    (he : (g+a)*s = 5 + a*m*k) :
    (m-s%m)*a + 5 = g*s := by
  have lo : 5 < g*s := by nlinarith
  have hi : g*s < a*m := by
    calc
      _ ≤ g*((p-1)*m) := Nat.mul_le_mul_left _ hu
      _ = (g*(p-1))*m := by ring
      _ < a*m := Nat.mul_lt_mul_of_pos_right (by omega) hm
  have ql : s < m*k := by
    by_contra! h
    nlinarith only [he,lo,Nat.mul_le_mul_left a h]
  have qu : m*k < s+m := by
    by_contra! h
    nlinarith only [he,hi,Nat.mul_le_mul_left a h]
  have e := Nat.mod_add_div s m
  have r := Nat.mod_lt s hm
  have hk : k = s/m+1 := by
    rcases lt_trichotomy k (s/m+1) with h|h|h
    · have := Nat.mul_le_mul_left m (show k ≤ s/m by omega)
      omega
    · exact h
    · have := Nat.mul_le_mul_left m (show s/m+2 ≤ k by omega)
      nlinarith
  have ed : m-s%m + s = m*k := by rw [hk,mul_add,mul_one]; omega
  nlinarith only [he,congrArg (a * ·) ed]

theorem recover {s d p e g : ℕ} (hd : 0 < d) (hp : 5 < p) (he : 0 < e)
    (hg : g = ∑ j ∈ range e, p^j) (hgeo : g*(p-1)+1 = p^e)
    (h : d*p^e + 5 = g*s) :
    (d ∣ s-5 ∧ (s-5)/d = p) ∨
    (s/d+1 = p ∧ s%d ∣ d+5 ∧ (p-1)*((d+5)/(s%d))+1 = p^e) := by
  by_cases he1 : e = 1
  · left
    have hg1 : g = 1 := by simp [hg,he1]
    rw [he1,pow_one,hg1,one_mul] at h
    have hs : s-5=d*p := by omega
    rw [hs]
    exact ⟨dvd_mul_right _ _, Nat.mul_div_cancel_left _ hd⟩
  right
  have hlarge : p+1 ≤ g := by
    rw [hg]
    have hh : range 2 ⊆ range e := range_mono (by omega)
    have ht := sum_le_sum_of_subset_of_nonneg (f := fun j => p^j) hh (fun _ _ _ => Nat.zero_le _)
    simpa [sum_range_succ,add_comm] using ht
  have hid : g*s = g*((p-1)*d)+(d+5) := by
    nlinarith only [h,congrArg (d * ·) hgeo]
  have hgt : (p-1)*d < s := by
    by_contra! hh
    have := Nat.mul_le_mul_left g hh
    omega
  let r := s - (p-1)*d
  have hr : 0 < r := by dsimp [r]; omega
  have hsum : s = d*(p-1) + r := by rw [mul_comm]; dsimp [r]; omega
  have hrid : g*r = d+5 := by
    rw [hsum] at hid
    nlinarith only [hid]
  have hrd : r < d := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul hlarge hh]
  have hrem : s%d = r := by
    rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt hrd]
  have heq := Nat.mod_add_div s d
  rw [hrem] at heq
  have hdiv : s/d=p-1 := Nat.eq_of_mul_eq_mul_left hd (by omega)
  refine ⟨by omega,?_,?_⟩
  · rw [hrem,← hrid]; exact dvd_mul_left _ _
  · rw [hrem,← hrid,Nat.mul_div_cancel _ hr,mul_comm]; exact hgeo

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1.H1 := by
  intro once higher n hn hc _ hmod
  have hn1 : 1 < n := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  obtain ⟨p,m,e,hp,hm,he,eq,small,sub,_,hs⟩ := strip hn1
  have cardm : 4 ≤ m.primeFactors.card := by
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  have mm : 5 < m := by
    by_contra! h
    have subm : m.primeFactors ⊆ Icc 2 m := fun q hq =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).two_le,
        Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hq)⟩
    have hsize := card_le_card subm
    rw [Nat.card_Icc] at hsize
    have hm5 : m = 5 := by omega
    rw [hm5, (by decide : Nat.Prime 5).primeFactors, card_singleton] at cardm
    omega
  have pb : 5 < p := by
    have hsub : n.primeFactors ⊆ Icc 2 p := by
      intro q hq
      have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
      rcases mem_insert.mp (sub hq) with rfl|r
      · exact mem_Icc.mpr ⟨hq2,le_rfl⟩
      · exact mem_Icc.mpr ⟨hq2,(small _ r).le⟩
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hodd : Odd m := by
    rw [eq, Nat.odd_mul] at hn
    exact hn.2
  let g := ∑ j ∈ range e, p^j
  let s := sigma 1 m
  let d := m - s%m
  have hd : 0 < d := Nat.sub_pos_of_lt (Nat.mod_lt _ hm)
  have hsum : 5 < s := by
    apply lt_of_lt_of_le mm
    dsimp [s]
    rw [sigma_one_apply]
    exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m hm.ne')
  have hg : 0 < g := by
    apply sum_pos (fun j _ => pow_pos hp.pos j)
    exact nonempty_range_iff.mpr he.ne'
  have hgeo : g*(p-1)+1 = p^e := by
    dsimp [g]
    rw [geom_sum_mul_of_one_le hp.one_lt.le]
    have : 0 < p^e := pow_pos hp.pos _
    omega
  have htotal := Nat.mod_add_div (sigma 1 n) n
  rw [hmod,hs,sum_range_succ] at htotal
  have hcalc : (g+p^e)*s = 5+p^e*m*(sigma 1 n / n) := by
    rw [← eq,hs,sum_range_succ]; exact htotal.symm
  have key := gap hm (pow_pos hp.pos e) hg hsum (smooth p m hp.two_le hm small) hgeo hcalc
  rcases recover hd pb he (show g = ∑ j ∈ range e, p^j from rfl) hgeo key with a|a
  · apply once m hodd cardm a.1
    · change ∀ q ∈ m.primeFactors, q < (s-5)/d
      rw [a.2]; exact small
    · change ((s-5)/d).Prime
      rw [a.2]; exact hp
  · have ex := higher m hodd cardm
    change (s/d+1).Prime → (∀ q ∈ m.primeFactors, q < s/d+1) →
      s%d ∣ d+5 → (s/d+1) ^ Nat.log (s/d+1) ((s/d+1-1)*((d+5)/(s%d))+1) ≠
        (s/d+1-1)*((d+5)/(s%d))+1 at ex
    rw [a.1,a.2.2,Nat.log_pow hp.one_lt] at ex
    exact ex hp small a.2.1 rfl


end OMA.R_OeisA76495_conjecture_R1_H1_R2
