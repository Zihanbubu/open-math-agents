import OMAReductions.R_oeis_a282426_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a282426_R1_H2_R1
open Finset OMA.S_oeis_a282426
open scoped Classical
noncomputable section

/- Remove the 2-part of the residual d. S is the small-prime sieve at n^(1/3).
   Split the remaining obstructions at n^(2/5); no factor above sqrt(n)
   needs to be tested. The exceptional inputs have explicit witnesses below. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ∉ [12019,32632,35716,52696,114208,171007,182152,590640] →
    let S := (((range (n+1)) ×ˢ (range 5) ×ˢ (range (n+1))).filter fun t =>
      let d := n - (t.1^4 + 3^t.2.1)
      let m := t.2.2
      t.1^4 + 3^t.2.1 ≤ n ∧ d%4 ≠ 2 ∧ m%4 = 1 ∧ (∃ r : ℕ, d = 2^r*m) ∧
        ∀ p ∈ m.primeFactors, p%4 = 3 → p^3 ≤ n → Even (padicValNat p m))
    2 * (S.filter fun t => ∃ p ∈ t.2.2.primeFactors,
      p%4 = 3 ∧ p^5 ≤ n^2 ∧ ¬ Even (padicValNat p t.2.2)).card ≤ S.card

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n ∉ [12019,32632,35716,52696,114208,171007,182152,590640] →
    let S := (((range (n+1)) ×ˢ (range 5) ×ˢ (range (n+1))).filter fun t =>
      let d := n - (t.1^4 + 3^t.2.1)
      let m := t.2.2
      t.1^4 + 3^t.2.1 ≤ n ∧ d%4 ≠ 2 ∧ m%4 = 1 ∧ (∃ r : ℕ, d = 2^r*m) ∧
        ∀ p ∈ m.primeFactors, p%4 = 3 → p^3 ≤ n → Even (padicValNat p m))
    2 * (S.filter fun t =>
      (∀ p ∈ t.2.2.primeFactors, p%4 = 3 → p^5 ≤ n^2 → Even (padicValNat p t.2.2)) ∧
      ∃ p ∈ t.2.2.primeFactors, p%4 = 3 ∧ p^2 ≤ n ∧ ¬ Even (padicValNat p t.2.2)).card < S.card

lemma represented (n x y z k : ℕ) (hk : k ≤ 4)
    (h : x^4 + 4*y^2 + z^2 + 3^k = n) : 0 < a n := by
  have hf : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic n).prod (Set.finite_Iic 4))))).subset
    rintro ⟨u,v,w,r⟩ ⟨hr,he⟩
    change u^4 + 4*v^2 + w^2 + 3^r = n at he
    have hu : u ≤ u^4 := Nat.le_self_pow (by decide) u
    have hv : v ≤ v^2 := Nat.le_self_pow (by decide) v
    have hw : w ≤ w^2 := Nat.le_self_pow (by decide) w
    have aux : u^4 + 4*v^2 + w^2 ≤ n := by rw [← he]; exact Nat.le_add_right _ _
    exact ⟨show u ≤ n by omega, show v ≤ n by omega, show w ≤ n by omega, hr⟩
  exact (Set.ncard_pos hf).mpr ⟨(x,y,z,k),hk,h⟩

lemma sqrem (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
  rw [Nat.pow_mod]
  have : a%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a%4 <;> decide

lemma cutoff {m n : ℕ} (hm : m%4=1) (hmn : m ≤ n)
    (h : ∀ p ∈ m.primeFactors, p%4=3 → p^2 ≤ n → Even (padicValNat p m)) :
    ∃ x y : ℕ, m = x^2 + y^2 := by
  refine Nat.eq_sq_add_sq_iff.mpr ?_
  intro p hp hr
  by_cases ht : p^2 ≤ n
  · exact h p hp hr ht
  obtain ⟨pp,⟨v,hv⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hlt : v < p := by
    by_contra! bad
    exact ht (by rw [pow_two]; exact (Nat.mul_le_mul_left _ bad).trans (by omega))
  have hv0 : 0 < v := Nat.pos_of_mul_pos_left (show 0 < p*v by rw [← hv]; omega)
  have small : ∃ x y : ℕ, v = x^2 + y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq h3
    obtain ⟨pq,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have le := Nat.le_of_dvd hv0 dv
    have he : q^2 ≤ n := by
      rw [pow_two]
      exact (Nat.mul_le_mul (by omega : q ≤ p) le).trans (by omega)
    have H := h q (Nat.mem_primeFactors.mpr ⟨pq,by rw [hv]; exact dvd_mul_of_dvd_right dv _,by omega⟩) h3 he
    have : Fact q.Prime := ⟨pq⟩
    have nd : ¬ q ∣ p := by
      intro d
      rcases (Nat.dvd_prime pp).mp d with e | e
      · exact pq.ne_one e
      · omega
    rw [hv,padicValNat.mul pp.ne_zero hv0.ne',padicValNat.eq_zero_of_not_dvd nd,zero_add] at H
    exact H
  obtain ⟨x,y,hxy⟩ := small
  rw [hv,Nat.mul_mod,hr,hxy,Nat.add_mod] at hm
  have hx := sqrem x
  have hy := sqrem y
  omega

lemma twoPart (r m : ℕ) (h : ∃ x y : ℕ, m=x^2+y^2) :
    ∃ x y : ℕ, 2^r*m=x^2+y^2 := by
  induction r with
  | zero => simpa
  | succ r ih =>
    obtain ⟨x,y,hxy⟩ := ih
    rw [pow_succ',mul_assoc]
    exact Nat.sq_add_sq_mul (show 2=1^2+1^2 by decide) hxy

theorem main : H1 → H2 → OMA.R_oeis_a282426_R1.H2 := by
  intro h1 h2 n hn
  by_cases exc : n ∈ [12019,32632,35716,52696,114208,171007,182152,590640]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at exc
    rcases exc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact represented 12019 9 30 43 2 (by decide) (by decide)
    · exact represented 32632 13 21 48 1 (by decide) (by decide)
    · exact represented 35716 12 42 89 1 (by decide) (by decide)
    · exact represented 52696 12 87 41 1 (by decide) (by decide)
    · exact represented 114208 15 65 216 3 (by decide) (by decide)
    · exact represented 171007 20 12 102 3 (by decide) (by decide)
    · exact represented 182152 18 111 167 1 (by decide) (by decide)
    · exact represented 590640 25 34 442 3 (by decide) (by decide)
  have hA := h1 n hn exc
  have hB := h2 n hn exc
  let S := (((range (n+1)) ×ˢ (range 5) ×ˢ (range (n+1))).filter fun t =>
      let d := n - (t.1^4 + 3^t.2.1)
      let m := t.2.2
      t.1^4 + 3^t.2.1 ≤ n ∧ d%4 ≠ 2 ∧ m%4 = 1 ∧ (∃ r : ℕ, d = 2^r*m) ∧
        ∀ p ∈ m.primeFactors, p%4 = 3 → p^3 ≤ n → Even (padicValNat p m))
  let A := (S.filter fun t => ∃ p ∈ t.2.2.primeFactors,
      p%4 = 3 ∧ p^5 ≤ n^2 ∧ ¬ Even (padicValNat p t.2.2))
  let B := (S.filter fun t =>
      (∀ p ∈ t.2.2.primeFactors, p%4 = 3 → p^5 ≤ n^2 → Even (padicValNat p t.2.2)) ∧
      ∃ p ∈ t.2.2.primeFactors, p%4 = 3 ∧ p^2 ≤ n ∧ ¬ Even (padicValNat p t.2.2))
  change 2*A.card ≤ S.card at hA
  change 2*B.card < S.card at hB
  have miss : ¬ S ⊆ A ∪ B := by
    intro incl
    have := (card_le_card incl).trans (card_union_le A B)
    omega
  obtain ⟨⟨x,k,m⟩,hs,out⟩ := not_subset.mp miss
  obtain ⟨fin,bnd,par,hm,⟨r,he⟩,_⟩ := mem_filter.mp hs
  have hk : k ≤ 4 := by
    have := mem_range.mp (mem_product.mp (mem_product.mp fin).2).1
    change k < 5 at this
    omega
  change x^4+3^k ≤ n at bnd
  change (n-(x^4+3^k))%4 ≠ 2 at par
  change n-(x^4+3^k) = 2^r*m at he
  have le : m ≤ n := by
    have hmul := Nat.le_mul_of_pos_left m (show 0 < 2^r by positivity)
    rw [← he] at hmul
    exact hmul.trans (Nat.sub_le _ _)
  have mid : ∀ p ∈ m.primeFactors, p%4=3 → p^5 ≤ n^2 → Even (padicValNat p m) := by
    intro p hp hr hb
    by_contra nh
    exact out (mem_union_left _ (mem_filter.mpr ⟨hs,p,hp,hr,hb,nh⟩))
  have cut : ∀ p ∈ m.primeFactors, p%4=3 → p^2 ≤ n → Even (padicValNat p m) := by
    intro p hp hr hb
    by_contra nh
    exact out (mem_union_right _ (mem_filter.mpr ⟨hs,mid,p,hp,hr,hb,nh⟩))
  obtain ⟨u,v,huv⟩ := twoPart r m (cutoff hm le cut)
  have H : n-(x^4+3^k) = u^2+v^2 := he.trans huv
  have even : 2 ∣ u ∨ 2 ∣ v := by
    by_contra! bad
    obtain ⟨a,ha⟩ := Nat.odd_iff.mpr (show u%2=1 by omega)
    obtain ⟨c,hc⟩ := Nat.odd_iff.mpr (show v%2=1 by omega)
    apply par
    rw [H,ha,hc,show (2*a+1)^2+(2*c+1)^2=2+4*(a^2+a+c^2+c) by ring]
    omega
  rcases even with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact represented n x y v k hk (by rw [show 4*y^2=(2*y)^2 by ring]; omega)
  · exact represented n x y u k hk (by rw [show 4*y^2=(2*y)^2 by ring]; omega)

end
end OMA.R_oeis_a282426_R1_H2_R1

