import FormalConjectures.OEIS.«5153»

-- Reduction OeisA5153.conjecture.R2 of Practical numbers
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A progression of dyadic modulus about n^(2/5) versus a short
cofactor sieve. Inspired by AlfredMelson's remainder argument in
R1.H2.R1 and the question in note 783426. Here size alone separates
the divisor sets, including for composite and non-coprime multipliers. -/
namespace OMA.R_OeisA5153_conjecture_R2
open Finset
open scoped Classical

private lemma grow {q r : ℕ} (hq : 0<q) (hr : 0<r) (small : r≤q+1)
    (good : Nat.IsPractical q) : Nat.IsPractical (r*q) := by
  intro x hx
  have rem := Nat.mod_lt x hr
  obtain ⟨A,hA,a⟩ := good (x%r) (by omega)
  obtain ⟨B,hB,b⟩ := good (x/r)
    ((Nat.div_le_div_right hx).trans (by rw [Nat.mul_div_cancel_left _ hr]))
  have nz : r*q ≠ 0 := by positivity
  have inj : Set.InjOn (r*·) (B : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h
  have dis : Disjoint A (B.image (r*·)) := by
    rw [disjoint_left]
    intro i hi ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have pos := Nat.pos_of_mem_divisors (hB hj)
    have ge := Nat.le_mul_of_pos_right r pos
    have le : r*j ≤ ∑ t ∈ A, t := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hi
    omega
  refine ⟨A ∪ B.image (r*·), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with ht|ht
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hA ht)).1.trans (dvd_mul_left ..),nz⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hB hj)).1,nz⟩
  · rw [sum_union dis,sum_image inj,← Finset.mul_sum,← b,← a,Nat.mod_add_div]

private lemma binary (k : ℕ) : Nat.IsPractical (2^k) := by
  induction k with
  | zero => simpa using OeisA5153.a_1.2
  | succ k ih =>
    rw [pow_succ']
    have h : 0 < 2^k := by positivity
    exact grow h (by decide) (by omega) ih

private def D (n : ℕ) := 2^(Nat.log 32 (n^2)+1)
private def budget (n : ℕ) := 2*n / (D n * (n.log2+1))
private def P (n : ℕ) := (range n).filter fun p => p.Prime ∧ D n ∣ n-p
private def fit (h m : ℕ) : Prop :=
  ∃ a b : ℕ, m=a*b ∧ a≤h+1 ∧ b≤a*h+1

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → n ≤ 1000000 →
    ∃ p q : ℕ, p.Prime ∧ OeisA5153.A q ∧ n = p+q
def H2 : Prop := ∀ n : ℕ, 1000000<n → Odd n → budget n < (P n).card
def H3 : Prop := ∀ n : ℕ, 1000000<n → Odd n →
    ((Icc 1 ((n-1)/D n)).filter fun m => (n-D n*m).Prime ∧ ¬fit (D n) m).card ≤ budget n

theorem main : H1 → H2 → H3 → type_of% @OeisA5153.conjecture := by
  intro small supply sieve n hn odd
  by_cases b : n ≤ 1000000
  · exact small n hn odd b
  have big := lt_of_not_ge b
  have pos : 0 < D n := by unfold D; positivity
  let m (p : ℕ) := (n-p)/D n
  have key : ∀ p ∈ P n, D n * m p = n-p := fun p h =>
    Nat.mul_div_cancel' (mem_filter.mp h).2.2
  by_contra fail
  apply not_le_of_gt (supply n big odd)
  refine le_trans (card_le_card_of_injOn m ?_ ?_) (sieve n big odd)
  · intro p hp
    have e := key p hp
    obtain ⟨i,hp',_⟩ := mem_filter.mp hp
    have lt := mem_range.mp i
    have pp := hp'.pos
    have pm : 0 < m p := by
      by_contra! h
      rw [show m p = 0 by omega,mul_zero] at e
      omega
    have ub : m p ≤ (n-1)/D n := Nat.div_le_div_right (by omega)
    have pr : (n - D n * m p).Prime := by rw [e,Nat.sub_sub_self lt.le]; exact hp'
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pm,ub⟩,pr,?_⟩
    rintro ⟨a,c,eq,ha,hc⟩
    have ac : 0 < a*c := eq ▸ pm
    have pa : 0<a := Nat.pos_of_mul_pos_right ac
    have pc : 0<c := Nat.pos_of_mul_pos_left ac
    have g := grow pos pa ha (binary _)
    have t := grow (by positivity) pc hc g
    apply fail
    refine ⟨p,c*(a*D n),hp',⟨by positivity,t⟩,?_⟩
    have q : c*(a*D n)=n-p := by rw [←e,eq];ring
    omega
  · intro p hp q hq eq
    have u := key p hp
    have v := key q hq
    have h := mem_range.mp (mem_filter.mp hp).1
    have t := mem_range.mp (mem_filter.mp hq).1
    rw [eq] at u
    omega

end OMA.R_OeisA5153_conjecture_R2
