import OMAStatements.S_oeis_a174034
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a174034_R1
open Finset OMA.S_oeis_a174034
open scoped Classical
noncomputable section

private theorem small (x : ℕ) (h : ¬(10*x+3).Prime) : 4 ≤ (10*x+3).divisors.card := by
  let n := 10*x+3
  have h1 : n ≠ 1 := by omega
  have h0 : n ≠ 0 := by omega
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime h1
  have lo := pr.two_le
  have sq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
  obtain ⟨q,e⟩ := Nat.minFac_dvd n
  change n=p*q at e
  have le : p ≤ q := Nat.le_of_mul_le_mul_left (by rw [← pow_two];exact sq.trans_eq e) pr.pos
  have ne : p ≠ q := by
    intro eq
    rw [← eq] at e
    have a : p*p%5 = 3 := by omega
    rw [Nat.mul_mod] at a
    have b := Nat.mod_lt p (by decide : 0 < 5)
    interval_cases p%5 <;> norm_num at a
  have b : q < n := by nlinarith
  have sub : ({1,p,q,n} : Finset ℕ) ⊆ n.divisors := by
    intro a ha
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h0⟩
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact Nat.minFac_dvd _
    · exact ⟨p, by rw [e,mul_comm]⟩
    · exact dvd_refl _
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
    card_insert_of_notMem (by simp;omega),card_singleton] at c
  exact c

private theorem adj (t : ℕ) (p : (30*t+1).Prime) (q : (30*t+7).Prime) :
    ∃ i, Nat.nth Nat.Prime i = 30*t+1 ∧ Nat.nth Nat.Prime (i+1) = 30*t+7 := by
  let i := Nat.count Nat.Prime (30*t+1)
  let j := Nat.count Nat.Prime (30*t+7)
  have a : Nat.nth Nat.Prime i = 30*t+1 := Nat.nth_count p
  have b : Nat.nth Nat.Prime j = 30*t+7 := Nat.nth_count q
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ij : i < j := mono.lt_iff_lt.mp (by omega)
  refine ⟨i,a,?_⟩
  by_cases e : j=i+1
  · exact e ▸ b
  let m := Nat.nth Nat.Prime (i+1)
  have l : 30*t+1 < m := a ▸ mono (show i < i+1 by omega)
  have r : m < 30*t+7 := b ▸ mono (show i+1 < j by omega)
  have ht := p.two_le
  have prime : m.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have d (u : ℕ) (g : 2 ≤ u) (s : u ≤ 5) : ¬ u ∣ m :=
    fun h => (Nat.not_prime_of_dvd_of_ne h (by omega) (by omega)) prime
  have h2 := d 2 (by decide) (by decide)
  have h3 := d 3 (by decide) (by decide)
  have h5 := d 5 (by decide) (by decide)
  exfalso
  have : m=30*t+2 ∨ m=30*t+3 ∨ m=30*t+4 ∨ m=30*t+5 ∨ m=30*t+6 := by omega
  rcases this with h|h|h|h|h <;> omega

def H1 : Prop := ∃ L : ℕ, ∀ k : ℕ, L ≤ k →
  let F := fun t => concat10 (concat10 (30*t+1) (30*t+7)) 3
  let W := (Ico (2^k) (2*2^k)).filter fun t =>
    (30*t+1).Prime ∧ (30*t+7).Prime ∧ F t < (F t).minFac^3
  2^k ≤ k^3*W.card

def H2 : Prop := ∀ L : ℕ, ∃ k : ℕ, L < k ∧
  let F := fun t => concat10 (concat10 (30*t+1) (30*t+7)) 3
  let W := (Ico (2^k) (2*2^k)).filter fun t =>
    (30*t+1).Prime ∧ (30*t+7).Prime ∧ F t < (F t).minFac^3
  2*(∑ t ∈ W, (F t).divisors.card) ≤ 7*W.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174034.main := by
  rintro ⟨L,lower⟩ upper
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,b,mean⟩ := upper (L+Nat.nth Nat.Prime N)
  let F := fun t => concat10 (concat10 (30*t+1) (30*t+7)) 3
  let W := (Ico (2^k) (2*2^k)).filter fun t =>
    (30*t+1).Prime ∧ (30*t+7).Prime ∧ F t < (F t).minFac^3
  have count : 2^k ≤ k^3*W.card := lower k (by omega)
  have pos : 0 < W.card := Nat.pos_of_mul_pos_left ((by positivity : 0 < (2:ℕ)^k).trans_le count)
  have ex : ∃ t ∈ W, (F t).Prime := by
    by_contra! no
    have d : 4*W.card ≤ ∑ t ∈ W, (F t).divisors.card := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro t ht
      have eq : F t = 10 * concat10 (30*t+1) (30*t+7) + 3 := by
        change concat10 _ 3 = _
        rw [concat10,show 10 ^ max 1 (Nat.digits 10 3).length = 10 by decide,mul_comm]
      rw [eq]
      exact small _ (eq ▸ no t ht)
    change 2*(∑ t ∈ W, (F t).divisors.card) ≤ 7*W.card at mean
    omega
  obtain ⟨t,ht,g⟩ := ex
  obtain ⟨s,p,q,_⟩ := mem_filter.mp ht
  obtain ⟨i,ip,iq⟩ := adj t p q
  have h := (mem_Ico.mp s).1
  have l : k < 2^k := Nat.lt_two_pow_self
  have lt : N < i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    (by change Nat.nth Nat.Prime N < Nat.nth Nat.Prime i;omega)
  refine ⟨i+1,⟨by omega,?_⟩,by omega⟩
  rw [show primeAt (i+1)=30*t+1 by simpa [primeAt] using ip,
      show primeAt (i+1+1)=30*t+7 by simpa [primeAt] using iq]
  refine ⟨⟨by decide,g⟩,?_⟩
  intro y hy
  obtain ⟨yp,cp⟩ := hy
  have yl := yp.two_le
  change 3 ≤ y
  by_contra! sm
  have ee : y=2 := by omega
  rw [ee,concat10,show 10 ^ max 1 (Nat.digits 10 2).length = 10 by decide] at cp
  have z : 0 < concat10 (30*t+1) (30*t+7) := by unfold concat10;positivity
  exact (Nat.not_prime_of_dvd_of_ne (show 2 ∣ concat10 (30*t+1) (30*t+7)*10+2 by omega)
    (by decide) (by omega)) cp

end
end OMA.R_oeis_a174034_R1
