import OMAReductions.R_OeisA1157_conjecture_R3
import Mathlib.Tactic
import Mathlib.Algebra.GCDMonoid.Finset

/-! Encode a generalized collision as a pair of ordinary primitive friendly numbers
with identical prime support. Only the ordinary divisor sum occurs in the remaining
arithmetic problem; a single gcd encodes all possible degrees.
The union-of-support shift is inspired by Pockenauer-AI's R2. Cancellation of
equal prime-power factors follows the principle in JamesSlash's R1. -/

-- Credit: @Zihanbubu
namespace OMA.R_OeisA1157_conjecture_R3_H1_R1

open ArithmeticFunction Finset

-- Group the ordinary divisor exponents into blocks of length k.
def H1 : Prop :=
  ∀ (k n : ℕ) (s : Finset ℕ), 0 < k → 0 < n →
    (∀ p ∈ s, Nat.Prime p) → n.primeFactors ⊆ s →
    let w := ∏ p ∈ s, p^(k-1)
    (sigma 1 (w*n^k) : ℚ) / (w*n^k : ℕ) =
      ((sigma 1 w : ℚ) / w) * ((sigma k n : ℚ) / (n : ℚ)^k)

-- An ordinary friendly pair can be tested for all degrees by one finite gcd.
def H2 : Prop :=
  ∀ U V : ℕ, 0 < U → 0 < V → Odd U → Odd V → U ≠ V →
    U.primeFactors = V.primeFactors →
    (∀ p ∈ U.primeFactors, U.factorization p ≠ V.factorization p) →
    sigma 1 U * V = sigma 1 V * U →
    U.primeFactors.gcd (fun p => Nat.gcd (U.factorization p+1) (V.factorization p+1)) = 1

theorem primitive_pair (f : ℕ → ℚ) (pos : ∀ t, 0 < t → 0 < f t)
    (mult : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a * f b)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (on' : Odd n) (om : Odd m)
    (ne : n ≠ m) (he : f n = f m) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Odd u ∧ Odd v ∧ u ≠ v ∧ f u = f v ∧
      ∀ p ∈ u.primeFactors ∪ v.primeFactors, u.factorization p ≠ v.factorization p := by
  classical
  by_cases ok : ∀ p ∈ n.primeFactors ∪ m.primeFactors, n.factorization p ≠ m.factorization p
  · exact ⟨n,m,hn,hm,on',om,ne,he,ok⟩
  push Not at ok
  obtain ⟨p,hp,eq⟩ := ok
  have pp : p.Prime := (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors
    Nat.prime_of_mem_primeFactors
  have ep : n.factorization p ≠ 0 := by
    rcases Finset.mem_union.mp hp with a|a
    · exact Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ a)
    · rw [eq]
      exact Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ a)
  let q := p^(n.factorization p)
  let x := ordCompl[p] n
  let y := ordCompl[p] m
  have qx : q*x = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have qy : q*y = m := by simpa [q,y,eq] using Nat.ordProj_mul_ordCompl_eq_self m p
  have hx : 0 < x := Nat.ordCompl_pos p hn.ne'
  have hy : 0 < y := Nat.ordCompl_pos p hm.ne'
  have hq : 1 < q := one_lt_pow₀ pp.one_lt ep
  have cx : q.Coprime x := (Nat.coprime_ordCompl pp hn.ne').pow_left _
  have cy : q.Coprime y := (Nat.coprime_ordCompl pp hm.ne').pow_left _
  have small : x < n := by rw [← qx]; nlinarith
  have xy : f x = f y := by
    rw [← qx, ← qy, mult cx, mult cy] at he
    exact mul_left_cancel₀ (pos q (by omega)).ne' he
  exact primitive_pair f pos mult x y hx hy
    (on'.of_dvd_nat ⟨q,qx.symm.trans (Nat.mul_comm ..)⟩)
    (om.of_dvd_nat ⟨q,qy.symm.trans (Nat.mul_comm ..)⟩)
    (fun h => ne (qx.symm.trans ((congrArg (q*·) h).trans qy))) xy
termination_by n

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R3.H1 := by
  intro block friendly k hk n m hn hm ne on' om he
  let f := fun t : ℕ => (sigma k t : ℚ)/(t : ℚ)^k
  have rat : f n = f m := by
    obtain ⟨an,bn⟩ := OMA.R_OeisA1157_conjecture_R3.ratio_bounds k n hk hn
    obtain ⟨am,bm⟩ := OMA.R_OeisA1157_conjecture_R3.ratio_bounds k m hk hm
    rw [OMA.R_OeisA1157_conjecture_R3.fract_eq_self_sub_one an bn,
      OMA.R_OeisA1157_conjecture_R3.fract_eq_self_sub_one am bm] at he
    exact sub_left_inj.mp he
  have pos (t : ℕ) (ht : 0 < t) : 0 < f t := by
    dsimp [f]; exact div_pos (by exact_mod_cast sigma_pos k t ht.ne') (by positivity)
  have mult {a b : ℕ} (hc : a.Coprime b) : f (a*b) = f a * f b := by
    dsimp [f]; rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.cast_mul, Nat.cast_mul, mul_pow]; ring
  obtain ⟨u,v,hu,hv,ou,ov,uv,rat',prim⟩ := primitive_pair f pos mult n m hn hm on' om ne rat
  let s := u.primeFactors ∪ v.primeFactors
  let w := ∏ p ∈ s, p^(k-1)
  let U := w*u^k
  let V := w*v^k
  have ps (p : ℕ) (hp : p ∈ s) : p.Prime :=
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have wpos : 0 < w := prod_pos fun p hp => pow_pos (ps p hp).pos _
  have wo : Odd w := by
    apply Finset.prod_induction (fun p : ℕ => p^(k-1)) (fun t : ℕ => Odd t) (fun _ _ => Odd.mul) (by decide)
    intro p hp
    exact ((mem_union.mp hp).elim (fun h => ou.of_dvd_nat (Nat.dvd_of_mem_primeFactors h))
      (fun h => ov.of_dvd_nat (Nat.dvd_of_mem_primeFactors h))).pow
  have qw (p : ℕ) : w.factorization p = if p ∈ s then k-1 else 0 := by
    dsimp [w]
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (ps q hq).ne_zero)]
    calc
      _ = ∑ q ∈ s, if p = q then k-1 else 0 := by
        apply sum_congr rfl
        intro q hq
        rw [(ps q hq).factorization_pow]
        by_cases h : p = q <;> simp [Finsupp.single_apply,eq_comm,h]
      _ = _ := by simp
  have data (x : ℕ) (hx : 0 < x) (sub : x.primeFactors ⊆ s) :
      (w*x^k).primeFactors = s ∧
      ∀ p ∈ s, (w*x^k).factorization p + 1 = k*(x.factorization p+1) := by
    have ex (p : ℕ) : (w*x^k).factorization p =
        (if p ∈ s then k-1 else 0) + k*x.factorization p := by
      simp [Nat.factorization_mul wpos.ne' (pow_ne_zero k hx.ne'), qw, Nat.factorization_pow]
    constructor
    · ext p
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,ex]
      by_cases hp : p ∈ s
      · simp [hp]; omega
      · have hn' : p ∉ x.primeFactors := fun h => hp (sub h)
        rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at hn'
        simp [hp,hn']
    · intro p hp
      rw [ex,if_pos hp,Nat.mul_add,Nat.mul_one]
      omega
  obtain ⟨hsU,eU⟩ := data u hu subset_union_left
  obtain ⟨hsV,eV⟩ := data v hv subset_union_right
  have Up : 0 < U := Nat.mul_pos wpos (pow_pos hu k)
  have Vp : 0 < V := Nat.mul_pos wpos (pow_pos hv k)
  have une : U ≠ V := by
    intro same
    exact uv ((Nat.pow_left_injective (by omega : k ≠ 0))
      (Nat.eq_of_mul_eq_mul_left wpos same))
  have fr : (sigma 1 U : ℚ) / U = (sigma 1 V : ℚ) / V := by
    change (sigma 1 (w*u^k) : ℚ) / (w*u^k : ℕ) = (sigma 1 (w*v^k) : ℚ) / (w*v^k : ℕ)
    rw [block k u s (by omega) hu ps subset_union_left, block k v s (by omega) hv ps subset_union_right]
    exact congrArg (_ * ·) rat'
  have cross : sigma 1 U * V = sigma 1 V * U := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast Up.ne' : (U:ℚ) ≠ 0)
      (by exact_mod_cast Vp.ne' : (V:ℚ) ≠ 0)).mp fr
  have dif (p : ℕ) (hp : p ∈ U.primeFactors) : U.factorization p ≠ V.factorization p := by
    have hps : p ∈ s := hsU ▸ hp
    intro eq
    have eq' := (eU p hps).symm.trans ((congrArg (·+1) eq).trans (eV p hps))
    have := Nat.mul_left_cancel (by omega : 0<k) eq'
    exact prim p hps (by omega)
  have gcd1 := friendly U V Up Vp (wo.mul ou.pow) (wo.mul ov.pow) une
    (hsU.trans hsV.symm) dif cross
  have kd : k ∣ U.primeFactors.gcd (fun p => Nat.gcd (U.factorization p+1) (V.factorization p+1)) := by
    apply Finset.dvd_gcd
    intro p hp
    have hps : p ∈ s := hsU ▸ hp
    apply Nat.dvd_gcd
    · exact ⟨_,eU p hps⟩
    · exact ⟨_,eV p hps⟩
  rw [gcd1, Nat.dvd_one] at kd
  omega

end OMA.R_OeisA1157_conjecture_R3_H1_R1
