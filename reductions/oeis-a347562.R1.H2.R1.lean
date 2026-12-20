import OMAReductions.R_oeis_a347562_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a347562_R1_H2_R1
open Finset OMA.S_oeis_a347562
open scoped Classical
noncomputable section

/- Set z=3t. Sieve the odd part m of M=4(n-16^w)-23t^4.
   The second estimate counts pairs of large inert prime factors
   even on inputs which have NOT passed the small prime sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≠ 35283 → n ≠ 74835 →
    let D := ((range 4) ×ˢ (range (n+1)) ×ˢ (range (4*n+1))).filter fun u =>
      let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
      u.2.2%4 = 1 ∧ ∃ r : ℕ, M = 2^r*u.2.2
    let S := D.filter fun u =>
      let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
      ∀ p ∈ u.2.2.primeFactors, p%4 = 3 → p^3 ≤ M → Even (padicValNat p u.2.2)
    S.Nonempty

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≠ 35283 → n ≠ 74835 →
    let D := ((range 4) ×ˢ (range (n+1)) ×ˢ (range (4*n+1))).filter fun u =>
      let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
      u.2.2%4 = 1 ∧ ∃ r : ℕ, M = 2^r*u.2.2
    let S := D.filter fun u =>
      let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
      ∀ p ∈ u.2.2.primeFactors, p%4 = 3 → p^3 ≤ M → Even (padicValNat p u.2.2)
    let T := D.filter fun u =>
      let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
      ∃ p ∈ u.2.2.primeFactors, ∃ q ∈ u.2.2.primeFactors,
        p ≠ q ∧ p%4 = 3 ∧ q%4 = 3 ∧ M < p^3 ∧ M < q^3
    10*T.card ≤ 9*S.card

lemma rep (n w x y z : ℕ) (h : 324*n = 324*(16^w+x^2) + (y^2 + 23*z^4)) :
    0 < a n := by
  have hf : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic (324*n)).prod (Set.finite_Iic (324*n)))))).subset
    rintro ⟨i,j,k,l⟩ ⟨hd,he⟩
    change 16^i + j^2 + (k^2 + 23*l^4)/324 = n at he
    change 324 ∣ k^2 + 23*l^4 at hd
    have hi : i < 16^i := Nat.lt_pow_self (by decide)
    have hj : j ≤ j^2 := Nat.le_self_pow (by decide) j
    have hk : k ≤ k^2 := Nat.le_self_pow (by decide) k
    have hl : l ≤ l^4 := Nat.le_self_pow (by decide) l
    have := Nat.mul_div_cancel' hd
    exact ⟨show i ≤ n by omega,show j ≤ n by omega,show k ≤ 324*n by omega,
      show l ≤ 324*n by omega⟩
  refine (Set.ncard_pos hf).mpr ⟨(w,x,y,z),?_⟩
  change 324 ∣ y^2+23*z^4 ∧ 16^w+x^2+(y^2+23*z^4)/324 = n
  constructor <;> omega

lemma sqrem (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
  rw [Nat.pow_mod]
  have : a%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a%4 <;> decide

lemma norm_of_no_pair (m M : ℕ) (hm : m%4=1)
    (hs : ∀ p ∈ m.primeFactors, p%4=3 → p^3 ≤ M → Even (padicValNat p m))
    (hn : ¬ ∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors,
      p ≠ q ∧ p%4=3 ∧ q%4=3 ∧ M < p^3 ∧ M < q^3) :
    ∃ x y : ℕ, m = x^2 + y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h3
  by_contra odd
  have large : M < p^3 := lt_of_not_ge (fun h => odd (hs p hp h3 h))
  obtain ⟨pp,⟨v,hv⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hv0 : 0 < v := Nat.pos_of_mul_pos_left (show 0 < p*v by rw [← hv]; omega)
  have rest : ∃ x y : ℕ, v = x^2 + y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq3
    obtain ⟨pq,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have d : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pq,by rw [hv]; exact dvd_mul_of_dvd_right dv _,by omega⟩
    have : Fact q.Prime := ⟨pq⟩
    by_cases e : p = q
    · subst p
      rw [hv,padicValNat.mul pp.ne_zero hv0.ne',padicValNat.self pp.one_lt] at odd
      simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at odd ⊢
      omega
    have nd : ¬ q ∣ p := by
      intro d'
      rcases (Nat.dvd_prime pp).mp d' with f | f
      · exact pq.ne_one f
      · exact e f.symm
    have he := hs q d hq3 (le_of_not_gt fun hl => hn ⟨p,hp,q,d,e,h3,hq3,large,hl⟩)
    rw [hv,padicValNat.mul pp.ne_zero hv0.ne',padicValNat.eq_zero_of_not_dvd nd,zero_add] at he
    exact he
  obtain ⟨x,y,hxy⟩ := rest
  rw [hv,Nat.mul_mod,h3,hxy,Nat.add_mod] at hm
  have hx := sqrem x
  have hy := sqrem y
  omega

lemma doubleNorm (r m : ℕ) (h : ∃ x y : ℕ, m=x^2+y^2) :
    ∃ x y : ℕ, 2^r*m=x^2+y^2 := by
  induction r with
  | zero => simpa
  | succ r ih =>
    obtain ⟨x,y,hxy⟩ := ih
    rw [pow_succ',mul_assoc]
    exact Nat.sq_add_sq_mul (show 2=1^2+1^2 by decide) hxy

lemma oriented (n w t a b : ℕ)
    (h : 4*n = 4*16^w + 23*t^4 + (a^2 + b^2)) : 0 < OMA.S_oeis_a347562.a n := by
  have lift (x s : ℕ) (e : 4*n = 4*16^w + 23*t^4 + ((2*x)^2 + s^2)) :
      0 < OMA.S_oeis_a347562.a n := by
    apply rep n w x (9*s) (3*t)
    linarith only [e]
  have ha := sqrem a
  have hb := sqrem b
  have ht : t^4%4=0 ∨ t^4%4=1 := by
    rw [show t^4=(t^2)^2 by ring]
    exact sqrem (t^2)
  have even : a%2=0 ∨ b%2=0 := by
    have ea : a^2%2 = a%2 := by
      rw [Nat.pow_mod]; have hh : a%2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases a%2 <;> decide
    have eb : b^2%2 = b%2 := by
      rw [Nat.pow_mod]; have hh : b%2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases b%2 <;> decide
    omega
  rcases even with e|e
  · obtain ⟨x,hx⟩ := Nat.dvd_of_mod_eq_zero e
    exact lift x b (by rwa [← hx])
  · obtain ⟨x,hx⟩ := Nat.dvd_of_mod_eq_zero e
    exact lift x a (by rwa [← hx,add_comm (b^2)])

theorem main : H1 → H2 → OMA.R_oeis_a347562_R1.H2 := by
  intro h1 h2 n hn
  by_cases e : n=35283
  · subst n; exact rep 35283 2 187 137 1 (by decide)
  by_cases f : n=74835
  · subst n; exact rep 74835 0 181 3482 16 (by decide)
  let D := ((range 4) ×ˢ (range (n+1)) ×ˢ (range (4*n+1))).filter fun u =>
    let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
    u.2.2%4 = 1 ∧ ∃ r : ℕ, M = 2^r*u.2.2
  let S := D.filter fun u =>
    let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
    ∀ p ∈ u.2.2.primeFactors, p%4 = 3 → p^3 ≤ M → Even (padicValNat p u.2.2)
  let T := D.filter fun u =>
    let M := 4*n - (4*16^u.1 + 23*u.2.1^4)
    ∃ p ∈ u.2.2.primeFactors, ∃ q ∈ u.2.2.primeFactors,
      p ≠ q ∧ p%4 = 3 ∧ q%4 = 3 ∧ M < p^3 ∧ M < q^3
  have hs : 0 < S.card := card_pos.mpr (h1 n hn e f)
  have ht : 10*T.card ≤ 9*S.card := h2 n hn e f
  obtain ⟨⟨w,t,m⟩,hS,hT⟩ := exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
  obtain ⟨hd,small⟩ := mem_filter.mp hS
  obtain ⟨_,hm,r,hr⟩ := mem_filter.mp hd
  let M := 4*n - (4*16^w + 23*t^4)
  change m%4 = 1 at hm
  change M = 2^r*m at hr
  have nr := norm_of_no_pair m M hm small (fun h => hT (mem_filter.mpr ⟨hd,h⟩))
  obtain ⟨a,b,hab⟩ := doubleNorm r m nr
  have pos : 0 < M := by rw [hr]; exact Nat.mul_pos (by positivity) (by omega)
  apply oriented n w t a b
  unfold M at pos hr
  omega

end
end OMA.R_oeis_a347562_R1_H2_R1
