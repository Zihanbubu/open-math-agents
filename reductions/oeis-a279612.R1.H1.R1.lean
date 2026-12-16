import OMAReductions.R_oeis_a279612_R1
import Mathlib

/-! Norm composition for the nonnegative 1,2,-2 problem of Sun.
Multiplication by the norm-three element gives a large first coordinate.
Alternatively a gap between squares enforces the sign restriction. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a279612_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a279612

private def Binary (m : ℕ) := ∃ u v : ℕ, m = u^2 + 2*v^2

private lemma compose {m n : ℕ} (a : Binary m) (b : Binary n) : Binary (m*n) := by
  obtain ⟨u,v,rfl⟩ := a
  obtain ⟨s,t,rfl⟩ := b
  rcases le_total (v*s) (u*t) with h|h
  · refine ⟨u*s+2*v*t,u*t-v*s,?_⟩
    have e := Nat.sub_add_cancel h
    nlinarith only [congrArg (fun x : ℕ => x^2) e, congrArg (fun x : ℕ => 2*v*s*x) e]
  · refine ⟨u*s+2*v*t,v*s-u*t,?_⟩
    have e := Nat.sub_add_cancel h
    nlinarith only [congrArg (fun x : ℕ => x^2) e, congrArg (fun x : ℕ => 2*u*t*x) e]

private def Split (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p%8 = 1 ∨ p%8 = 3

private lemma fromPrimes (hp : ∀ p : ℕ, p.Prime → p%8 = 1 ∨ p%8 = 3 → Binary p)
    (m : ℕ) (hm : Split m) : Binary m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · exact ⟨0,0,by simp [hz]⟩
    by_cases ho : m = 1
    · exact ⟨1,0,by simp [ho]⟩
    obtain ⟨p, hpr, hd⟩ := Nat.exists_prime_and_dvd ho
    have hb : Binary p := by
      rcases hm p hpr hd with e|e
      · exact ⟨0,1,by simp [e]⟩
      exact hp p hpr e
    have hr := ih (m/p) (Nat.div_lt_self (by omega) hpr.one_lt)
      (fun q hq h => hm q hq (dvd_trans h (Nat.div_dvd_of_dvd hd)))
    simpa only [Nat.mul_div_cancel' hd] using compose hb hr

private def Good (m : ℕ) := ∃ a b : ℕ, m = a^2*b ∧ Split b

private lemma pos {n x y z w : ℕ} (h : P n x y z w) : 0 < a n := by
  have f := Set.finite_Iic n
  have fin : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (f.prod (f.prod (f.prod f))).subset
    rintro ⟨r,s,t,u⟩ ht
    have he : r^2+s^2+t^2+u^2=n := ht.2
    change r ≤ n ∧ s ≤ n ∧ t ≤ n ∧ u ≤ n
    have hh : ∀ v : ℕ, v ≤ v^2 := Nat.le_self_pow (by decide)
    have := hh r
    have := hh s
    have := hh t
    have := hh u
    omega
  exact (Set.ncard_pos fin).mpr ⟨(x,y,z,w),h⟩

private lemma liftNorm {n x d k s w : ℕ}
    (ht : x+2*d = 4^k ∨ x = 4^k+2*d)
    (he : 2*n = 2*x^2 + d^2 + s^2 + 2*w^2) (hs : d ≤ s) : 0 < a n := by
  have parity (u : ℕ) : u^2%2 = u%2 := by
    rw [sq, Nat.mul_mod]
    have : u%2 = 0 ∨ u%2 = 1 := by omega
    rcases this with h|h <;> rw [h]
  have h₁ := parity d
  have h₂ := parity s
  let b := (s-d)/2
  have e : s = 2*b+d := by unfold b; omega
  rw [e] at he
  rcases ht with ht|ht
  · refine pos (x:=x) (y:=b+d) (z:=b) (w:=w) ⟨⟨k,?_⟩,by nlinarith⟩
    have h : (x:ℤ)+2*d=4^k := by exact_mod_cast ht
    push_cast
    linarith
  · refine pos (x:=x) (y:=b) (z:=b+d) (w:=w) ⟨⟨k,?_⟩,by nlinarith⟩
    have h : (x:ℤ)=4^k+2*d := by exact_mod_cast ht
    push_cast
    linarith

private lemma triple {m d : ℕ} (hm : Binary m) (hd : d^2 ≤ m) :
    ∃ s w : ℕ, 3*m = s^2+2*w^2 ∧ d ≤ s := by
  obtain ⟨u,v,rfl⟩ := hm
  have h : d ≤ u+2*v := by nlinarith
  rcases le_total v u with e|e
  · refine ⟨u+2*v,u-v,?_,h⟩
    have := Nat.sub_add_cancel e
    nlinarith
  · refine ⟨u+2*v,v-u,?_,h⟩
    have := Nat.sub_add_cancel e
    nlinarith

private lemma smallMultiple {p a b : ℕ} (hp : p.Prime)
    (ha : a ≤ p.sqrt) (hb : b ≤ p.sqrt) (hn : a ≠ 0 ∨ b ≠ 0)
    (hd : p ∣ a^2 + 2*b^2) : Binary p := by
  have hu : a^2 + 2*b^2 < 3*p := by
    have hs := Nat.sqrt_le' p
    have ha' := Nat.pow_le_pow_left ha 2
    have hb' := Nat.pow_le_pow_left hb 2
    by_contra! h
    have he : p = a*a := by rw [← sq]; omega
    have ha2 : 2 ≤ a := by
      have := hp.two_le
      by_contra! hx
      interval_cases a <;> simp_all
    have hd' : a ∣ p := ⟨a, he⟩
    rcases (Nat.dvd_prime hp).mp hd' with h1|h1
    · omega
    · nlinarith
  obtain ⟨k,hk⟩ := hd
  have hpos : 0 < a^2 + 2*b^2 := by
    rcases hn with hn|hn <;> positivity
  have hk' : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    nlinarith
  interval_cases k
  · simp at hk; omega
  · exact ⟨a,b,by simpa using hk.symm⟩
  · have ha2 : a%2=0 := by
      have h : a^2%2 = a%2 := by
        rw [sq,Nat.mul_mod]
        have : a%2 = 0 ∨ a%2 = 1 := by omega
        rcases this with e|e <;> rw [e]
      omega
    obtain ⟨c,rfl⟩ := Nat.dvd_of_mod_eq_zero ha2
    exact ⟨b,c,by nlinarith⟩

private lemma splitPrime (p : ℕ) (hp : p.Prime) (hc : p%8 = 1 ∨ p%8 = 3) :
    Binary p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_neg_two_iff (show p ≠ 2 from by omega)).mpr hc
  let f : Fin (p.sqrt+1) × Fin (p.sqrt+1) → ZMod p :=
    fun a => (a.1.val : ZMod p) + z * a.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (p.sqrt+1) × Fin (p.sqrt+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x := (a.val : ℤ) - c.val
  let y := (b.val : ℤ) - d.val
  have h₁ := a.isLt
  have h₂ := b.isLt
  have h₃ := c.isLt
  have h₄ := d.isLt
  apply smallMultiple (a:=x.natAbs) (b:=y.natAbs) hp (by unfold x; omega) (by unfold y; omega)
  · by_contra! h
    have hac : a = c := by apply Fin.ext; unfold x y at h; omega
    have hbd : b = d := by apply Fin.ext; unfold x y at h; omega
    exact hne (by rw [hac,hbd])
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  have eq : (x : ZMod p) = -z * y := by
    dsimp [f] at he
    unfold x y
    push_cast
    linear_combination he
  have hx : ((x.natAbs^2 + 2*y.natAbs^2 : ℕ) : ℤ) = x^2 + 2*y^2 := by
    simp [sq_abs]
  rw [← Int.cast_natCast, hx]
  push_cast
  rw [eq, mul_pow, neg_sq, sq z, ← hz]
  ring

/-- Bounded factorization tests. Either orientation certificate may be used. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 6000 → ¬16 ∣ n → n ≠ 111 → n ≠ 967 →
  ∃ x d k m : ℕ, (x+2*d = 4^k ∨ x = 4^k+2*d) ∧ Good m ∧
    ((2*n = 2*x^2+d^2+m ∧ ∀ j : ℕ, x^2+j^2 ≤ n → x^2+j^2+d^2 ≤ n) ∨
     (2*n = 2*x^2+d^2+3*m ∧ d^2 ≤ m))

/-- Above the cutoff only a factorization after removing 3 is requested. -/
def H2 : Prop := ∀ n : ℕ, 6000 < n → ¬16 ∣ n →
  ∃ x d k m : ℕ, (x+2*d = 4^k ∨ x = 4^k+2*d) ∧ Good m ∧
    2*n = 2*x^2+d^2+3*m ∧ d^2 ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a279612_R1.H1 := by
  intro hb ha n hn
  by_cases h : n = 111
  · subst n
    exact pos (x:=9) (y:=1) (z:=5) (w:=2) ⟨⟨0,by decide⟩,by decide⟩
  by_cases h' : n = 967
  · subst n
    exact pos (x:=11) (y:=14) (z:=19) (w:=17) ⟨⟨0,by decide⟩,by decide⟩
  have hh : ∃ x d k m : ℕ, (x+2*d = 4^k ∨ x = 4^k+2*d) ∧ Good m ∧
      ((2*n = 2*x^2+d^2+m ∧ ∀ j : ℕ, x^2+j^2 ≤ n → x^2+j^2+d^2 ≤ n) ∨
       (2*n = 2*x^2+d^2+3*m ∧ d^2 ≤ m)) := by
    rcases le_or_gt n 6000 with hle|hlt
    · exact hb n hle hn h h'
    obtain ⟨x,d,k,m,ht,hg,he⟩ := ha n hlt hn
    exact ⟨x,d,k,m,ht,hg,Or.inr he⟩
  obtain ⟨x,d,k,m,ht,⟨u,v,ev,hv⟩,hc⟩ := hh
  have hb : Binary m := by
    rw [ev]
    exact compose ⟨u,0,by simp⟩ (fromPrimes splitPrime v hv)
  rcases hc with ⟨e,g⟩|⟨e,g⟩
  · obtain ⟨s,w,hs⟩ := hb
    have hg := g w (by omega)
    exact liftNorm (s:=s) (w:=w) ht (by omega) (by nlinarith)
  · obtain ⟨s,w,hs,hd⟩ := triple hb g
    exact liftNorm (w:=w) ht (by omega) hd

end
end OMA.R_oeis_a279612_R1_H1_R1

