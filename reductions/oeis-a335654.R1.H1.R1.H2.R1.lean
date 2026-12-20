import OMAReductions.R_oeis_a335654_R1_H1_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a335654_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a335654
noncomputable section

open OMA.R_oeis_a335654_R1_H1_R1

/- Consider the least prime p ≥ 11 in the support. If its co-divisor
   occurs then p is a leg index, so a < p. The small cases, including
   three exceptional primes, are eliminated below. The remaining
   reciprocal-square obstructions are independent of m and quadElems. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → a < b → b < c → c < d → 49 ∣ a → 2 ∣ a →
    (∀ u ∈ [a,b,c,d], ¬8 ∣ u ∧ ¬9 ∣ u ∧ ¬5 ∣ u) →
    b.Prime → (∀ u ∈ [a,b,c,d], ∀ q : ℕ, q.Prime → q ∣ u →
      q = 2 ∨ q = 3 ∨ q = 7 ∨ b ≤ q) →
    a^2*(b^2*c^2+b^2*d^2+c^2*d^2) ≠ b^2*c^2*d^2

def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < a → a < b → b < c → c < d → 49 ∣ a → 2 ∣ a →
    (∀ u ∈ [a,b,c,d], ¬8 ∣ u ∧ ¬9 ∣ u ∧ ¬5 ∣ u) →
    c.Prime → (∀ u ∈ [a,b,c,d], ∀ q : ℕ, q.Prime → q ∣ u →
      q = 2 ∨ q = 3 ∨ q = 7 ∨ c ≤ q) →
    a^2*(b^2*c^2+b^2*d^2+c^2*d^2) ≠ b^2*c^2*d^2

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a335654_R1_H1_R1.H2 := by
  -- Only a, b and c are enumerated. Recover d from the reciprocal identity.
  let clean (t : ℕ) : Bool := decide (¬ 8 ∣ t ∧ ¬ 9 ∣ t ∧ ¬ 5 ∣ t)
  let gap (t : ℕ) : Bool := decide (t = 26 ∨ t = 129 ∨ t = 141)
  let safe (t : ℕ) : Bool :=
    decide (t.Prime → 11 ≤ t → t = 13 ∨ t = 43 ∨ t = 47)

  let allowed (a b : ℕ) : Bool :=
    (decide (a ∣ 84 ∨ a = 26 ∨ a = 129 ∨ a = 141) && decide (b < 2*a)) || gap b

  let limit (a b : ℕ) : ℕ :=
    a + 2*a^2*b^2 / (b^2-a^2) / (4*a)

  let row (a b c : ℕ) : Bool :=
    let D := b^2*c^2 - a^2*(b^2+c^2)
    let N := a^2*b^2*c^2
    let q := N/D
    !(decide (a < c ∧ b ≠ c) && clean c && decide (0 < D) &&
      decide (N % D = 0) && decide (c^2 < q ∧ b^2 ≠ q) && decide (q.sqrt^2 = q)) ||
      (!gap a && !gap b && safe a && safe b && safe c && safe q.sqrt)

  let checkPair (a b : ℕ) : Bool :=
    !(decide (a < b) && clean b && allowed a b) ||
      (List.range (limit a b + 1)).all (row a b)

  let blockCheck (a : ℕ) : Bool :=
    !(decide (0 < a) && clean a) || (List.range 283).all (checkPair a)

  let eqn (a b c d : ℕ) : Prop :=
    a^2*(b^2*c^2+b^2*d^2+c^2*d^2) = b^2*c^2*d^2

  have table_bounds {a b c d : ℕ} (ha : 0 < a) (ab : a < b) (ac : a < c)
      (cd : c < d) (E : eqn a b c d) :
      c ≤ limit a b ∧ 0 < b^2*c^2-a^2*(b^2+c^2) ∧
        a^2*b^2*c^2 = d^2*(b^2*c^2-a^2*(b^2+c^2)) := by
    have hd : 0 < d := by omega
    have h : 0 < b := by omega
    have h' : 0 < c := by omega
    unfold eqn at E
    have e : a^2*b^2*c^2 + d^2*(a^2*(b^2+c^2)) = d^2*(b^2*c^2) := by
      linear_combination E
    have lt : a^2*(b^2+c^2) < b^2*c^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := d^2)
      rw [← e]
      exact Nat.lt_add_of_pos_left (by positivity)
    have id : a^2*b^2*c^2 = d^2*(b^2*c^2-a^2*(b^2+c^2)) := by
      rw [Nat.mul_sub,← e,Nat.add_sub_cancel]
    refine ⟨?_,Nat.sub_pos_of_lt lt,id⟩
    have s := Nat.mul_le_mul_right (b^2*c^2-a^2*(b^2+c^2))
      (Nat.pow_le_pow_left cd.le 2)
    rw [← id,Nat.mul_sub] at s
    have ab2 := Nat.pow_lt_pow_left ab (by decide : 2 ≠ 0)
    have aux : c^2 * (b^2-a^2) ≤ 2*a^2*b^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < c^2)
      rw [Nat.mul_sub,Nat.mul_sub]
      have su := Nat.le_add_of_sub_le s
      apply Nat.sub_le_of_le_add
      nlinarith only [su]
    have cq := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ab2)).mpr aux
    unfold limit
    by_cases le : c ≤ a
    · omega
    have zz : (c-a)*(4*a) ≤ c^2 := by
      rw [Nat.sub_mul]
      apply Nat.sub_le_of_le_add
      nlinarith [sq_nonneg ((c:ℤ) - 2*(a:ℤ))]
    have := (Nat.le_div_iff_mul_le (show 0 < 4*a by omega)).mpr (zz.trans cq)
    omega

  have certify {a b c d : ℕ} (ha : 0 < a) (ab : a < b) (ac : a < c)
      (cd : c < d) (bc : b ≠ c) (bd : b ≠ d) (E : eqn a b c d)
      (aa : clean a = true) (bb : clean b = true) (cc : clean c = true)
      (A : a < 142) (B : b < 283) (test : allowed a b = true) :
      gap a = false ∧ gap b = false ∧ safe a = true ∧ safe b = true ∧
        safe c = true ∧ safe d = true := by
    obtain ⟨rl,pos,id⟩ := table_bounds ha ab ac cd E
    have finite_check : (List.range 142).all blockCheck = true := by
      dsimp only [blockCheck, checkPair, allowed, limit, row, safe, gap, clean]
      decide +kernel
    have r := List.all_eq_true.mp finite_check a (List.mem_range.mpr A)
    simp only [blockCheck, ha, decide_true, aa, Bool.true_and, Bool.not_true, Bool.false_or] at r
    have s := List.all_eq_true.mp r b (List.mem_range.mpr B)
    simp only [checkPair,ab,decide_true,bb,test,Bool.true_and,Bool.not_true,Bool.false_or] at s
    have z := List.all_eq_true.mp s c (List.mem_range.mpr (Nat.lt_succ_of_le rl))
    have sd : (d^2).sqrt = d := (Nat.eq_sqrt'.mpr ⟨le_rfl,Nat.pow_lt_pow_left (Nat.lt_succ_self d) (by decide)⟩).symm
    have hcd := Nat.pow_lt_pow_left cd (by decide : 2 ≠ 0)
    have hbd : b^2 ≠ d^2 := by
      rcases lt_or_gt_of_ne bd with l | l
      · exact ne_of_lt (Nat.pow_lt_pow_left l (by decide))
      · exact ne_of_gt (Nat.pow_lt_pow_left l (by decide))
    simp only [row,id,Nat.mul_mod_left,Nat.mul_div_cancel _ pos,sd,cc,pos,
      decide_eq_true (show a < c ∧ b ≠ c from ⟨ac,bc⟩),
      decide_eq_true (show c^2 < d^2 ∧ b^2 ≠ d^2 from ⟨hcd,hbd⟩),decide_true,Bool.and_true,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,Bool.not_eq_true'] at z
    clear finite_check r s
    tauto

  have twice {a b c d : ℕ} (ha : 0 < a) (ab : a < b) (bc : b < c)
      (cd : c < d) (E : eqn a b c d) : b < 2*a := by
    have h : 0 < c := by omega
    have j : 0 < d := by omega
    have s := Nat.mul_le_mul_right (a^2*d^2) (Nat.pow_le_pow_left bc.le 2)
    have t := Nat.mul_le_mul_right (a^2*c^2) (Nat.pow_le_pow_left (bc.trans cd).le 2)
    unfold eqn at E
    by_contra! bad
    have g := Nat.mul_le_mul_right (c^2*d^2) (Nat.pow_le_pow_left bad 2)
    nlinarith only [s,t,E,g,show 0 < a^2*c^2*d^2 by positivity]

  have even_smallest (a w : ℕ) (hw : 0 < w) (x y z : ℕ)
      (hx : x ∣ w*a) (hy : y ∣ w*a) (hz : z ∣ w*a)
      (E : x^2+y^2+z^2=w^2) : 2 ∣ a := by
    induction w using Nat.strong_induction_on generalizing x y z with
    | h w ih =>
      have mod4 := congrArg (fun t : ℕ => t % 4) E
      change (x^2+y^2+z^2)%4 = w^2%4 at mod4
      rw [Nat.add_mod, Nat.add_mod (x^2), sq4, sq4, sq4, sq4] at mod4
      by_cases hw2 : 2 ∣ w
      · obtain ⟨W,rfl⟩ := hw2
        obtain ⟨X,rfl⟩ : 2 ∣ x := by omega
        obtain ⟨Y,rfl⟩ : 2 ∣ y := by omega
        obtain ⟨Z,rfl⟩ : 2 ∣ z := by omega
        rw [mul_assoc] at hx hy hz
        exact ih W (by omega) (by omega) X Y Z
          (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hx)
          (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hy)
          (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hz) (by nlinarith)
      · apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ w*a from ?_)).resolve_left hw2
        have alt : 2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ z := by omega
        rcases alt with h | h | h
        · exact h.trans hx
        · exact h.trans hy
        · exact h.trans hz

  -- Adapt the clearing of denominators in R1.quad_classify.
  have indices {m t e : ℕ} (hm : 0 < m) (me : m = e*t) (he : e ∈ quadElems m) :
      ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ 2 ∣ a ∧
        a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ d ∣ m ∧ eqn a b c d ∧
        (t = a ∨ t = b ∨ t = c ∨ t = d) := by
    obtain ⟨x,y,z,w,hx,hy,hz,hw,hx0,hxy,hyz,hzw,heq,which⟩ := box hm he
    obtain ⟨d,hd⟩ := hx
    obtain ⟨c,hc⟩ := hy
    obtain ⟨b,hb⟩ := hz
    obtain ⟨a,ha⟩ := hw
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at ha; omega)
    have ab : a < b := by nlinarith
    have bc : b < c := by nlinarith
    have cd : c < d := by nlinarith
    have key : eqn a b c d := by
      unfold eqn
      have hm2 : 0 < m ^ 2 := by positivity
      apply Nat.eq_of_mul_eq_mul_left hm2
      have e1 : m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) = (a * b * c * d) ^ 2 * x ^ 2 := by rw [hd]; ring
      have e2 : m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * y ^ 2 := by rw [hc]; ring
      have e3 : m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * z ^ 2 := by rw [hb]; ring
      have e4 : m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * w ^ 2 := by rw [ha]; ring
      calc m ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2))
          = m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) + m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) +
              m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) := by ring
        _ = (a * b * c * d) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by rw [e1, e2, e3]; ring
        _ = (a * b * c * d) ^ 2 * w ^ 2 := by rw [heq]
        _ = m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) := by rw [e4]
    have evena := even_smallest a w (by omega) x y z
      (by rw [← ha]; exact ⟨d,hd⟩) (by rw [← ha]; exact ⟨c,hc⟩)
      (by rw [← ha]; exact ⟨b,hb⟩) heq
    refine ⟨a,b,c,d,ha0,ab,bc,cd,evena,⟨w,ha.trans (mul_comm _ _)⟩,
      ⟨z,hb.trans (mul_comm _ _)⟩,⟨y,hc.trans (mul_comm _ _)⟩,
      ⟨x,hd.trans (mul_comm _ _)⟩,key,?_⟩
    rcases which with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hx0 (me.symm.trans hd))))
    · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans hc))))
    · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans hb)))
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left (by omega) (me.symm.trans ha))

  have smooth_index {a : ℕ} (cl : clean a = true)
      (smooth : ∀ p : ℕ, p.Prime → p ∣ a → p = 2 ∨ p = 3 ∨ p = 7) :
      a ∣ 84 ∨ 49 ∣ a := by
    by_cases h : 49 ∣ a
    · exact Or.inr h
    simp only [clean,decide_eq_true_eq] at cl
    left
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    by_cases hk : k = 0
    · simp [hk]
    rcases smooth p hp ((dvd_pow_self p hk).trans hd) with rfl | rfl | rfl
    · have l : k < 3 := by
        by_contra! bad
        exact cl.1 ((pow_dvd_pow 2 bad).trans hd)
      interval_cases k <;> decide
    · have l : k < 2 := by
        by_contra! bad
        exact cl.2.1 ((pow_dvd_pow 3 bad).trans hd)
      interval_cases k <;> decide
    · have l : k < 2 := by
        by_contra! bad
        exact h ((pow_dvd_pow 7 bad).trans hd)
      interval_cases k <;> decide

  have no_leg {a b c d : ℕ} (ha : 0 < a) (ab : a < b) (ac : a < c)
      (cd : c < d) (bc : b ≠ c) (bd : b ≠ d) (E : eqn a b c d)
      (aa : clean a = true) (bb : clean b = true) (cc : clean c = true)
      (hb : gap b = true) : False := by
    have lim : b ≤ 141 := by simp [gap] at hb; omega
    have f := (certify ha ab ac cd bc bd E aa bb cc (by omega) (by omega)
      (by simp [allowed,hb])).2.1
    simp [hb] at f

  have gap_missing {m : ℕ} (hm : 0 < m) (cl : ∀ u, u ∣ m → clean u = true)
      {t : ℕ} (ht : gap t = true) (dt : t ∣ m) :
      ∃ f : ℕ, f ∣ m ∧ 6*f ≤ m ∧ f ∉ quadElems m := by
    obtain ⟨f,dt⟩ := dt
    have me : m = f*t := dt.trans (mul_comm _ _)
    have lim : 6 ≤ t ∧ t ≤ 141 := by simp [gap] at ht; omega
    refine ⟨f,⟨t,me⟩,by rw [dt]; exact Nat.mul_le_mul_right _ lim.1,?_⟩
    intro he
    obtain ⟨a,b,c,d,h0,h1,h2,h3,_,da,db,dc,dd,E,mem⟩ := indices hm me he
    have aa := cl a da
    have bb := cl b db
    have cc := cl c dc
    have zz := cl d dd
    rcases mem with h | h | h | h <;> subst t
    · have up := twice h0 h1 h2 h3 E
      have test : allowed a b = true := by
        have or : a ∣ 84 ∨ a = 26 ∨ a = 129 ∨ a = 141 := Or.inr (of_decide_eq_true ht)
        simp [allowed,or,up]
      have f0 := (certify h0 h1 (by omega) h3 h2.ne (by omega) E aa bb cc
        (by omega) (by omega) test).1
      simp [ht] at f0
    · exact no_leg h0 h1 (by omega) h3 h2.ne (by omega) E aa bb cc ht
    · apply no_leg h0 (by omega) h1 (h2.trans h3) h2.ne' h3.ne _ aa cc bb ht
      unfold eqn at *
      linear_combination E
    · apply no_leg h0 (by omega) h1 h2 (by omega) h3.ne' _ aa zz bb ht
      unfold eqn at *
      linear_combination E

  -- A prime cannot occur only in the largest denominator.
  have last_not_prime {a b c d : ℕ} (ha : 0 < a) (ab : a < b) (bc : b < c)
      (cd : c < d) (E : eqn a b c d) (hd : d.Prime) : False := by
    have nd (u : ℕ) (h : 0 < u) (l : u < d) : ¬ d ∣ u^2 :=
      fun dv => l.not_ge (Nat.le_of_dvd h (hd.dvd_of_dvd_pow dv))
    unfold eqn at E
    have dvd : d ∣ a^2 * (b^2*c^2+b^2*d^2+c^2*d^2) := by
      rw [E]
      exact dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 2 ≠ 0)) _
    have v := hd.dvd_mul.mp dvd |>.resolve_left (nd _ ha (by omega))
    have w := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 2 ≠ 0))
      (c^2))).mpr v
    have z := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 2 ≠ 0))
      (b^2))).mpr w
    exact (hd.dvd_mul.mp z).elim (nd b (by omega) (by omega)) (nd c (by omega) cd)


  intro leftCase rightCase m hm h42 h8 h9 h5 big _
  let P := {p : ℕ | p.Prime ∧ p ∣ m ∧ 11 ≤ p}
  let p := sInf P
  have hp : p ∈ P := Nat.sInf_mem big
  obtain ⟨pp,pm,p11⟩ := hp
  have cleanAll (u : ℕ) (du : u ∣ m) : clean u = true := by
    apply decide_eq_true
    exact ⟨fun h => h8 (h.trans du),fun h => h9 (h.trans du),fun h => h5 (h.trans du)⟩
  have support (q : ℕ) (hq : q.Prime) (dq : q ∣ m) :
      q = 2 ∨ q = 3 ∨ q = 7 ∨ p ≤ q := by
    by_cases l : 11 ≤ q
    · exact Or.inr (Or.inr (Or.inr (Nat.sInf_le (show q ∈ P from ⟨hq,dq,l⟩))))
    have ne : q ≠ 5 := fun e => h5 (e ▸ dq)
    have upper : q ≤ 10 := by omega
    have small : ∀ x : Fin 11, x.val.Prime → x.val ≠ 5 →
        x.val = 2 ∨ x.val = 3 ∨ x.val = 7 := by decide
    have s : q = 2 ∨ q = 3 ∨ q = 7 := small ⟨q,by omega⟩ hq ne
    omega
  obtain ⟨e,he⟩ := pm
  by_cases usep : e ∈ quadElems m
  · obtain ⟨a,b,c,d,h0,h1,h2,h3,evena,da,db,dc,dd,E,mem⟩ :=
      indices hm (he.trans (mul_comm _ _)) usep
    have ap : a < p := by
      have ne : p ≠ a := by
        intro eq
        have h := pp.eq_one_or_self_of_dvd 2 (eq.symm ▸ evena)
        omega
      omega
    have sm : ∀ q : ℕ, q.Prime → q ∣ a → q = 2 ∨ q = 3 ∨ q = 7 := by
      intro q hq qa
      have := Nat.le_of_dvd h0 qa
      have := support q hq (qa.trans da)
      omega
    rcases smooth_index (cleanAll _ da) sm with small | large
    · have ha := Nat.le_of_dvd (by decide : 0 < 84) small
      have up := twice h0 h1 h2 h3 E
      have test : allowed a b = true := by simp [allowed,small,up]
      obtain ⟨_,_,sa,sb,sc,sd⟩ := certify h0 h1 (by omega) h3 h2.ne (by omega) E
        (cleanAll _ da) (cleanAll _ db) (cleanAll _ dc) (by omega) (by omega) test
      have hs : safe p = true := by
        rcases mem with e0 | e0 | e0 | e0 <;> rw [e0] <;> assumption
      unfold safe at hs
      rcases of_decide_eq_true hs pp p11 with eq | eq | eq
      · apply gap_missing hm cleanAll (show gap 26 = true by decide)
        have half : 2 ∣ m := dvd_trans (by decide : 2 ∣ 42) h42
        have d13 : 13 ∣ m := ⟨e,by rwa [← eq]⟩
        exact (show Nat.Coprime 2 13 by decide).mul_dvd_of_dvd_of_dvd half d13
      · apply gap_missing hm cleanAll (show gap 129 = true by decide)
        have tri : 3 ∣ m := dvd_trans (by decide : 3 ∣ 42) h42
        have d43 : 43 ∣ m := ⟨e,by rwa [← eq]⟩
        exact (show Nat.Coprime 3 43 by decide).mul_dvd_of_dvd_of_dvd tri d43
      · apply gap_missing hm cleanAll (show gap 141 = true by decide)
        have tri : 3 ∣ m := dvd_trans (by decide : 3 ∣ 42) h42
        have d47 : 47 ∣ m := ⟨e,by rwa [← eq]⟩
        exact (show Nat.Coprime 3 47 by decide).mul_dvd_of_dvd_of_dvd tri d47
    · have dm : ∀ u ∈ [a,b,c,d], u ∣ m := by simp [da,db,dc,dd]
      have ok : ∀ u ∈ [a,b,c,d], ¬8 ∣ u ∧ ¬9 ∣ u ∧ ¬5 ∣ u :=
        fun u hu => of_decide_eq_true (cleanAll _ (dm u hu))
      have sp : ∀ u ∈ [a,b,c,d], ∀ q : ℕ, q.Prime → q ∣ u →
          q = 2 ∨ q = 3 ∨ q = 7 ∨ p ≤ q :=
        fun u hu q hq du => support q hq (du.trans (dm u hu))
      exfalso
      rcases mem with e0 | e0 | e0 | e0
      · omega
      · rw [e0] at pp sp
        exact leftCase a b c d h0 h1 h2 h3 large evena ok pp sp E
      · rw [e0] at pp sp
        exact rightCase a b c d h0 h1 h2 h3 large evena ok pp sp E
      · rw [e0] at pp
        exact last_not_prime h0 h1 h2 h3 E pp
  · exact ⟨e,⟨p,he.trans (mul_comm _ _)⟩,by rw [he]; exact Nat.mul_le_mul_right e (by omega),usep⟩

end
end OMA.R_oeis_a335654_R1_H1_R1_H2_R1
