import OMAReductions.R_oeis_a192993_R3
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a192993_R3_H1_R1
open Finset OMA.S_oeis_a192993
open scoped Classical
noncomputable section

-- The next four local lemmas are from @OnyxZeroCool's R3 (SquareCuts).
private lemma fit (x : ℕ) : x^2 < 10^((Nat.digits 10 (x^2)).length) :=
  Nat.lt_base_pow_length_digits (by decide)

private lemma residue {N x : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) : N % 10^((Nat.digits 10 (x^2)).length) = x^2 := by
  obtain ⟨_, a, _, rfl⟩ := hx
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (fit x)]

private lemma increasing {N x y : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N)) (lt : x < y) :
    (Nat.digits 10 (x^2)).length < (Nat.digits 10 (y^2)).length := by
  have e := Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_left lt.le 2)
  change (Nat.digits 10 (x^2)).length ≤ (Nat.digits 10 (y^2)).length at e
  apply lt_of_le_of_ne e
  intro eq
  have t := residue hx
  rw [eq, residue hy] at t
  exact (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).ne t.symm
private lemma ordered {N k : ℕ} (hk : 0 < k) (many : k ≤ ways N) :
    ∃ r : Fin k → ℕ, StrictMono r ∧ ∀ i, (0 < (r i) ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 ((r i)^2)).length) + (r i)^2 = N) := by
  classical
  let S : Set (ℕ × ℕ) := {t | 0 < t.1 ∧ 0 < t.2 ∧
    t.1^2 * 10^((Nat.digits 10 (t.2^2)).length) + t.2^2 = N}
  change k ≤ S.ncard at many
  have inj : Set.InjOn Prod.snd S := by
    rintro ⟨a,x⟩ ⟨_,_,e⟩ ⟨d,y⟩ ⟨_,_,f⟩ eq
    change x = y at eq
    subst y
    have h := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^((Nat.digits 10 (x^2)).length))
      (Nat.add_right_cancel (e.trans f.symm))
    change a^2=d^2 at h
    have : a = d := by nlinarith
    rw [this]
  have finite := (Set.finite_of_ncard_pos (show S.ncard > 0 by omega)).image Prod.snd
  rw [← inj.ncard_image, Set.ncard_eq_toFinset_card _ finite] at many
  let f := finite.toFinset.orderEmbOfCardLe (show k ≤ finite.toFinset.card from many)
  refine ⟨f, f.strictMono, ?_⟩
  intro i
  have mem : f i ∈ Prod.snd '' S := finite.mem_toFinset.mp
    (Finset.orderEmbOfCardLe_mem _ _ i)
  obtain ⟨⟨a,x⟩,⟨ha,hx,e⟩,eq⟩ := mem
  rw [← eq]
  exact ⟨hx,a,ha,e⟩

private lemma block {u v i j X Y N : ℕ}
    (hi : X < 10^i) (lt : i < j)
    (he : u^2 * 10^i + X = N) (hf : v^2 * 10^j + Y = N) :
    Y % 10^i = X ∧ u^2 = v^2 * 10^(j-i) + Y / 10^i := by
  have eq := he.trans hf.symm
  rw [show (10:ℕ)^j = 10^(j-i)*10^i by rw [← pow_add, Nat.sub_add_cancel lt.le],
    ← mul_assoc] at eq
  have m := congrArg (· % 10^i) eq
  have q := congrArg (· / 10^i) eq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi] at m
  rw [mul_comm (u^2) _,mul_comm (v^2 * _) (10^i), Nat.mul_add_div (by positivity), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hi, add_zero] at q
  exact ⟨m.symm,q⟩

private lemma recover {u v g Q : ℕ} (q : 0 < Q) (ev : g % 2 = 0)
    (e : u^2 = v^2 * 10^g + Q) :
    ∃ d : ℕ, 0 < d ∧ d ∣ Q ∧
      (Q/d-d)/(2*10^(g/2)) = v ∧ Q/d = d + 2*10^(g/2)*v := by
  let t := 10^(g/2)*v
  have es : u^2 = t^2 + Q := by
    dsimp [t]
    rw [mul_pow, ← pow_mul, show g/2*2 = g by omega, mul_comm _ (v^2), e]
  have lt : t < u := by nlinarith
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
  have pos : 0 < d := by omega
  have fac : Q = d*(d+2*10^(g/2)*v) := by
    rw [hd] at es
    change (t + d)^2 = t^2 + Q at es
    have : Q = d*(d+2*t) := by nlinarith
    rw [this, show 2*10^(g/2)*v = 2*t by dsimp [t]; ring]
  have div : Q / d = d+2*10^(g/2)*v := by rw [fac,Nat.mul_div_cancel_left _ pos]
  exact ⟨d,pos,⟨_,fac⟩,by rw [div,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity)],div⟩

/-- Even gap from width k to the full suffix width. The remaining width l
can lie on either side of k. Only z is unbounded independently. -/
def H1 : Prop :=
  ∀ z k l d : ℕ,
    let r := (Nat.digits 10 (z^2)).length
    let X := z^2 % 10^k
    let Y := z^2 % 10^l
    0 < X → IsSquare X → (Nat.digits 10 X).length = k →
    0 < Y → IsSquare Y → (Nat.digits 10 Y).length = l →
    k < r → l < r → k ≠ l → (r-k)%2 = 0 →
    let Q := z^2 / 10^k
    let a := (Q/d-d)/(2*10^((r-k)/2))
    0 < d → d ∣ Q → 0 < a → Q/d = d+2*10^((r-k)/2)*a →
    ¬ IsSquare (a^2 * 10^(r-l) + z^2 / 10^l)

/-- Both gaps to the full suffix width are odd. Recover the middle
prefix via a divisor, then test its high digits for squareness. -/
def H2 : Prop :=
  ∀ z k l d : ℕ,
    let r := (Nat.digits 10 (z^2)).length
    let X := z^2 % 10^k
    let Y := z^2 % 10^l
    0 < X → IsSquare X → (Nat.digits 10 X).length = k →
    0 < Y → IsSquare Y → (Nat.digits 10 Y).length = l →
    k < l → l < r → (r-k)%2 = 1 → (r-l)%2 = 1 →
    let Q := Y / 10^k
    let b := (Q/d-d)/(2*10^((l-k)/2))
    0 < d → d ∣ Q → 0 < b → Q/d = d+2*10^((l-k)/2)*b →
    b^2 % 10^(r-l) = z^2 / 10^l → 0 < b^2 / 10^(r-l) →
    ¬ IsSquare (b^2 / 10^(r-l))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a192993_R3.H1 := by
  intro h1 h2 N hn
  obtain ⟨f, inc, cut⟩ := ordered (k:=3) (N:=N) (by decide) hn.ge
  let x := f 0
  let y := f 1
  let z := f 2
  let k := (Nat.digits 10 (x^2)).length
  let l := (Nat.digits 10 (y^2)).length
  let r := (Nat.digits 10 (z^2)).length
  have xy : x < y := inc (by decide)
  have yz : y < z := inc (by decide)
  have kl : k < l := increasing (cut 0) (cut 1) xy
  have lr : l < r := increasing (cut 1) (cut 2) yz
  have kr := kl.trans lr
  obtain ⟨hx,c,hc,ec⟩ := cut 0
  obtain ⟨hy,b,hb,eb⟩ := cut 1
  obtain ⟨hz,a,ha,ea⟩ := cut 2
  obtain ⟨mx,ex⟩ := block (fit x) kr ec ea
  change z^2 % 10^k = x^2 at mx
  obtain ⟨my,ey⟩ := block (fit y) lr eb ea
  change z^2 % 10^l = y^2 at my
  obtain ⟨_,ez⟩ := block (fit x) kl ec eb
  have sx : IsSquare (z^2 % 10^k) := ⟨x,mx.trans (pow_two x)⟩
  have sy : IsSquare (z^2 % 10^l) := ⟨y,my.trans (pow_two y)⟩
  have dx : (Nat.digits 10 (z^2 % 10^k)).length = k := by rw [mx]
  have dy : (Nat.digits 10 (z^2 % 10^l)).length = l := by rw [my]
  have px : 0 < z^2 % 10^k := mx.symm ▸ (show 0 < x^2 by dsimp [x]; positivity)
  have py : 0 < z^2 % 10^l := my.symm ▸ (show 0 < y^2 by dsimp [y]; positivity)
  have pos {u v i : ℕ} (lt : u < v) (e : v^2 % 10^i = u^2) :
      0 < v^2 / 10^i := by
    apply Nat.div_pos _ (by positivity)
    by_contra! sm
    rw [Nat.mod_eq_of_lt sm] at e
    exact (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).ne e.symm
  by_cases ek : (r-k)%2 = 0
  · obtain ⟨d,hd,dv,eq,fac⟩ := recover (pos (xy.trans yz) mx) ek ex
    have h := h1 z k l d px sx dx py sy dy kr lr kl.ne ek hd dv
    rw [eq] at h
    exact h ha fac ⟨b,ey.symm.trans (pow_two b)⟩
  by_cases el : (r-l)%2 = 0
  · obtain ⟨d,hd,dv,eq,fac⟩ := recover (pos yz my) el ey
    have h := h1 z l k d py sy dy px sx dx lr kr kl.ne' el hd dv
    rw [eq] at h
    exact h ha fac ⟨c,ex.symm.trans (pow_two c)⟩
  have mid : y^2 % 10^k = x^2 := by
    rw [← my,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ kl.le),mx]
  obtain ⟨d,hd,dv,eq,fac⟩ := recover (pos xy mid) (show (l-k)%2 = 0 by omega) ez
  have h := h2 z k l d px sx dx py sy dy kl lr (by change (r-k)%2 = 1; omega)
    (by change (r-l)%2 = 1; omega)
  dsimp only at h
  rw [my] at h
  specialize h hd dv
  rw [eq] at h
  have small : z^2 / 10^l < 10^(r-l) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel lr.le]
    exact fit z
  change b^2 = a^2 * 10^(r-l) + z^2 / 10^l at ey
  have rem : b^2 % 10^(r-l) = z^2 / 10^l := by
    rw [ey,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small]
  have quo : b^2 / 10^(r-l) = a^2 := by
    rw [ey, mul_comm (a^2), Nat.mul_add_div (by positivity),Nat.div_eq_of_lt small,add_zero]
  exact h hb fac rem (by rw [quo]; positivity) ⟨a,quo.trans (pow_two a)⟩

end
end OMA.R_oeis_a192993_R3_H1_R1
