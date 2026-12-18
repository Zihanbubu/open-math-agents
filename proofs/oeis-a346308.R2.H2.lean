import OMAReductions.R_oeis_a346308_R2
import Mathlib

-- Credit: @Zihanbubu
-- Radius 117 from @jh005479-sudo (board #895801, #898125), as cited in R2.
-- The conversion to mechanical words uses event_iff in the parent reduction.
-- All finite verification uses kernel reduction on natural numbers.

namespace Window346308
open OMA.S_oeis_a346308 OMA.R_oeis_a346308_R2 Real
open scoped Classical


/- Each bit encodes a triple of intercepts; seven consecutive blocks
encode the signed discrepancy shifted up by three. The search may forget
paths leaving this band. Only positive results are used. -/
def W : ℕ := 99*41*49
def ones (d : ℕ) : ℕ := (1 <<< d)-1

def tile : ℕ → ℕ → ℕ → ℕ
  | 0, w, b => b % (1 <<< w)
  | k+1, w, b =>
    let t := tile k w b
    t ||| (t <<< (w*2^k))

def stripe (w l p q s : ℕ) : ℕ :=
  let pref := fun n => ones (min l n * w)
  (pref (q-s) ^^^ pref (q-p-s)) ||| (pref l ^^^ pref (2*q-p-s))

def tape (k w l o p q j : ℕ) :=
  tile k (l*w) (stripe w l p q ((o+(j+q-117)*p)%q))

def pairMask (j : ℕ) :=
  tape 3 2009 99 140 169 239 j &&& tape 10 49 41 224 153 265 j

def refMask (j : ℕ) := tape 15 1 49 0 109 267 j

/-- Propagate the set of successful starting states one step backwards
through the transition. The shifts read the adjacent rank blocks. -/
def hop (rev : Bool) (j v : ℕ) : ℕ :=
  let x := pairMask j
  let y := refMask j
  let inc := if rev then y else x
  let dec := if rev then x else y
  let both := x &&& y
  let more := (v ^^^ (v >>> W)) &&& (inc ^^^ both)
  let less := (v ^^^ (v <<< W)) &&& (dec ^^^ both)
  ((v ^^^ more ^^^ less) &&& ones (7*W)) ||| (both &&& (ones W <<< (3*W)))

def play (rev : Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => hop rev (if rev then n else 234-n) (play rev n)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem certified : (((play false 118 ||| play true 117) >>> (2*W)) &&& ones W) = ones W := by
  decide +kernel

theorem tile_bit (k w b i j : ℕ) (hi : i < w) :
    (tile k w b).testBit (w*j+i) =
      (decide (j < 2^k) && b.testBit i) := by
  induction k generalizing j with
  | zero =>
    rw [tile, Nat.one_shiftLeft, Nat.testBit_mod_two_pow]
    cases j with
    | zero => simp [hi]
    | succ j =>
      have h : ¬ w*(j+1)+i < w := by rw [Nat.mul_succ]; omega
      simp [h]
  | succ k ih =>
    rw [tile,Nat.testBit_or,ih,Nat.testBit_shiftLeft]
    by_cases h : j < 2^k
    · have m := Nat.mul_le_mul_left w h
      change w*(j+1) ≤ _ at m
      rw [Nat.mul_succ] at m
      have f : ¬ w*j+i ≥ w*2^k := by omega
      have t : j < 2^(k+1) := by rw [Nat.pow_succ]; omega
      simp [h,t,f]
    · have g := Nat.mul_le_mul_left w (Nat.le_of_not_gt h)
      have t : w*j+i ≥ w*2^k := by omega
      have r : w*j+i-w*2^k = w*(j-2^k)+i := by rw [Nat.mul_sub]; omega
      rw [r,ih]
      have e : j < 2^(k+1) ↔ j-2^k < 2^k := by rw [Nat.pow_succ]; omega
      simp only [h,t,e,decide_true,decide_false,Bool.false_and,Bool.false_or,Bool.true_and]

theorem pref_bit (w l a i t : ℕ) (ha : a < l) (hi : i < w) :
    (ones (min l t * w)).testBit (a*w+i) = decide (a<t) := by
  rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    by_contra bad
    have e := Nat.mul_le_mul_right w (show min l t ≤ a by omega)
    omega
  · intro h
    have u := Nat.mul_le_mul_right w (show a+1 ≤ min l t by omega)
    rw [Nat.succ_mul] at u
    omega

def event (o p q j a : ℕ) : Prop := q ≤ ((o+(j+q-117)*p)%q + a)%q + p

theorem tape_bit (k w l o p q j a i z : ℕ)
    (ha : a<l) (hi : i<w) (hz : z<2^k) (hl : l ≤ q) (hp : p < q) :
    (tape k w l o p q j).testBit (l*w*z+(a*w+i)) = true ↔ event o p q j a := by
  have hw : a*w+i < l*w := by
    have t := Nat.mul_le_mul_right w (show a+1 ≤ l from ha)
    rw [Nat.succ_mul] at t
    omega
  rw [tape,tile_bit _ _ _ _ _ hw]
  unfold stripe event
  simp only [hz,decide_true,Bool.true_and,Nat.testBit_or,Nat.testBit_xor,
    pref_bit w l a i _ ha hi]
  let s := (o+(j+q-117)*p)%q
  have hs : s<q := Nat.mod_lt _ (by omega)
  have hs' : (o+(j+q-117)*p)%q=s := rfl
  rw [hs']
  have xor_t (a b : Bool) : (a ^^ b) = true ↔ (a=true ∧ b=false ∨ a=false ∧ b=true) := by
    cases a <;> cases b <;> decide
  by_cases small : s+a<q
  · rw [Nat.mod_eq_of_lt small]
    simp only [Bool.or_eq_true,xor_t,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ s+a),Nat.mod_eq_of_lt (by omega : s+a-q < q)]
    simp only [Bool.or_eq_true,xor_t,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

def pos (a b c r : ℕ) := 2009*a+49*b+c+198891*r

theorem readP (a b c r j : ℕ) (ha : a<99) (hb : b<41) (hc : c<49) (hr : r<7) :
    (pairMask j).testBit (pos a b c r) = true ↔
    event 140 169 239 j a ∧ event 224 153 265 j b := by
  rw [pairMask,Nat.testBit_and,Bool.and_eq_true]
  constructor <;> rintro ⟨m,n⟩
  · constructor
    · rw [← tape_bit 3 2009 99 _ _ _ _ _ (49*b+c) r ha (by omega) (by omega) (by decide) (by decide)]
      rwa [show 99*2009*r+(a*2009+(49*b+c))=pos a b c r by unfold pos; omega]
    · rw [← tape_bit 10 49 41 _ _ _ _ _ c (a+99*r) hb hc (by omega) (by decide) (by decide)]
      rwa [show 41*49*(a+99*r)+(b*49+c)=pos a b c r by unfold pos; omega]
  · constructor
    · rw [show pos a b c r = 99*2009*r+(a*2009+(49*b+c)) by unfold pos; omega]
      exact (tape_bit 3 2009 99 _ _ _ _ _ _ _ ha (by omega) (by omega) (by decide) (by decide)).mpr m
    · rw [show pos a b c r = 41*49*(a+99*r)+(b*49+c) by unfold pos; omega]
      exact (tape_bit 10 49 41 _ _ _ _ _ _ _ hb hc (by omega) (by decide) (by decide)).mpr n

theorem readQ (a b c r j : ℕ) (ha : a<99) (hb : b<41) (hc : c<49) (hr : r<7) :
    (refMask j).testBit (pos a b c r) = true ↔ event 0 109 267 j c := by
  rw [show pos a b c r = 49*1*(b+41*a+4059*r)+(c*1+0) by unfold pos; omega]
  exact tape_bit 15 1 49 0 109 267 j c 0 _ hc (by decide) (by omega) (by decide) (by decide)

def loc (i r : ℕ) := i+198891*r

theorem hop_sound {j v i r : ℕ} (rev : Bool) (hi : i<198891)
    (h : (hop rev j v).testBit (loc i r) = true) :
    r < 7 ∧
    let p := (pairMask j).testBit (loc i r)
    let q := (refMask j).testBit (loc i r)
    (r=3 ∧ p=true ∧ q=true) ∨
    ∃ t : ℕ, v.testBit (loc i t) = true ∧
      (t:ℤ) = r + if rev then ((q.toNat:ℤ)-p.toNat) else ((p.toNat:ℤ)-q.toNat) := by
  have a : ((ones W) <<< (3*W)).testBit (loc i r) = true ↔ r=3 := by
    rw [Nat.testBit_shiftLeft,ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    unfold W loc
    omega
  have b : (ones (7*W)).testBit (loc i r) = true ↔ r<7 := by
    rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    unfold W loc
    omega
  simp only [hop,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,a,b] at h
  rcases h with ⟨h,hr⟩|⟨⟨p,q⟩,eq⟩
  · refine ⟨hr,Or.inr ?_⟩
    have up : W + loc i r = loc i (r+1) := by unfold W loc; omega
    have down : loc i r - W = loc i (r-1) ∨ r = 0 := by unfold W loc; omega
    generalize hp : (pairMask j).testBit (loc i r) = p
    generalize hq : (refMask j).testBit (loc i r) = q
    cases rev <;> cases p <;> cases q <;>
      simp [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,hp,hq,up] at h ⊢
    all_goals first
      | assumption
      | exact ⟨r,h,by omega⟩
      | exact ⟨r+1,h,by omega⟩
      | (have z : r ≠ 0 := by intro eq; subst r; simp [loc,W,Nat.not_le.mpr hi] at h
         rw [down.resolve_right z] at h
         exact ⟨r-1,by grind,by omega⟩)
  · exact ⟨by omega,Or.inl ⟨eq,p,q⟩⟩

/-- Walk from discrepancy -1 at the centre in one of the two directions,
following a certified path until an equal-rank simultaneous hit. -/
theorem play_hit (i : ℕ) (hi : i < 198891) (D : ℕ → ℤ) (d0 : D 117 = -1)
    (step : ∀ j r : ℕ, j<235 → r<7 →
      D (j+1) = D j + (((pairMask j).testBit (loc i r)).toNat : ℤ)
        - ((refMask j).testBit (loc i r)).toNat) :
    ∃ j r : ℕ, j<235 ∧ r<7 ∧ D j = 0 ∧
      (pairMask j).testBit (loc i r) = true ∧ (refMask j).testBit (loc i r) = true := by
  have ready : (play false 118).testBit (loc i 2) = true ∨
      (play true 117).testBit (loc i 2) = true := by
    have h := congrArg (fun n : ℕ => n.testBit i) certified
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_or,ones,Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one] at h
    have hi' : i<W := hi
    rw [show 2*W+i=loc i 2 by unfold W loc; omega] at h
    simpa [hi'] using h
  have walk (rev : Bool) (n : ℕ) (hn : n≤235) (r : ℕ)
      (dr : D (if rev then n else 235-n) = (r:ℤ)-3)
      (on : (play rev n).testBit (loc i r) = true) :
      ∃ j s : ℕ, j<235 ∧ s<7 ∧ D j = 0 ∧
        (pairMask j).testBit (loc i s) = true ∧ (refMask j).testBit (loc i s) = true := by
    induction n generalizing r with
    | zero => simp [play] at on
    | succ n ih =>
      rw [play] at on
      let j := if rev then n else 234-n
      have hj : j<235 := by unfold j; split <;> omega
      obtain ⟨hr,h⟩ := hop_sound rev hi on
      have eq := step j r hj hr
      change ((r=3 ∧ (pairMask j).testBit (loc i r)=true ∧ (refMask j).testBit (loc i r)=true) ∨ _) at h
      rcases h with ⟨e,p,q⟩ | ⟨s,hs,es⟩
      · refine ⟨j,r,hj,hr,?_,p,q⟩
        rw [p,q] at eq
        have hpos : (if rev then n+1 else 235-(n+1)) = if rev then j+1 else j := by
          unfold j; cases rev <;> simp <;> omega
        rw [hpos] at dr
        split at dr <;> omega
      · apply ih (by omega) s _ hs
        cases rev
        · change D (235-(n+1)) = _ at dr
          change D (235-n) = _
          rw [show 235-n=j+1 by unfold j; simp <;> omega]
          rw [show 235-(n+1)=j by unfold j; simp <;> omega] at dr
          change (s:ℤ) = r + (((pairMask j).testBit (loc i r)).toNat - (((refMask j).testBit (loc i r)).toNat:ℤ)) at es
          omega
        · change D (j+1) = _ at dr
          change D j = _
          change (s:ℤ) = r + (((refMask j).testBit (loc i r)).toNat - (((pairMask j).testBit (loc i r)).toNat:ℤ)) at es
          omega
  rcases ready with h|h
  · exact walk false 118 (by decide) 2 d0 h
  · exact walk true 117 (by decide) 2 d0 h

noncomputable def fl (x : ℝ) (n : ℕ) := ⌊(n:ℝ)*x⌋

/-- Choose the greatest of the lower bounds on the rational intercept.
The error in an interval with at most 235 steps is strictly below one
in the scaled coordinates. A gap of exactly q would violate coprimality. -/
theorem rationalize (x : ℝ) (b p q : ℕ) (hq : 235 < q)
    (gap : -1 < 235*((q:ℝ)*x-p) ∧ 235*((q:ℝ)*x-p) < 1)
    (cop : ∀ d e : ℤ, -235 ≤ d → d ≤ 235 → (q:ℤ)*e = p*d → d=0) :
    ∃ t : ℕ, t < q ∧ ∀ j : ℕ, j < 235 →
      (fl x (b+j) < fl x (b+(j+1)) ↔ q ≤ (t+(j+q-117)*p)%q + p) := by
  let f := fun i : ℕ => fl x (b+i)
  let u := fun i : ℕ => (q:ℤ)*(f i - f 117) - ((i:ℤ)-117)*p
  obtain ⟨k,hk,mx⟩ := Finset.exists_max_image (Finset.range 236) u ⟨0,by simp⟩
  have kn := Finset.mem_range.mp hk
  have band (i : ℕ) (hi : i<236) : 0 ≤ u k-u i ∧ u k-u i < (q:ℤ) := by
    refine ⟨sub_nonneg.mpr (mx i (Finset.mem_range.mpr hi)),?_⟩
    have near : ((u k-u i:ℤ):ℝ) < (q:ℝ)+1 := by
      have h₁ : (f k:ℝ) ≤ ((b:ℝ)+k)*x := by simp [f,fl,Int.floor_le]
      have h₂ : ((b:ℝ)+i)*x < (f i:ℝ)+1 := by
        simpa [f,fl] using Int.lt_floor_add_one (((b+i:ℕ):ℝ)*x)
      have lt : ((k:ℝ)-i)*((q:ℝ)*x-p) < 1 := by
        have kl : (k:ℝ) ≤ 235 := by exact_mod_cast (show k ≤ 235 by omega)
        have il : (i:ℝ) ≤ 235 := by exact_mod_cast (show i ≤ 235 by omega)
        rcases le_total (0:ℝ) ((q:ℝ)*x-p) with h|h
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) i]) h) gap.2
        · have := mul_le_mul_of_nonpos_right (by linarith [Nat.cast_nonneg (α:=ℝ) k] :
              (-235:ℝ) ≤ (k:ℝ)-i) h
          linarith [gap.1]
      unfold u
      push_cast
      have qp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
      linarith [mul_lt_mul_of_pos_left (show (f k:ℝ)-f i < ((k:ℝ)-i)*x+1 by linarith) qp]
    have le : u k-u i < (q:ℤ)+1 := by exact_mod_cast near
    by_contra! h
    have eq : u k-u i = (q:ℤ) := by omega
    unfold u at eq
    have z := cop ((k:ℤ)-i) (f k-f i-1) (by omega) (by omega) (by linarith)
    have : k=i := by omega
    subst i
    omega
  have zero : u 117 = 0 := by simp [u]
  have atc := band 117 (by decide)
  let t := (u k).toNat
  have ht : (t:ℤ)=u k := by unfold t; omega
  refine ⟨t,by omega,?_⟩
  intro j hj
  have r := band j (by omega)
  have s := band (j+1) (by omega)
  have rem : (((t+(j+q-117)*p)%q:ℕ):ℤ) = u k - u j := by
    rw [Int.natCast_emod]
    have eq : ((t+(j+q-117)*p:ℕ):ℤ) = u k - u j + q*(f j-f 117+p) := by
      push_cast [show 117 ≤ j+q by omega]
      rw [ht]
      unfold u
      ring
    rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt r.1 r.2]
  have next : u k-u (j+1) = u k-u j + p - q*(f (j+1)-f j) := by
    unfold u
    push_cast
    ring
  change f j < f (j+1) ↔ _
  constructor
  · intro h
    have ql : (q:ℤ) ≤ q*(f (j+1)-f j) := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  · intro h
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q) (sub_nonpos.mpr bad)
    omega


theorem phase2 (b : ℕ)
    (h₁ : fl (1/√2) (b+117) < fl (1/√2) (b+118))
    (h₂ : fl (1/√2) (b+118) < fl (1/√2) (b+119)) :
    ∃ a : ℕ, a < 99 ∧ ∀ j : ℕ, j < 235 →
      (fl (1/√2) (b+j) < fl (1/√2) (b+(j+1)) ↔ event 140 169 239 j a) := by
  have gl : (1414213:ℝ)/1000000 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have gu : √2 < (1414214:ℝ)/1000000 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have err : -1 < 235*((239:ℝ)*(1/√2)-169) ∧ 235*((239:ℝ)*(1/√2)-169) < 1 := by
    constructor <;> field_simp <;> linarith
  have cop (d e : ℤ) (hd : -235 ≤ d) (he : d ≤ 235) (eq : 239*e=169*d) : d=0 := by
    have z : d=239*(99*e-70*d) := by linarith
    omega
  obtain ⟨t,ht,eval⟩ := rationalize (1/√2) b 169 239 (by decide) (by simpa using err) (by simpa using cop)
  have x := (eval 117 (by decide)).mp h₁
  have y := (eval 118 (by decide)).mp h₂
  norm_num at x y
  have lo : 140 ≤ t := by omega
  refine ⟨t-140,by omega,?_⟩
  intro j hj
  rw [eval j hj]
  unfold event
  have he : t+(j+239-117)*169 = (140+(j+239-117)*169)+(t-140) := by omega
  rw [he,Nat.mod_add_mod]

theorem phase3 (b : ℕ)
    (h₁ : fl (1/√3) (b+117) < fl (1/√3) (b+118))
    (h₂ : fl (1/√3) (b+118) < fl (1/√3) (b+119)) :
    ∃ a : ℕ, a < 41 ∧ ∀ j : ℕ, j < 235 →
      (fl (1/√3) (b+j) < fl (1/√3) (b+(j+1)) ↔ event 224 153 265 j a) := by
  have gl : (1732050:ℝ)/1000000 < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have gu : √3 < (1732051:ℝ)/1000000 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have err : -1 < 235*((265:ℝ)*(1/√3)-153) ∧ 235*((265:ℝ)*(1/√3)-153) < 1 := by
    constructor <;> field_simp <;> linarith
  have cop (d e : ℤ) (hd : -235 ≤ d) (he : d ≤ 235) (eq : 265*e=153*d) : d=0 := by
    have z : d=265*(97*e-56*d) := by linarith
    omega
  obtain ⟨t,ht,eval⟩ := rationalize (1/√3) b 153 265 (by decide) (by simpa using err) (by simpa using cop)
  have x := (eval 117 (by decide)).mp h₁
  have y := (eval 118 (by decide)).mp h₂
  norm_num at x y
  have lo : 224 ≤ t := by omega
  refine ⟨t-224,by omega,?_⟩
  intro j hj
  rw [eval j hj]
  unfold event
  have he : t+(j+265-117)*153 = (224+(j+265-117)*153)+(t-224) := by omega
  rw [he,Nat.mod_add_mod]

theorem phase6 (b : ℕ)
    (h₁ : ¬ fl (1/√6) (b+117) < fl (1/√6) (b+118))
    (h₂ : ¬ fl (1/√6) (b+118) < fl (1/√6) (b+119)) :
    ∃ a : ℕ, a < 49 ∧ ∀ j : ℕ, j < 235 →
      (fl (1/√6) (b+j) < fl (1/√6) (b+(j+1)) ↔ event 0 109 267 j a) := by
  have gl : (2449489:ℝ)/1000000 < √6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have gu : √6 < (2449490:ℝ)/1000000 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have err : -1 < 235*((267:ℝ)*(1/√6)-109) ∧ 235*((267:ℝ)*(1/√6)-109) < 1 := by
    constructor <;> field_simp <;> linarith
  have cop (d e : ℤ) (hd : -235 ≤ d) (he : d ≤ 235) (eq : 267*e=109*d) : d=0 := by
    have z : d=267*(49*e-20*d) := by linarith
    omega
  obtain ⟨t,ht,eval⟩ := rationalize (1/√6) b 109 267 (by decide) (by simpa using err) (by simpa using cop)
  have x := mt (eval 117 (by decide)).mpr h₁
  have y := mt (eval 118 (by decide)).mpr h₂
  norm_num at x y
  have lo : 0 ≤ t := by omega
  refine ⟨t-0,by omega,?_⟩
  intro j hj
  rw [eval j hj]
  unfold event
  have he : t+(j+267-117)*109 = (0+(j+267-117)*109)+(t-0) := by omega
  rw [he,Nat.mod_add_mod]

noncomputable def F (n : ℕ) := fl (1/√6) n
abbrev P (n : ℕ) := InBeatty (√2) n ∧ InBeatty (√3) n
noncomputable def C := Nat.count P
noncomputable def D (n : ℕ) := (C n:ℤ)-F n
def Q (n : ℕ) := F n < F (n+1)

theorem dc (i : ℕ) : D (i+1) = D i + (if P i then 1 else 0) - (if Q i then 1 else 0) := by
  have delta : F (i+1) = F i + if Q i then 1 else 0 := by
    have h : (0:ℝ) < 1/√6 := by positivity
    have u : (1:ℝ)/√6 < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sqrt_nonneg (6:ℝ)]
    have lo : F i ≤ F (i+1) := Int.floor_mono (by push_cast; linarith)
    have hi := Int.floor_le (((i+1:ℕ):ℝ)*(1/√6))
    have v := Int.lt_floor_add_one ((i:ℝ)*(1/√6))
    change (F (i+1):ℝ) ≤ _ at hi
    change _ < (F i:ℝ)+1 at v
    push_cast at hi
    have lt : F (i+1)<F i+2 := by
      have : (F (i+1):ℝ)<(F i:ℝ)+2 := by linarith
      exact_mod_cast this
    unfold Q
    split <;> omega
  have c : C (i+1) = C i + if P i then 1 else 0 := Nat.count_succ _ _
  unfold D
  rw [c,delta]
  split_ifs <;> omega

theorem every_three (i : ℕ) : Q i ∨ Q (i+1) ∨ Q (i+2) := by
  have gt : (1:ℝ)<3*(1/√6) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have hi := Int.floor_le ((i:ℝ)*(1/√6))
  have v := Int.lt_floor_add_one (((i+3:ℕ):ℝ)*(1/√6))
  change (F i:ℝ) ≤ _ at hi
  change _ < (F (i+3):ℝ)+1 at v
  push_cast at v
  have : F i < F (i+3) := by exact_mod_cast (show (F i:ℝ)<(F (i+3):ℝ) by linarith)
  change F i < F (i+1) ∨ F (i+1) < F (i+2) ∨ F (i+2) < F (i+3)
  omega

/-- Immediately before the first strict positive value the discrepancy
is zero. A reference jump in either of the last two positions would
already give a simultaneous hit or contradict minimality. Three consecutive
reference misses are impossible. -/
theorem crossing (n m : ℕ) (hn : 117 ≤ n) (hnm : n < m) (dn : D n < 0) (dm : 0 < D m)
    (miss : ∀ j ≥ n, D j = 0 → P j → ¬ Q j) :
    ∃ t, n ≤ t ∧ D t = -1 ∧ P t ∧ P (t+1) ∧ ¬Q t ∧ ¬Q (t+1) := by
  have h : ∃ k, n ≤ k ∧ 0 < D k := ⟨m,hnm.le,dm⟩
  obtain ⟨k,hk,min⟩ : ∃ k, (n ≤ k ∧ 0 < D k) ∧ ∀ i < k, n ≤ i → D i ≤ 0 := by
    refine ⟨Nat.find h,Nat.find_spec h,fun i hi hni => le_of_not_gt ?_⟩
    exact fun hd => Nat.find_min h hi ⟨hni,hd⟩
  obtain ⟨t,rfl⟩ : ∃ t, k=t+2 := ⟨k-2,by omega⟩
  have ne : t+2 ≠ n := by rintro e; rw [e] at hk; omega
  have a := min (t+1) (by omega) (by omega)
  have b := dc (t+1)
  rw [show t+1+1=t+2 by omega] at b
  have tail : D (t+1) = 0 ∧ P (t+1) ∧ ¬Q (t+1) := by split_ifs at b <;> grind
  have tn : n ≤ t := by
    by_contra! lt
    have eq : t+1 = n := by omega
    rw [← eq] at dn
    omega
  have pre := min t (by omega) tn
  have u := dc t
  by_cases qt : Q t
  · have := miss t tn
    split_ifs at u <;> grind
  by_cases pt : P t
  · exact ⟨t,tn,by rw [if_pos pt,if_neg qt] at u; omega,pt,tail.2.1,qt,tail.2.2⟩
  rw [if_neg pt,if_neg qt] at u
  have dv : D t = 0 := by omega
  have gt : n<t := by
    by_contra! le
    rw [show t=n by omega] at dv
    omega
  obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
  have qi : Q i := (every_three i).resolve_right (fun h => h.elim qt tail.2.2)
  have := min i (by omega) (by omega)
  have z := dc i
  rw [if_pos qi] at z
  have := miss i (by omega)
  split_ifs at z <;> grind

theorem pair_iff (j : ℕ) :
    P j ↔ fl (1/√2) j < fl (1/√2) (j+1) ∧ fl (1/√3) j < fl (1/√3) (j+1) := by
  have a : Irrational (√2) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2 : ℕ) by decide +kernel))
  have b : Irrational (√3) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3 : ℕ) by decide +kernel))
  unfold P fl
  rw [event_iff (by positivity) a, event_iff (by positivity) b]
  simp only [Nat.cast_add,Nat.cast_one]

theorem window (b : ℕ) (d0 : D (b+117) = -1)
    (p0 : P (b+117)) (p1 : P (b+118)) (q0 : ¬Q (b+117)) (q1 : ¬Q (b+118)) :
    ∃ j : ℕ, b ≤ j ∧ D j = 0 ∧ P j ∧ Q j := by
  obtain ⟨a,ha,ea⟩ := phase2 b ((pair_iff _).mp p0).1 ((pair_iff _).mp p1).1
  obtain ⟨y,hy,ey⟩ := phase3 b ((pair_iff _).mp p0).2 ((pair_iff _).mp p1).2
  obtain ⟨c,hc,ec⟩ := phase6 b q0 q1
  let i := 2009*a+49*y+c
  have ep (j r : ℕ) (hj : j<235) (hr : r<7) :
      (pairMask j).testBit (loc i r) = true ↔ P (b+j) := by
    rw [pair_iff,Nat.add_assoc,ea j hj,ey j hj]
    exact readP _ _ _ _ _ ha hy hc hr
  have eq (j r : ℕ) (hj : j<235) (hr : r<7) :
      (refMask j).testBit (loc i r) = true ↔ Q (b+j) := by
    exact (readQ a y c r j ha hy hc hr).trans (ec j hj).symm
  obtain ⟨j,r,hj,hr,z,p,q⟩ := play_hit i (by unfold i; omega) (fun j => D (b+j)) d0 (by
    intro j r hj hr
    rw [← Nat.add_assoc,dc]
    simp only [← ep j r hj hr,← eq j r hj hr]
    cases (pairMask j).testBit (loc i r) <;> cases (refMask j).testBit (loc i r) <;> simp)
  exact ⟨b+j,by omega,z,(ep j r hj hr).mp p,(eq j r hj hr).mp q⟩

theorem result : OMA.R_oeis_a346308_R2.H2 := by
  intro n m hn hnm dn dm
  change (C n:ℤ) < F n at dn
  change F m < (C m:ℤ) at dm
  have d1 : D n<0 := sub_neg.mpr dn
  have d2 : 0<D m := sub_pos.mpr dm
  change ∃ j, n ≤ j+117 ∧ P j ∧ F j = (C j:ℤ) ∧ F (j+1) = (C j:ℤ)+1
  suffices h : ∃ j, n ≤ j+117 ∧ D j = 0 ∧ P j ∧ Q j by
    obtain ⟨j,hj,z,p,q⟩ := h
    have h₁ := dc j
    rw [if_pos p,if_pos q] at h₁
    have h₂ : C (j+1) = C j+1 := by
      unfold C
      rw [Nat.count_succ,if_pos p]
    unfold D at h₁ z
    exact ⟨j,hj,p,by omega,by omega⟩
  by_contra bad
  have miss : ∀ j ≥ n, D j = 0 → P j → ¬Q j :=
    fun j hj z p q => bad ⟨j,by omega,z,p,q⟩
  obtain ⟨t,ht,z,p,r,q,s⟩ := crossing n m hn hnm d1 d2 miss
  obtain ⟨b,rfl⟩ : ∃ b, t=b+117 := ⟨t-117,by omega⟩
  obtain ⟨j,hj,w,hp,hq⟩ := window b z p r q s
  exact bad ⟨j,by omega,w,hp,hq⟩

end Window346308

theorem OMA.solution : OMA.R_oeis_a346308_R2.H2 := Window346308.result
