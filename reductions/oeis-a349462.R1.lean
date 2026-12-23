import OMAStatements.S_oeis_a349462
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a349462_R1
open Finset OMA.S_oeis_a349462
open scoped Classical
noncomputable section

-- The endpoint viewpoint is related to @wzwzwz9394, note 2449385.
-- All bounds here use intercepts, with no restriction on slopes or overlaps.
private def mark (W n r x y : ℤ) : Prop :=
  ∃ a b : ℤ, -W ≤ b ∧ b ≤ W ∧ x = a*n+b ∧ y = a*r+b

private def twin (W n r m s x y : ℤ) : Prop :=
  mark W n r x y ∨ mark W n r (m-x) (s-y)

private def sync (W n r m s : ℤ) : Prop :=
  ∀ x y u v : ℤ, mark W n r x u → mark W n r y v →
    (x ≤ y ↔ u ≤ v) ∧ (x+y ≤ m ↔ u+v ≤ s) ∧ (m ≤ x+y ↔ s ≤ u+v)

private theorem compare_at {H z : ℤ} (hz : 2*H < z) (pz : 0 < z)
    (a b q t : ℤ) (lo : -H ≤ b) (hi : b ≤ H) (tl : -H ≤ t) (th : t < z-H) :
    (a*z+b ≤ q*z+t ↔ a < q ∨ a=q ∧ b ≤ t) := by
  rcases lt_trichotomy a q with h|h|h
  · have f := mul_le_mul_of_nonneg_right (show a+1 ≤ q by omega) pz.le
    rw [add_mul,one_mul] at f
    omega
  · subst a;omega
  · have f := mul_le_mul_of_nonneg_right (show q+1 ≤ a by omega) pz.le
    rw [add_mul,one_mul] at f
    omega

private theorem compress {W n r : ℤ} (pw : 1 ≤ W) (hr : 4*W+3 ≤ r)
    (hn : r ≤ n) (m : ℤ) : ∃ s, sync W n r m s := by
  let H := 2*W+1
  have hn0 : 0 < n := by omega
  have hr0 : 0 < r := by omega
  have un : 2*H < n := by omega
  have ur : 2*H < r := by omega
  let q := (m+H)/n
  let t := m-q*n
  have l : -H ≤ t := by
    have a := Int.emod_nonneg (m+H) hn0.ne'
    rw [Int.emod_def,mul_comm n] at a
    unfold t q
    omega
  have h : t < n-H := by
    have a := Int.emod_lt_of_pos (m+H) hn0
    rw [Int.emod_def,mul_comm n] at a
    unfold t q
    omega
  let s := q*r+min t H
  have cut (a b : ℤ) (bl : -H ≤ b) (bu : b ≤ H) :
      (a*n+b ≤ m ↔ a*r+b ≤ s) := by
    have A := compare_at un hn0 a b q t bl bu l h
    have B := compare_at ur hr0 a b q (min t H) bl bu (by omega) (by omega)
    unfold s
    rw [show q*n+t=m by unfold t;ring] at A
    rw [A,B]
    omega
  refine ⟨s,?_⟩
  rintro x y u v ⟨a,b,l1,h1,rfl,rfl⟩ ⟨c,d,l2,h2,rfl,rfl⟩
  constructor
  · exact (compare_at un hn0 a b c d (by omega) (by omega) (by omega) (by omega)).trans
      (compare_at ur hr0 a b c d (by omega) (by omega) (by omega) (by omega)).symm
  have a1 := cut (a+c) (b+d) (by omega) (by omega)
  have a2 := cut (a+c) (b+d+1) (by omega) (by omega)
  rw [add_mul,add_mul] at a1 a2
  omega

private theorem synced_le {W n r m s x y u v : ℤ} (e : sync W n r m s)
    (a : twin W n r m s x u) (b : twin W n r m s y v) :
    x ≤ y ↔ u ≤ v := by
  rcases a with a|a <;> rcases b with b|b
  · exact (e _ _ _ _ a b).1
  · have h := (e _ _ _ _ a b).2.1
    omega
  · have h := (e _ _ _ _ a b).2.2
    omega
  · have h := (e _ _ _ _ b a).1
    omega

private theorem turn {W n r m s x y : ℤ} (e : twin W n r m s x y) :
    twin W n r m s (m-x) (s-y) := by
  rcases e with e|e
  · exact Or.inr (by simpa using e)
  · exact Or.inl e

private theorem enlarge {W n r x y : ℤ} (e : mark W n r x y) :
    mark (W+1) n r x y := by
  obtain ⟨a,b,l,h,ex,ey⟩ := e
  exact ⟨a,b,by omega,by omega,ex,ey⟩

private theorem shift {W n r m s x y : ℤ} (e : twin W n r m s x y) :
    twin (W+1) n r m s x y ∧ twin (W+1) n r m s (x+1) (y+1) := by
  rcases e with e|e
  · refine ⟨Or.inl (enlarge e),Or.inl ?_⟩
    obtain ⟨a,b,l,h,ex,ey⟩ := e
    exact ⟨a,b+1,by omega,by omega,by omega,by omega⟩
  · refine ⟨Or.inr (enlarge e),Or.inr ?_⟩
    obtain ⟨a,b,l,h,ex,ey⟩ := e
    exact ⟨a,b-1,by omega,by omega,by omega,by omega⟩

private def hit (L R : ℕ → ℤ) (k : ℕ) (x : ℤ) : Prop :=
  ∃ i ≤ k, L i ≤ x ∧ x ≤ R i

private def way (L R : ℕ → ℤ) (k : ℕ) (m x : ℤ) : Prop :=
  1 ≤ x ∧ x < m-x ∧ hit L R k x ∧ hit L R k (m-x)

private theorem sameHit {W n r m s x y : ℤ} {L R A B : ℕ → ℤ} {k : ℕ}
    (e : sync W n r m s)
    (left : ∀ i ≤ k, mark W n r (L i) (A i))
    (right : ∀ i ≤ k, mark W n r (R i) (B i))
    (t : twin W n r m s x y) : hit L R k x ↔ hit A B k y := by
  unfold hit
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  exact and_congr (synced_le e (Or.inl (left i hi)) t)
    (synced_le e t (Or.inl (right i hi)))

private theorem sameWay {W n r m s x y : ℤ} {L R A B : ℕ → ℤ} {k : ℕ}
    (w : 1 ≤ W) (e : sync W n r m s)
    (left : ∀ i ≤ k, mark W n r (L i) (A i))
    (right : ∀ i ≤ k, mark W n r (R i) (B i))
    (t : twin W n r m s x y) : way L R k m x ↔ way A B k s y := by
  have one : mark W n r 1 1 := ⟨0,1,by omega,w,by simp,by simp⟩
  have lt : x < m-x ↔ y < s-y := by
    have q := synced_le e (turn t) t
    omega
  exact and_congr (synced_le e (Or.inl one) t)
    (and_congr lt (and_congr (sameHit e left right t) (sameHit e left right (turn t))))

-- In each pair of intervals the permissible smaller summands form an interval.
-- Its left endpoint is 1, L_i, or m-R_j. Its successor detects multiplicity.
private theorem first_two {W n r m s x : ℤ} {L R A B : ℕ → ℤ} {k : ℕ}
    (w : 1 ≤ W)
    (left : ∀ i ≤ k, mark W n r (L i) (A i))
    (right : ∀ i ≤ k, mark W n r (R i) (B i))
    (t : way L R k m x) :
    ∃ z y, twin W n r m s z y ∧ way L R k m z ∧ (x ≠ z → way L R k m (z+1)) := by
  obtain ⟨lx,ux,⟨i,hi,l1,r1⟩,⟨j,hj,l2,r2⟩⟩ := t
  let z := max 1 (max (L i) (m-R j))
  have rel : ∃ y, twin W n r m s z y := by
    rcases max_choice 1 (max (L i) (m-R j)) with h|h
    · exact ⟨1,Or.inl ⟨0,1,by omega,w,by rw [zero_mul,zero_add];exact h,by simp⟩⟩
    rcases max_choice (L i) (m-R j) with u|u
    · exact ⟨A i,Or.inl (by rw [show z = L i from h.trans u];exact left i hi)⟩
    · refine ⟨s-B j,Or.inr ?_⟩
      rw [show z = m-R j from h.trans u,sub_sub_cancel,sub_sub_cancel]
      exact right j hj
  obtain ⟨y,ty⟩ := rel
  refine ⟨z,y,ty,?_,?_⟩
  · exact ⟨by omega,by omega,⟨i,hi,by omega,by omega⟩,⟨j,hj,by omega,by omega⟩⟩
  · intro ne
    exact ⟨by omega,by omega,⟨i,hi,by omega,by omega⟩,⟨j,hj,by omega,by omega⟩⟩

private theorem revMark {W n r x y : ℤ} (h : mark W n r x y) : mark W r n y x := by
  obtain ⟨a,b,l,u,p,q⟩ := h
  exact ⟨a,b,l,u,q,p⟩

private theorem revSync {W n r m s : ℤ} (e : sync W n r m s) : sync W r n s m := by
  intro x y u v a b
  obtain ⟨h,t,z⟩ := e _ _ _ _ (revMark a) (revMark b)
  exact ⟨h.symm,t.symm,z.symm⟩

private theorem transfer {W n r m s : ℤ} {L R A B : ℕ → ℤ} {k : ℕ}
    (w : 1 ≤ W) (e : sync (W+1) n r m s)
    (left : ∀ i ≤ k, mark W n r (L i) (A i))
    (right : ∀ i ≤ k, mark W n r (R i) (B i)) :
    (∃! x, way L R k m x) → ∃! y, way A B k s y := by
  have lift := fun {x y} (t : twin (W+1) n r m s x y) => sameWay (by omega : 1 ≤ W+1) e
    (fun i hi => enlarge (left i hi)) (fun i hi => enlarge (right i hi)) t
  rintro ⟨x,hx,uniq⟩
  obtain ⟨z,y,t,hz,_⟩ := first_two (s:=s) w left right hx
  have eq := uniq z hz
  subst z
  refine ⟨y,(lift (shift t).1).mp hx,?_⟩
  intro v hv
  obtain ⟨u,p,b,hu,more⟩ := first_two (s:=m) w (fun i h => revMark (left i h))
    (fun i h => revMark (right i h)) hv
  have d : twin W n r m s p u := b.imp revMark revMark
  have ex := uniq p ((lift (shift d).1).mpr hu)
  have ey : u=y := le_antisymm
    ((synced_le e (shift d).1 (shift t).1).mp ex.le)
    ((synced_le e (shift t).1 (shift d).1).mp ex.ge)
  by_contra ne
  have bad := uniq (p+1) ((lift (shift d).2).mpr (more (by omega)))
  omega

private def width (b d : ℕ → ℤ) (k : ℕ) : ℤ :=
  (((range (k+1)).sup (fun i => max (b i).natAbs (d i).natAbs) : ℕ) : ℤ) + 1

private def cap (b d : ℕ → ℤ) (k : ℕ) := 4*(width b d k+1)+3

private def ev (a b : ℕ → ℤ) (n : ℤ) := fun i => a i*n + b i

private def rule (a b c d : ℕ → ℤ) (k : ℕ) (n : ℤ) : Prop :=
  ∀ m : ℤ, 1 ≤ m → m ≤ ev c d n k + 1 →
    (hit (ev a b n) (ev c d n) k m ↔
      (m ≤ n ∧ (m=1 ∨ m=n)) ∨ (n < m ∧ ∃! x, way (ev a b n) (ev c d n) k m x))

def H1 : Prop := ∀ (a b c d : ℕ → ℤ) (k : ℕ),
  (∀ n : ℤ, 3 < n → n ≤ cap b d k → rule a b c d k n) →
  ∀ n : ℤ, 3 < n → rule a b c d k n

section Finite

set_option maxHeartbeats 1800000 in
theorem finite_parameters : H1 := by
  intro a b c d k checks n hn
  let W := width b d k
  let r := cap b d k
  have w : 1 ≤ W := by unfold W width;omega
  have er : r = 4*(W+1)+3 := rfl
  rcases le_or_gt n r with f|f
  · exact checks n hn f
  intro m lm um
  obtain ⟨s,e⟩ := compress (by omega : 1 ≤ W+1) er.le f.le m
  have bound (i : ℕ) (hi : i ≤ k) : -W ≤ b i ∧ b i ≤ W ∧ -W ≤ d i ∧ d i ≤ W := by
    have h := Finset.le_sup (f:=fun j => max (b j).natAbs (d j).natAbs)
      (show i ∈ range (k+1) from mem_range.mpr (by omega))
    unfold W width
    omega
  have L (i : ℕ) (hi : i ≤ k) : mark W n r (ev a b n i) (ev a b r i) :=
    ⟨a i,b i,(bound i hi).1,(bound i hi).2.1,rfl,rfl⟩
  have R (i : ℕ) (hi : i ≤ k) : mark W n r (ev c d n i) (ev c d r i) :=
    ⟨c i,d i,(bound i hi).2.2.1,(bound i hi).2.2.2,rfl,rfl⟩
  have one : twin (W+1) n r m s 1 1 := Or.inl ⟨0,1,by omega,by omega,by simp,by simp⟩
  have param : twin (W+1) n r m s n r := Or.inl ⟨1,0,by omega,by omega,by simp,by simp⟩
  have value : twin (W+1) n r m s m s := Or.inr ⟨0,0,by omega,by omega,by simp,by simp⟩
  have top := (shift (Or.inl (R k le_rfl) :
      twin W n r m s (ev c d n k) (ev c d r k))).2
  have test := checks r (by omega) le_rfl s ((synced_le e one value).mp lm)
    ((synced_le e value top).mp um)
  have rr : (∃! x, way (ev a b n) (ev c d n) k m x) ↔
      (∃! x, way (ev a b r) (ev c d r) k s x) :=
    ⟨transfer w e L R,transfer w (revSync e)
      (fun i h => revMark (L i h)) (fun i h => revMark (R i h))⟩
  have mn := synced_le e value param
  have nm := synced_le e param value
  have mo := synced_le e value one
  have om := synced_le e one value
  rw [sameHit e (fun i h => enlarge (L i h)) (fun i h => enlarge (R i h)) value,
    test, rr, mn, show (m = 1 ↔ s = 1) by omega, show (m = n ↔ s = r) by omega,
    show (n < m ↔ r < s) by omega]

end Finite

def H2 : Prop := ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  ∀ (k : ℕ) (n : ℤ), 3 < n → n ≤ cap b d k →
  ∀ m : ℤ, 1 ≤ m → m ≤ ev c d n k + 1 → m ≤ n →
    (hit (ev a b n) (ev c d n) k m ↔ m=1 ∨ m=n)

def H3 : Prop := ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  ∀ (k : ℕ) (n : ℤ), 3 < n → n ≤ cap b d k →
  ∀ m : ℤ, n < m → m ≤ ev c d n k + 1 →
    (hit (ev a b n) (ev c d n) k m ↔
      ∃! x, way (ev a b n) (ev c d n) k m x)

section Integer

private theorem unique {α : Type} (S : Set α) : S.ncard = 1 ↔ ∃! z, z ∈ S := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl,fun _ h => h⟩
  · rintro ⟨z,h,f⟩
    refine ⟨z,Set.ext fun x => ?_⟩
    exact ⟨fun hx => f x hx,fun e => (show x=z from e).symm ▸ h⟩

private def reps (T : Set ℕ) (u : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ p.1+p.2 = u}

private theorem bridge {T : Set ℕ} {u k : ℕ} {L R : ℕ → ℤ}
    (pos : ∀ i ∈ T, 0 < i)
    (ih : ∀ i : ℕ, i < u → 0 < i → (i ∈ T ↔ hit L R k i)) :
    (reps T u).ncard = 1 ↔ ∃! x, way L R k u x := by
  have fw (p : ℕ × ℕ) (hp : p ∈ reps T u) : way L R k u p.1 := by
    obtain ⟨i,j⟩ := p
    change i ∈ T ∧ j ∈ T ∧ i < j ∧ i+j=u at hp
    obtain ⟨a,b,t,e⟩ := hp
    have l := pos _ a
    have r := pos _ b
    refine ⟨by omega,by omega,(ih i (by omega) l).mp a,?_⟩
    rw [show (u:ℤ)-i = j by omega]
    exact (ih j (by omega) r).mp b
  have bw (x : ℤ) (hx : way L R k u x) :
      (x.toNat,((u:ℤ)-x).toNat) ∈ reps T u := by
    obtain ⟨a,b,l,r⟩ := hx
    change x.toNat ∈ T ∧ ((u:ℤ)-x).toNat ∈ T ∧
      x.toNat < ((u:ℤ)-x).toNat ∧ x.toNat+((u:ℤ)-x).toNat = u
    refine ⟨(ih _ (by omega) (by omega)).mpr ?_,(ih _ (by omega) (by omega)).mpr ?_,
      by omega,by omega⟩
    · rwa [Int.toNat_of_nonneg (show 0 ≤ x by omega)]
    · rwa [Int.toNat_of_nonneg (show 0 ≤ (u:ℤ)-x by omega)]
  rw [unique]
  constructor
  · rintro ⟨p,a,h⟩
    refine ⟨p.1,fw p a,fun x hx => ?_⟩
    have e := congrArg Prod.fst (h _ (bw x hx))
    change x.toNat = p.1 at e
    have l := hx.1
    omega
  · rintro ⟨x,b,h⟩
    refine ⟨(x.toNat,((u:ℤ)-x).toNat),bw x b,fun p hp => ?_⟩
    have e : (p.1:ℤ) = x := h _ (fw p hp)
    have f : p.1 + p.2 = u := hp.2.2.2
    apply Prod.ext <;> simp only <;> omega

end Integer

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349462.main := by
  intro finite seeds step S a b c d hS st T ht k n hn m lm um
  have law : rule a b c d k n := by
    apply finite a b c d k _ _ (by omega)
    intro r hr capr x lx ux
    rcases le_or_gt x r with l|l
    · simp only [seeds S a b c d hS st k r hr capr x lx ux l,l,l.not_gt,
        true_and,false_and,or_false]
    · simp only [step S a b c d hS st k r hr capr x l ux,l,l.not_ge,
        true_and,false_and,false_or]
  obtain ⟨one,start,gap,ruleT⟩ := ht n (by omega)
  have pos (i : ℕ) (h : i ∈ T n) : 0 < i := by
    have := gap i h
    omega
  have eq (u : ℕ) (lo : 0 < u) (hi : (u:ℤ) ≤ ev c d n k + 1) :
      u ∈ T n ↔ hit (ev a b n) (ev c d n) k u := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      rw [law u (by omega) hi]
      rcases le_or_gt u n with le|lt
      · constructor
        · intro mem
          have t := gap u mem
          exact Or.inl ⟨by omega,by omega⟩
        · rintro (⟨_,t⟩|⟨e,_⟩)
          · rcases t with t|t
            · rw [show u=1 by omega];exact one
            · rw [show u=n by omega];exact start
          · omega
      · have v := bridge (u:=u) (k:=k) (L:=ev a b n) (R:=ev c d n)
          pos (fun i h l => ih i h l (by omega))
        rw [ruleT u lt]
        have a1 : ¬ (u:ℤ) ≤ n := by omega
        have a2 : (n:ℤ) < u := by omega
        simp only [a1,a2,false_and,false_or,true_and]
        exact v
  constructor
  · rintro ⟨u,t,rfl⟩
    exact (eq u (by omega) um).mp t
  · intro e
    have em : (m.toNat:ℤ) = m := by omega
    refine ⟨m.toNat,(eq _ (by omega) (by rwa [em])).mpr ?_,em⟩
    rw [em]
    exact e

end
end OMA.R_oeis_a349462_R1
