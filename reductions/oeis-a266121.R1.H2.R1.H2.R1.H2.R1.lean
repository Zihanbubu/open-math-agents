import OMAReductions.R_oeis_a266121_R1_H2_R1_H2_R1

-- Reduction oeis-a266121.R1.H2.R1.H2.R1.H2.R1 of step oeis-a266121.R1.H2.R1.H2.R1.H2
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A266121. Compare the sparse-bit construction
-- of @perturbedmuffin in R1. Here every prefix has a bounded padding length.

namespace OMA.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a266121 Finset
open OMA.R_oeis_a266121_R1 (terms_length terms_rev_getD)
open scoped Classical

/-- A whole square-root-sized family of compatible multiples of four
exists below every sufficiently large cutoff of the indicated form. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ,
    ∃ S : Finset ℕ, 2^L ≤ S.card ∧ ∀ q ∈ S, 0 < q ∧ q ≤ C*4^L ∧
      4 ∣ q ∧ Fibbinary (1+x*q)

/-- Open lower-envelope estimate. Count omissions among multiples of four
only. No prescribed term, order, or first-occurrence time is required. -/
def H2 : Prop := ∀ C : ℕ, 0 < C → ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
    2 * ((Icc 1 (C*4^L)).filter (fun q =>
      4 ∣ q ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = q)).card < 2^L

theorem shift (z : ℕ) (hz : Fibbinary z) : Fibbinary (4*z) ∧ Fibbinary (4*z+1) := by
  have h (b : Bool) : Fibbinary (Nat.bit b (Nat.bit false z)) := by
    let y := Nat.bit b (Nat.bit false z)
    change y &&& (Nat.bit false y) = 0
    unfold y
    rw [Nat.land_bit, Nat.land_bit]
    change Nat.bit (b && false) (Nat.bit (false && b) (z &&& (2*z))) = 0
    unfold Fibbinary at hz
    rw [hz]
    cases b <;> rfl
  have e : 4*z = 2*(2*z) := by omega
  rw [e]
  exact ⟨h false,h true⟩

theorem codes (L : ℕ) : ∃ S : Finset ℕ, S.card = 2^L ∧
    ∀ z ∈ S, 0 < z ∧ z < 2*4^L ∧ Fibbinary z := by
  induction L with
  | zero =>
    refine ⟨{1}, rfl, ?_⟩
    intro z hz
    rw [mem_singleton.mp hz]
    unfold Fibbinary
    decide
  | succ L ih =>
    obtain ⟨S,sz,good⟩ := ih
    let f := fun z : ℕ => 4*z
    let g := fun z : ℕ => 4*z+1
    have hf : Function.Injective f := by intro x y; unfold f; omega
    have hg : Function.Injective g := by intro x y; unfold g; omega
    have dis : Disjoint (S.image f) (S.image g) := by
      refine disjoint_left.mpr ?_
      intro z h₁ h₂
      obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
      obtain ⟨j,_,e⟩ := mem_image.mp h₂
      unfold f g at e
      omega
    refine ⟨S.image f ∪ S.image g, ?_, ?_⟩
    · rw [card_union_of_disjoint dis, card_image_of_injective _ hf,
        card_image_of_injective _ hg, sz, pow_succ]; omega
    · intro z hz
      rw [pow_succ]
      rcases mem_union.mp hz with h | h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨p,l,ok⟩ := good i hi
        exact ⟨by unfold f; omega,by unfold f; omega,(shift i ok).1⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨p,l,ok⟩ := good i hi
        exact ⟨by unfold g; omega,by unfold g; omega,(shift i ok).2⟩

theorem periodic (x : ℕ) (hx : 0 < x) : ∃ a k : ℕ, 0 < k ∧
    4^a * 4^k ≡ 4^a [MOD x] := by
  obtain ⟨i,_,j,_,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (x+1)) (t := range x) (f := fun i => 4^i % x)
    (by simp) (fun i _ => mem_range.mpr (Nat.mod_lt _ hx))
  change 4^i % x = 4^j % x at e
  rcases lt_or_gt_of_ne ne with h|h
  · refine ⟨i,j-i,by omega,?_⟩
    rw [← pow_add, Nat.add_sub_of_le h.le]
    exact e.symm
  · refine ⟨j,i-j,by omega,?_⟩
    rw [← pow_add, Nat.add_sub_of_le h.le]
    exact e

theorem zeros (z n : ℕ) (h : Fibbinary z) : Fibbinary (4^n*z) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (shift _ ih).1

/-- Append n blocks, taking a low 1 in exactly t of them. -/
theorem pad (x a k : ℕ) (hk : 0 < k) (e : 4^a * 4^k ≡ 4^a [MOD x])
    (y : ℕ) (hy : Fibbinary y) (n t : ℕ) (ht : t ≤ n) :
    ∃ z : ℕ, (4^k)^n*y ≤ z ∧ z < (4^k)^n*(y+1) ∧ Fibbinary z ∧
      4^a*z ≡ 4^a*(y+t) [MOD x] := by
  induction n generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    exact ⟨y,by simp,by simp,hy,by simp [Nat.ModEq]⟩
  | succ n ih =>
    obtain ⟨v,lo,hi,fv,em⟩ := ih (t-1) (by omega)
    have bnd : 4 ≤ 4^k := Nat.pow_le_pow_right (show 0 < 4 by decide) hk
    have lo' := Nat.mul_le_mul_left (4^k) lo
    have hi' := Nat.mul_le_mul_left (4^k) hi
    have fg : Fibbinary (4^k*v+1) := by
      rw [show k = k-1+1 by omega, pow_succ', mul_assoc]
      exact (shift _ (zeros v (k-1) fv)).2
    have et : 4^a * (4^k*v) ≡ 4^a * (y+(t-1)) [MOD x] := by
      rw [← mul_assoc]
      exact (e.mul_right v).trans em
    rw [pow_succ', mul_assoc, mul_assoc]
    by_cases z : t = 0
    · subst t
      exact ⟨4^k*v,lo',by nlinarith only [hi',bnd],zeros v k fv,et⟩
    · refine ⟨4^k*v+1,by omega,by nlinarith only [hi',bnd],fg,?_⟩
      rw [mul_add, mul_one, show y+t = y+(t-1)+1 by omega, mul_add, mul_one]
      exact et.add_right _

theorem abundant : H1 := by
  intro x hx
  obtain ⟨a,k,hk,period⟩ := periodic x hx
  let B := (4^k)^x
  have pb : 0 < B := by unfold B; positivity
  refine ⟨4 * (4^a * (B*2)),by positivity,?_⟩
  intro L
  obtain ⟨S,size,valid⟩ := codes L
  have lift (y : ℕ) (fy : Fibbinary y) :
      ∃ q : ℕ, 4*(4^a*(B*y)) ≤ x*q ∧ x*q < 4*(4^a*(B*(y+1))) ∧
        4 ∣ q ∧ Fibbinary (1+x*q) := by
    obtain ⟨z,lo,hi,fz,eq⟩ := pad x a k hk period y fy x (x-y%x) (by omega)
    have h : x ∣ y+(x-y%x) := by
      refine ⟨y/x+1,?_⟩
      have := Nat.mod_add_div y x
      have := Nat.mod_lt y hx
      rw [Nat.mul_succ]
      omega
    obtain ⟨u,hu⟩ := (eq.dvd_iff (dvd_refl x)).mpr (dvd_mul_of_dvd_right h _)
    refine ⟨4*u,?_,?_,dvd_mul_right _ _,?_⟩
    · rw [mul_left_comm x, ← hu]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lo)
    · rw [mul_left_comm x, ← hu]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hi (by positivity))
        (by decide)
    · rw [mul_left_comm x, ← hu, add_comm]
      exact (shift _ (zeros z a fz)).2
  choose! g hg using lift
  have inc (y z : ℕ) (fy : Fibbinary y) (fz : Fibbinary z) (lt : y < z) :
      x*g y < x*g z := by
    refine (hg y fy).2.1.trans_le (le_trans ?_ (hg z fz).1)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt))
  have inj : Set.InjOn g S := by
    intro y hy z hz e
    have fy := (valid y hy).2.2
    have fz := (valid z hz).2.2
    rcases lt_trichotomy y z with h|h|h
    · exact False.elim ((inc y z fy fz h).ne (congrArg (x * ·) e))
    · exact h
    · exact False.elim ((inc z y fz fy h).ne (congrArg (x * ·) e.symm))
  refine ⟨S.image g,by rw [card_image_of_injOn inj,size],?_⟩
  intro q hq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨py,ly,fy⟩ := valid y hy
  obtain ⟨lo,hi,four,ok⟩ := hg y fy
  refine ⟨?_,?_,four,ok⟩
  · have : 0 < x * g y := lt_of_lt_of_le (by positivity) lo
    by_contra! h
    rw [show g y = 0 by omega, mul_zero] at this
    omega
  · calc
      g y ≤ x*g y := Nat.le_mul_of_pos_left _ hx
      _ ≤ 4*(4^a*(B*(y+1))) := hi.le
      _ ≤ 4*(4^a*(B*(2*4^L))) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ly))
      _ = _ := by ring

theorem head (n : ℕ) : a (n+1) = (terms n).headD 0 := by
  have e := terms_rev_getD (show n ≤ n+1 by omega) (show n < n+1 by omega)
  unfold a
  rw [Nat.add_sub_cancel, e]
  cases n with
  | zero => rfl
  | succ n =>
    rw [terms, List.reverse_cons, List.getD_append_right _ _ _ _
      (by rw [List.length_reverse,terms_length]), List.length_reverse,terms_length,
      Nat.sub_self]
    rfl

theorem in_terms (q n : ℕ) : q ∈ terms n ↔ ∃ j ≤ n, a (j+1) = q := by
  induction n with
  | zero => simp [terms,head,eq_comm]
  | succ n ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (h|⟨j,hj,e⟩)
      · exact ⟨n+1,le_rfl,by rw [head,terms,List.headD_cons,h]⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,hj,e⟩
      rcases hj.eq_or_lt with he|lt
      · subst j
        rw [head,terms,List.headD_cons] at e
        exact Or.inl e.symm
      · exact Or.inr ⟨j,by omega,e⟩

theorem main : H1 → H2 → OMA.R_oeis_a266121_R1_H2_R1_H2_R1.H2 := by
  intro many sparse m _ seen
  let x := m+1
  have hx : 0 < x := by omega
  have cover (l : ℕ) (hl : l ≤ m) : ∃ N, ∀ t ≥ N, ∀ i, 1 ≤ i → i ≤ l → i ∈ terms t := by
    induction l with
    | zero => exact ⟨0, by intros; omega⟩
    | succ l ih =>
      obtain ⟨N,hN⟩ := ih (by omega)
      obtain ⟨i,hi,e⟩ := seen (l+1) (by omega) hl
      refine ⟨N+i,?_⟩
      intro t ht z hz h
      rcases h.eq_or_lt with eq|lt
      · subst z
        exact (in_terms _ _).mpr ⟨i-1,by omega,by rwa [Nat.sub_add_cancel hi]⟩
      · exact hN t (by omega) z hz (by omega)
  obtain ⟨N,hN⟩ := cover m le_rfl
  obtain ⟨C,pC,hC⟩ := many x hx
  obtain ⟨L,large,small⟩ := sparse C pC (2*(N+1))
  obtain ⟨S,sz,ok⟩ := hC L
  let T := (Icc 1 (C*4^L)).filter (fun q => 4 ∣ q ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = q)
  change 2*T.card < 2^L at small
  have notin : ¬ S ⊆ T ∪ (terms N).toFinset := by
    intro h
    have lt := Nat.lt_two_pow_self (n := L)
    have e := List.toFinset_card_le (l := terms N)
    rw [terms_length] at e
    have := (card_le_card h).trans (card_union_le T (terms N).toFinset)
    omega
  obtain ⟨q,hq,absent⟩ := not_subset.mp notin
  obtain ⟨pq,bq,fq,comp⟩ := ok q hq
  have hit : ∃ n : ℕ, 1 ≤ n ∧ a n = q := by
    by_contra missing
    exact absent (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pq,bq⟩,fq,missing⟩))
  obtain ⟨n,hn,e⟩ := hit
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have late : N ≤ t := by
    by_contra! lt
    exact absent (mem_union_right _ (List.mem_toFinset.mpr ((in_terms _ _).mpr ⟨t,lt.le,e⟩)))
  rw [head] at e
  by_cases old : x ∈ terms t
  · obtain ⟨j,_,eq⟩ := (in_terms _ _).mp old
    exact ⟨j+1,by omega,eq⟩
  let U := {r : ℕ | 0 < r ∧ r ∉ terms t ∧ Fibbinary (1+r*(terms t).headD 0)}
  have good : x ∈ U := ⟨hx,old,by rw [e]; exact comp⟩
  have fresh : next (terms t) ∈ U := Nat.sInf_mem ⟨_,good⟩
  have le : next (terms t) ≤ x := Nat.sInf_le good
  have eq : next (terms t) = x := le.eq_or_lt.resolve_right fun lt =>
    fresh.2.1 (hN t late _ fresh.1 (by omega))
  exact ⟨t+1+1,by omega,by rw [head,terms,List.headD_cons]; exact eq⟩

end OMA.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1
