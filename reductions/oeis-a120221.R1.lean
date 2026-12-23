import OMAStatements.S_oeis_a120221
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a120221_R1
open Finset OMA.S_oeis_a120221
open scoped Classical
noncomputable section

-- Compare Gayfulin and Shulga, arXiv:1811.10139, Theorem 4.
-- We use 1/q^2 on the open left half and a two-sided interval argument.
private theorem jump {u v : ℝ} (hu : 0 < u) (lt : u < v) :
    ∃ k : ℕ, 0 < k ∧ 0 ≤ v-k*u ∧ v-k*u < u := by
  have r : 1 ≤ v/u := (le_div_iff₀ hu).mpr (by linarith)
  refine ⟨⌊v/u⌋₊,Nat.floor_pos.mpr r,?_,?_⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ hu).mp (Nat.floor_le (by linarith)))
  · have t := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (v/u))
    linarith

set_option maxHeartbeats 1600000 in
private theorem brackets (x : ℝ) (hx : 0 < x) (half : x < 1/2)
    (irr : ∀ a b : ℕ, 0 < b → x*b ≠ (a:ℝ)) (N : ℕ) :
    ∃ a b c d : ℕ, N < b ∧ N < d ∧
      (b:ℝ)*c = (a:ℝ)*d + 1 ∧ 0 < x*b-a ∧ x*b-a < c-x*d := by
  induction N with
  | zero => exact ⟨0,1,1,1,by decide,by decide,by norm_num,by simpa using hx,by norm_num;linarith⟩
  | succ n ih =>
    obtain ⟨a,b,c,d,hb,hd,det,h,l⟩ := ih
    obtain ⟨k,hk,hk0,hk1⟩ := jump h l
    let C := c+k*a
    let D := d+k*b
    have dd : b < D := by have := Nat.le_mul_of_pos_left b hk;unfold D;omega
    have e : (C:ℝ)-x*D = (c-x*d)-k*(x*b-a) := by unfold C D;push_cast;ring
    have pos : 0 < (C:ℝ)-x*D := lt_of_le_of_ne (by rwa [e]) (by
      intro f
      exact irr C D (by omega) (by linarith))
    obtain ⟨j,hj,hj0,hj1⟩ := jump pos (by rwa [e])
    let A := a+j*C
    let B := b+j*D
    have bb : D < B := by have := Nat.le_mul_of_pos_left D hj;unfold B;omega
    have f : x*B-A = (x*b-a)-j*((C:ℝ)-x*D) := by unfold A B;push_cast;ring
    refine ⟨A,B,C,D,by omega,by omega,?_,?_,by rwa [f]⟩
    · unfold A B C D
      push_cast
      linear_combination det
    · exact lt_of_le_of_ne (by rwa [f]) (by
        intro z
        exact irr A B (by omega) (by linarith))

def H1 : Prop := ∀ x : ℝ, 0 < x → x < 1/2 →
  (∀ a b : ℕ, 0 < b → x*b ≠ (a:ℝ)) → ∀ N : ℕ, ∃ a b c d : ℕ,
    N < b ∧ N < d ∧ 0 < x-(a:ℝ)/b ∧ x-(a:ℝ)/b < 1/(b:ℝ)^2 ∧
    0 < (c:ℝ)/d-x ∧ (c:ℝ)/d-x < 1/(d:ℝ)^2

section Fractions

set_option maxHeartbeats 1600000 in
theorem approximation : H1 := by
  intro x hx half irr N
  obtain ⟨a,b,c,d,hb,hd,det,h,l⟩ := brackets x hx half irr N
  obtain ⟨k,hk,hk0,hk1⟩ := jump h l
  let C := c+k*a
  let D := d+k*b
  have dd : d ≤ D := by unfold D;omega
  have e : (C:ℝ)-x*D = (c-x*d)-k*(x*b-a) := by unfold C D;push_cast;ring
  have pos : 0 < (C:ℝ)-x*D := lt_of_le_of_ne (by rwa [e]) (by
    intro f
    exact irr C D (by omega) (by linarith))
  have nb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have nd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have nD : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have det' : (b:ℝ)*C = (a:ℝ)*D+1 := by
    unfold C D;push_cast;linear_combination det
  have left : (x*b-a)*b < 1 := by
    linarith [mul_lt_mul_of_pos_right l nb,mul_pos h nd]
  have right : ((C:ℝ)-x*D)*D < 1 := by
    have t : (C:ℝ)-x*D < x*b-a := by rwa [e]
    linarith [mul_lt_mul_of_pos_right t nD,mul_pos pos nb]
  refine ⟨a,b,C,D,hb,by omega,?_,?_,?_,?_⟩
  · exact sub_pos.mpr ((div_lt_iff₀ nb).mpr (by linarith))
  · field_simp
    linarith
  · exact sub_pos.mpr ((lt_div_iff₀ nD).mpr (by linarith))
  · field_simp
    linarith

end Fractions

def H2 : Prop := ContinuousOn minkowskiQ (Set.Icc 0 1) ∧ MonotoneOn minkowskiQ (Set.Icc 0 1)

def H3 : Prop := ∀ x ∈ Set.Icc (0:ℝ) 1,
  minkowskiQ (1-x) = 1-minkowskiQ x ∧ minkowskiQ (x/(1+x)) = minkowskiQ x / 2

def H4 : Prop := ∃ K : ℕ, ∀ q : ℕ, K < q → ∀ t : ℝ, 0 < t → t < 1/2 →
  (∃ a : ℕ, t*q = (a:ℝ)) → 1/(q:ℝ)^2 ≤ |minkowskiQ t - t|

section Signs

set_option maxHeartbeats 1600000 in
private theorem sides (app : H1) (mono : MonotoneOn minkowskiQ (Set.Icc 0 1)) (sep : H4)
    (x : ℝ) (hx : 0 < x) (h : x < 1/2) (fx : minkowskiQ x = x)
    (l r : ℝ) (hl : 0 ≤ l) (a : l < x) (b : x < r) (hr : r ≤ 1/2) :
    (∃ u, l < u ∧ u < x ∧ minkowskiQ u < u) ∧
    (∃ v, x < v ∧ v < r ∧ v < minkowskiQ v) := by
  obtain ⟨K,s⟩ := sep
  have irr (a b : ℕ) (hb : 0 < b) (eq : x*b=(a:ℝ)) : False := by
    have ht : K < b*(K+1) := by
      have := Nat.le_mul_of_pos_left (K+1) hb
      omega
    have z := s _ ht x hx h ⟨a*(K+1),by push_cast;rw [← mul_assoc,eq]⟩
    rw [fx,sub_self,abs_zero] at z
    exact (not_lt_of_ge z) (by positivity)
  let δ := min (x-l) (r-x)
  have pos : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  obtain ⟨p,q,c,d,hq,hd,A,B,C,D⟩ := app x hx h irr (K+m)
  have bd (n : ℕ) (hn : K+m < n) : 1/(n:ℝ)^2 < δ := by
    have t : (m:ℝ) < n := by exact_mod_cast (show m < n by omega)
    have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have z : 1/δ < (n:ℝ)^2 := lt_of_lt_of_le (hm.trans t) (by nlinarith)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ pos] at z
    linarith
  let u := (p:ℝ)/q
  let v := (c:ℝ)/d
  have ur : x-u < x-l := ((B.trans (bd q hq))).trans_le (min_le_left _ _)
  have vl : v-x < r-x := ((D.trans (bd d hd))).trans_le (min_le_right _ _)
  have lu : l < u := by linarith
  have ux : u < x := sub_pos.mp A
  have xv : x < v := sub_pos.mp C
  have vr : v < r := by linarith
  have xm : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.le,by linarith⟩
  constructor
  · refine ⟨u,lu,ux,?_⟩
    have z := s q (by omega) u (by linarith) (by linarith)
      ⟨p,div_mul_cancel₀ _ (by exact_mod_cast (show q ≠ 0 by omega))⟩
    have le := mono (show u ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) xm ux.le
    change x-u < _ at B
    rcases le_abs.mp z with g|g <;> linarith
  · refine ⟨v,xv,vr,?_⟩
    have z := s d (by omega) v (by linarith) (by linarith)
      ⟨c,div_mul_cancel₀ _ (by exact_mod_cast (show d ≠ 0 by omega))⟩
    have le := mono xm (show v ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) xv.le
    change v-x < _ at D
    rcases le_abs.mp z with g|g <;> linarith

set_option maxHeartbeats 1600000 in
private theorem uniqueLeft (app : H1) (mono : MonotoneOn minkowskiQ (Set.Icc 0 1)) (sep : H4)
    {x y : ℝ} (hx : 0 < x) (hy : y < 1/2) (fx : minkowskiQ x = x)
    (fy : minkowskiQ y = y) (lt : x < y) : False := by
  obtain ⟨r,xr,ry,fr⟩ := (sides app mono sep x hx (lt.trans hy) fx 0 y
    le_rfl hx lt hy.le).2
  let S := {t : ℝ | r ≤ t ∧ t ≤ y ∧ minkowskiQ t ≤ t}
  have ne : S.Nonempty := ⟨y,ry.le,le_rfl,fy.le⟩
  have bl : BddBelow S := ⟨r,fun _ m => m.1⟩
  let z := sInf S
  have rz : r ≤ z := le_csInf ne (fun t m => m.1)
  have zy : z ≤ y := csInf_le bl (show y ∈ S from ⟨ry.le,le_rfl,fy.le⟩)
  have rm : r ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have zm : z ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have zle : minkowskiQ z ≤ z := by
    apply le_csInf ne
    intro t m
    have tm : t ∈ Set.Icc (0:ℝ) 1 := ⟨rm.1.trans m.1,m.2.1.trans (by linarith)⟩
    exact (mono zm tm (csInf_le bl m)).trans m.2.2
  have lt' : r < minkowskiQ z := fr.trans_le (mono rm zm rz)
  have fm : minkowskiQ z ∈ Set.Icc (0:ℝ) 1 := ⟨rm.1.trans lt'.le,zle.trans zm.2⟩
  have fz : minkowskiQ z = z := le_antisymm zle
    (csInf_le bl (show minkowskiQ z ∈ S from ⟨lt'.le,zle.trans zy,mono fm zm zle⟩))
  obtain ⟨u,ru,uz,fu⟩ := (sides app mono sep z (by linarith) (by linarith) fz r (1/2)
    rm.1 (lt'.trans_le zle) (by linarith) le_rfl).1
  exact uz.not_ge (csInf_le bl (show u ∈ S from ⟨ru.le,uz.le.trans zy,fu.le⟩))

end Signs

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a120221.main := by
  rintro app ⟨cont,mono⟩ laws sep
  have zero : minkowskiQ 0 = 0 := by
    have a := (laws 0 (by norm_num)).2
    norm_num at a
    linarith
  have one : minkowskiQ 1 = 1 := by simpa [zero] using (laws 0 (by norm_num)).1
  have half : minkowskiQ (1/2) = 1/2 := by
    have a := (laws 1 (by norm_num)).2
    rw [one] at a
    norm_num at a
    exact a
  have third : minkowskiQ (1/3) = 1/4 := by
    have a := (laws (1/2) (by norm_num)).2
    rw [half,show (1/2:ℝ)/(1+1/2)=1/3 by norm_num] at a
    norm_num at a
    exact a
  have quarter : minkowskiQ (1/4) = 1/8 := by
    have a := (laws (1/3) (by norm_num)).2
    rw [third,show (1/3:ℝ)/(1+1/3)=1/4 by norm_num] at a
    norm_num at a
    exact a
  have three : minkowskiQ (3/4) = 7/8 := by
    have a := (laws (1/4) (by norm_num)).1
    rw [quarter,show (1:ℝ)-1/4=3/4 by norm_num] at a
    norm_num at a
    exact a
  have seventh : minkowskiQ (3/7) = 7/16 := by
    have a := (laws (3/4) (by norm_num)).2
    rw [three,show (3/4:ℝ)/(1+3/4)=3/7 by norm_num] at a
    norm_num at a
    exact a
  have cn : ContinuousOn (fun u => minkowskiQ u-u) (Set.Icc (1/3:ℝ) (3/7)) :=
    (cont.sub continuousOn_id).mono (by
      intro z hz
      exact ⟨le_trans (by norm_num) hz.1,hz.2.trans (by norm_num)⟩)
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (by norm_num : (1/3:ℝ) ≤ 3/7) cn
    (show (0:ℝ) ∈ Set.Icc (minkowskiQ (1/3)-1/3) (minkowskiQ (3/7)-3/7) from by
      rw [third,seventh];constructor <;> norm_num)
  have fx : minkowskiQ x=x := sub_eq_zero.mp eq
  obtain ⟨a,b⟩ := hx
  have xl : 0 < x := by linarith
  have xr : x < 1/2 := by linarith
  have uniq (y : ℝ) (yl : 0 < y) (yr : y < 1/2) (fy : minkowskiQ y=y) : y=x :=
    le_antisymm (le_of_not_gt (uniqueLeft app mono sep xl yr fx fy))
      (le_of_not_gt (uniqueLeft app mono sep yl xr fy fx))
  have ref : minkowskiQ (1-x) = 1-x := by
    rw [(laws x ⟨xl.le,by linarith⟩).1,fx]
  have all : {y : ℝ | y ∈ Set.Icc 0 1 ∧ minkowskiQ y=y} =
      {0,x,1/2,1-x,1} := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_Icc,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨lo,hi⟩,fy⟩
      rcases lo.eq_or_lt with e|l
      · exact Or.inl e.symm
      rcases hi.eq_or_lt with e|h
      · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
      rcases lt_trichotomy y (1/2) with p|p|p
      · exact Or.inr (Or.inl (uniq y l p fy))
      · exact Or.inr (Or.inr (Or.inl p))
      have t : minkowskiQ (1-y)=1-y := by rw [(laws y ⟨lo,hi⟩).1,fy]
      have v := uniq (1-y) (by linarith) (by linarith) t
      exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · intro m
      rcases m with rfl|rfl|rfl|rfl|rfl
      · exact ⟨⟨le_rfl,by norm_num⟩,zero⟩
      · exact ⟨⟨xl.le,by linarith⟩,fx⟩
      · exact ⟨⟨by norm_num,by norm_num⟩,half⟩
      · exact ⟨⟨by linarith,by linarith⟩,ref⟩
      · exact ⟨⟨by norm_num,le_rfl⟩,one⟩
  rw [all,Set.ncard_insert_of_notMem (by simp;grind),
    Set.ncard_insert_of_notMem (by simp;grind),
    Set.ncard_insert_of_notMem (by simp;grind),Set.ncard_insert_of_notMem (by simp;linarith),
    Set.ncard_singleton]

end
end OMA.R_oeis_a120221_R1
