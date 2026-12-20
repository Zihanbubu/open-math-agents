import OMAReductions.R_oeis_a351617_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a351617_R1_H2_R1
open Finset OMA.S_oeis_a351617
open scoped Classical
noncomputable section

/- For z=2c only odd norm values are needed. The equation
     u^2 - (c^2-2) v^2 = m
   has no size or sign restrictions on the square roots. In the odd
   input problem we strip off the whole two-part before solving it. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n →
    ∃ w c m u v : ℕ, Odd m ∧ n = 11^w + 12*c^2 + m ∧
      u^2 + 2*v^2 = m + (c*v)^2

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Odd n → n ≠ 46187 →
    ∃ w c r m u v : ℕ, Odd m ∧ n = 11^w + 12*c^2 + 2^(r+1)*m ∧
      u^2 + 2*v^2 = m + (c*v)^2

lemma represented (n w x y z : ℕ)
    (h : 11^w+x^2+2*y^2+3*z^2+x*y*z=n) : 0 < a n := by
  have hf : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic n).prod (Set.finite_Iic n))))).subset
    rintro ⟨i,j,k,l⟩ he
    change 11^i+j^2+2*k^2+3*l^2+j*k*l=n at he
    have hi : i < 11^i := Nat.lt_pow_self (by decide)
    have hj : j ≤ j^2 := Nat.le_self_pow (by decide) j
    have hk : k ≤ k^2 := Nat.le_self_pow (by decide) k
    have hl : l ≤ l^2 := Nat.le_self_pow (by decide) l
    exact ⟨show i ≤ n by omega,show j ≤ n by omega,show k ≤ n by omega,show l ≤ n by omega⟩
  exact (Set.ncard_pos hf).mpr ⟨(w,x,y,z),h⟩

/-- Reflect in one coordinate at a time. In the region between both
    axes, positive norm forces one of these reflections to decrease
    the height. This works for the definite forms as well. -/
lemma descend (c m : ℕ) (hm : 0 < m) (u v : ℕ)
    (h : u^2 + 2*v^2 = m + 2*c*u*v) :
    ∃ x y : ℕ, x^2 + 2*y^2 + 2*c*x*y = m := by
  by_cases a : 2*c*v ≤ u
  · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le a
    refine ⟨x,v,?_⟩
    rw [hx] at h
    linarith only [h]
  by_cases b : c*u ≤ v
  · obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le b
    refine ⟨u,y,?_⟩
    rw [hy] at h
    linarith only [h]
  by_cases left : c*v < u
  · let x := 2*c*v - u
    have e : u+x=2*c*v := Nat.add_sub_of_le (by omega)
    have lt : x < u := by linarith only [e,left]
    refine descend c m hm x v ?_
    have aux := congrArg (fun t : ℕ => t*x) e
    have aux' := congrArg (fun t : ℕ => t*u) e
    linarith only [h,aux,aux']
  have right : c*u < 2*v := by
    by_contra! bad
    have hu := Nat.mul_le_mul_right u (le_of_not_gt left)
    have hv := Nat.mul_le_mul_right v bad
    linarith only [h,hu,hv,hm]
  let y := c*u - v
  have e : v+y=c*u := Nat.add_sub_of_le (by omega)
  have lt : y < v := by omega
  refine descend c m hm u y ?_
  have aux := congrArg (fun t : ℕ => t*y) e
  have aux' := congrArg (fun t : ℕ => t*v) e
  linarith only [h,aux,aux']
termination_by u+v
decreasing_by all_goals omega

lemma fromNorm (c m u v : ℕ) (hm : 0 < m)
    (h : u^2 + 2*v^2 = m + (c*v)^2) :
    ∃ x y : ℕ, x^2 + 2*y^2 + 2*c*x*y = m := by
  rcases le_total (c*v) u with a|a
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le a
    exact ⟨x,v,by linarith only [h]⟩
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le a
  apply descend c m hm x v
  have A := congrArg (fun t : ℕ => t^2) hx
  have B := congrArg (fun t : ℕ => t*x) hx
  linarith only [h,A,B]

lemma scale (c m r : ℕ) (h : ∃ x y : ℕ, x^2 + 2*y^2 + 2*c*x*y = m) :
    ∃ x y : ℕ, x^2 + 2*y^2 + 2*c*x*y = 2^r*m := by
  induction r with
  | zero => simpa
  | succ r ih =>
    obtain ⟨x,y,e⟩ := ih
    refine ⟨2*y,x,?_⟩
    rw [pow_succ' (2 : ℕ) r,mul_assoc 2 (2^r) m,← e]
    ring

theorem main : H1 → H2 → OMA.R_oeis_a351617_R1.H2 := by
  intro h1 h2 n hn
  by_cases e : n = 46187
  · subst n; exact represented 46187 0 97 2 83 (by decide)
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨w,c,m,u,v,hm,hnm,h⟩ := h1 n hn he
    obtain ⟨x,y,heq⟩ := fromNorm c m u v (by obtain ⟨r,hr⟩ := hm; omega) h
    apply represented n w x y (2*c)
    linarith only [heq,hnm]
  obtain ⟨w,c,r,m,u,v,hm,hnm,h⟩ := h2 n hn ho e
  obtain ⟨x,y,heq⟩ := scale c m (r+1) (fromNorm c m u v (by obtain ⟨s,hs⟩ := hm; omega) h)
  apply represented n w x y (2*c)
  linarith only [heq,hnm]

end
end OMA.R_oeis_a351617_R1_H2_R1
