import OMAReductions.R_oeis_a254661_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a254661_R1_H1_R1
open Finset OMA.S_oeis_a254661
open scoped Classical
noncomputable section

/- A multiplicative sector test for the positive branch of Sun's problem.
   The final change of variables uses the identity from @jmillertasirio's
   oeis-a254661.R3 (plus_form). The central factor and the congruence
   criterion below are used without a squarefreeness restriction. -/
private lemma counted {n : ℕ} (h : ∃ x y z : ℕ,
    x*(x+1)/2 + (2*y)^2 + z*(3*z+1)/2 = n) : 0 < a n := by
  obtain ⟨x,y,z,e⟩ := h
  have lower (w : ℕ) : 2*w ≤ w*(w+1) ∧ 2*w ≤ w*(3*w+1) ∧ w ≤ (2*w)^2 := by
    cases w <;> constructor <;> first | nlinarith | constructor <;> nlinarith
  have lx := lower x
  have ly := lower y
  have lz := lower z
  unfold a
  apply card_pos.mpr
  refine ⟨(x,y,z),mem_filter.mpr ⟨?_,e⟩⟩
  simp only [mem_product,mem_range]
  omega

private lemma direct {n : ℕ} (h : n ∈ ({0,2,3,4,9,13,14,18,21,25,34,53,55,63,69,118,161,175,223,230,245,249,300,403,545} : Finset ℕ)) : 0 < a n := by
  apply counted
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,0,by decide⟩
  · exact ⟨0,0,1,by decide⟩
  · exact ⟨1,0,1,by decide⟩
  · exact ⟨0,1,0,by decide⟩
  · exact ⟨2,1,1,by decide⟩
  · exact ⟨3,0,2,by decide⟩
  · exact ⟨2,1,2,by decide⟩
  · exact ⟨0,2,1,by decide⟩
  · exact ⟨2,2,1,by decide⟩
  · exact ⟨3,1,3,by decide⟩
  · exact ⟨2,2,3,by decide⟩
  · exact ⟨4,3,2,by decide⟩
  · exact ⟨5,0,5,by decide⟩
  · exact ⟨1,3,4,by decide⟩
  · exact ⟨2,4,1,by decide⟩
  · exact ⟨2,5,3,by decide⟩
  · exact ⟨3,0,10,by decide⟩
  · exact ⟨9,1,9,by decide⟩
  · exact ⟨0,3,11,by decide⟩
  · exact ⟨11,4,8,by decide⟩
  · exact ⟨1,6,8,by decide⟩
  · exact ⟨7,6,7,by decide⟩
  · exact ⟨1,6,10,by decide⟩
  · exact ⟨1,10,1,by decide⟩
  · exact ⟨2,5,17,by decide⟩

private lemma orient {n : ℕ} (x y z : ℤ)
    (h : x^2 + 3*y^2 + 24*z^2 = 6*(n:ℤ)+1)
    (hp : 0 < x+3*y) (hr : x%3=1) : 0 < a n := by
  have parity (w : ℤ) : w^2%2=w%2 := by
    rw [sq,Int.mul_emod]
    rcases (show w%2=0 ∨ w%2=1 by omega) with e|e <;> rw [e] <;> decide
  have hx := parity x
  have hy := parity y
  have hz : x%2 ≠ y%2 := by omega
  let t := (x-y).natAbs/2
  let k := ((x+3*y-1)/6).toNat
  have hk : x+3*y = 6*(k:ℤ)+1 := by unfold k;omega
  have ht : |x-y| = 2*(t:ℤ)+1 := by unfold t;rw [← Int.natCast_natAbs];omega
  have e : (6*(k:ℤ)+1)^2 + 3*(2*(t:ℤ)+1)^2 + 24*(2*(z.natAbs:ℤ))^2 = 24*(n:ℤ)+4 := by
    rw [← hk,← ht,Int.natCast_natAbs,sq_abs,mul_pow,sq_abs]
    linear_combination 4*h
  have eq : (t:ℤ)*(t+1)+2*(2*(z.natAbs:ℤ))^2+(k:ℤ)*(3*k+1)=2*n := by linarith
  have en : t*(t+1)+2*(2*z.natAbs)^2+k*(3*k+1)=2*n := by exact_mod_cast eq
  have even : t*(t+1)%2=0 := by
    rw [Nat.mul_mod]
    rcases (show t%2=0 ∨ t%2=1 by omega) with u|u <;> rw [u] <;> omega
  exact counted ⟨t,z.natAbs,k,by omega⟩

def H1 : Prop :=
  ∀ c : ℕ, c%6=1 → (∃ r : ℤ, (c:ℤ) ∣ r^2+r+1) → ∃ u v : ℕ, c=u^2+3*v^2

def H2 : Prop :=
  ∀ n : ℕ, n ∉ ({0,2,3,4,9,13,14,18,21,25,34,53,55,63,69,118,161,175,223,230,245,249,300,403,545} : Finset ℕ) →
    ∃ b d c s z : ℕ, b < d ∧ d < 3*b ∧ c%6=1 ∧
      (∃ r : ℤ, (c:ℤ) ∣ r^2+r+1) ∧
      6*n+1 = (d^2+3*b^2)*c*s^2 + 24*z^2

theorem main : H1 → H2 → OMA.R_oeis_a254661_R1.H1 := by
  intro h1 h2 n
  by_cases hn : n ∈ ({0,2,3,4,9,13,14,18,21,25,34,53,55,63,69,118,161,175,223,230,245,249,300,403,545} : Finset ℕ)
  · exact direct hn
  obtain ⟨b,d,c,s,z,hb,hd,hc,hr,he⟩ := h2 n hn
  obtain ⟨u,v,hu⟩ := h1 c hc hr
  have hs : 0 < s := by
    by_contra! e
    rw [show s=0 by omega] at he
    simp at he
    omega
  have huv : 0 < u := by
    by_contra! e
    rw [show u=0 by omega] at hu
    simp at hu
    omega
  let X : ℤ := (d:ℤ)*u-3*b*v
  let Y : ℤ := (b:ℤ)*u+d*v
  have hd' : (d:ℤ) < 3*b := by exact_mod_cast hd
  have hb' : (b:ℤ) < d := by exact_mod_cast hb
  have hu' : (0:ℤ) < u := by exact_mod_cast huv
  have ha : 0 < X+3*Y := by
    unfold X Y
    nlinarith [mul_nonneg (sub_nonneg.mpr hb'.le) (Int.natCast_nonneg v),
      mul_pos (by omega : (0:ℤ) < d) hu']
  have ha' : 0 < -X+3*Y := by
    unfold X Y
    nlinarith [mul_pos (sub_pos.mpr hd') hu',mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg v)]
  have hn' : ((s:ℤ)*X)^2 + 3*((s:ℤ)*Y)^2+24*(z:ℤ)^2 = 6*(n:ℤ)+1 := by
    rw [hu] at he
    have tmp : 6*(n:ℤ)+1 = ((d:ℤ)^2+3*(b:ℤ)^2)*((u:ℤ)^2+3*(v:ℤ)^2)*(s:ℤ)^2+24*(z:ℤ)^2 := by
      exact_mod_cast he
    rw [tmp]
    unfold X Y
    ring
  have hne : (s*X)%3 ≠ 0 := by
    have h : ((s:ℤ)*X)^2%3=1 := by omega
    intro h0
    rw [sq,Int.mul_emod,h0] at h
    norm_num at h
  have hs' : (0:ℤ) < s := by exact_mod_cast hs
  by_cases h : (s*X)%3=1
  · exact orient (s*X) (s*Y) z hn' (by linarith [mul_pos hs' ha]) h
  · apply orient (-(s*X)) (s*Y) z
    · rw [neg_sq];exact hn'
    · linarith [mul_pos hs' ha']
    · omega

end
end OMA.R_oeis_a254661_R1_H1_R1

