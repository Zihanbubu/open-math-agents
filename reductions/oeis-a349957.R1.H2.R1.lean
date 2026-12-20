import OMAReductions.R_oeis_a349957_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a349957_R1_H2_R1
open Finset OMA.S_oeis_a349957
open scoped Classical
noncomputable section

/- Separate the sieve along the quartic shifts from a general
   local-to-global congruence lemma. The latter is only needed
   on the squarefree kernel, with no prime power lifting. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ∉ [11823,19192,19798,24699,30359,32517,46630,65147,119838,236105] →
    ∃ x M : ℕ, 60*n = 60*x^4 + 11 + M ∧
      ∀ p ∈ M.primeFactors, Odd (padicValNat p M) → ∃ r : ZMod p, r^2+15=0

def H2 : Prop :=
  ∀ M : ℕ, 0 < M →
    (∀ p ∈ M.primeFactors, Odd (padicValNat p M) → ∃ r : ZMod p, r^2+15=0) →
    ∃ d m : ℕ, M=d^2*m ∧ ∃ r : ZMod m, r^2+15=0

lemma represented (n x y z w : ℕ) (hw : w=0 ∨ w=1)
    (h : 60*n=60*x^4+60*y^2+z^2+11*16^w) : 0 < a n := by
  have hf : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic (60*n)).prod (Set.finite_Iic 1))))).subset
    rintro ⟨i,j,k,l⟩ ⟨hw',hd,he⟩
    change i^4+j^2+(k^2+11*16^l)/60=n at he
    change 60 ∣ k^2+11*16^l at hd
    change l=0 ∨ l=1 at hw'
    have hi : i ≤ i^4 := Nat.le_self_pow (by decide) i
    have hj : j ≤ j^2 := Nat.le_self_pow (by decide) j
    have hk : k ≤ k^2 := Nat.le_self_pow (by decide) k
    have := Nat.mul_div_cancel' hd
    exact ⟨show i ≤ n by omega,show j ≤ n by omega,show k ≤ 60*n by omega,show l ≤ 1 by omega⟩
  refine (Set.ncard_pos hf).mpr ⟨(x,y,z,w),hw,?_⟩
  change 60 ∣ z^2+11*16^w ∧ x^4+y^2+(z^2+11*16^w)/60=n
  constructor <;> omega

lemma delta (m i j : ℕ) :
    (((i:ℤ)-j).natAbs : ZMod m)^2 = ((i:ZMod m)-j)^2 := by
  rcases le_total i j with h|h
  · have e : ((i:ℤ)-j).natAbs = j-i := by omega
    rw [e,Nat.cast_sub h]
    ring
  · have e : ((i:ℤ)-j).natAbs = i-j := by omega
    rw [e,Nat.cast_sub h]

lemma small (m : ℕ) (hm : 0 < m) (r : ZMod m) (hr : r^2+15=0) :
    ∃ u v k : ℕ, 0 < k ∧ k < 8 ∧ u^2+15*v^2=k*m := by
  let A := Nat.sqrt (4*m)
  let B := Nat.sqrt (m/4)
  have ha : A^2 ≤ 4*m := Nat.sqrt_le' _
  have hb : B^2 ≤ m/4 := Nat.sqrt_le' _
  have ha' : 4*m < (A+1)^2 := Nat.lt_succ_sqrt' _
  have hb' : m/4 < (B+1)^2 := Nat.lt_succ_sqrt' _
  have big : m < (A+1)*(B+1) := by
    have h : m < 4*(B+1)^2 := by omega
    have g := Nat.mul_lt_mul_of_lt_of_lt ha' h
    by_contra! e
    have t := Nat.pow_le_pow_left e 2
    linarith only [g,t]
  let : NeZero m := ⟨hm.ne'⟩
  let f : Fin (A+1) × Fin (B+1) → ZMod m := fun p =>
    (p.1.val:ZMod m)-r*p.2.val
  obtain ⟨p,q,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card]; exact big)
  let u := ((p.1.val:ℤ)-q.1.val).natAbs
  let v := ((p.2.val:ℤ)-q.2.val).natAbs
  have hu : u ≤ A := by unfold u; have := p.1.isLt; have := q.1.isLt; omega
  have hv : v ≤ B := by unfold v; have := p.2.isLt; have := q.2.isLt; omega
  have hp : 0 < u^2+15*v^2 := by
    by_cases h : u=0
    · have hv' : v ≠ 0 := by
        intro e
        apply ne
        unfold u at h
        unfold v at e
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      positivity
    positivity
  have hl : u^2+15*v^2 < 8*m := by
    have uu := (Nat.pow_le_pow_left hu 2).trans ha
    have vv := (Nat.pow_le_pow_left hv 2).trans hb
    omega
  have hd : m ∣ u^2+15*v^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold u v
    push_cast
    rw [delta,delta]
    have he : (p.1.val:ZMod m)-q.1.val = r*((p.2.val:ZMod m)-q.2.val) := by
      unfold f at eq
      linear_combination eq
    rw [he,mul_pow,← add_mul,hr,zero_mul]
  obtain ⟨k,he⟩ := hd
  rw [he,mul_comm m k] at hp hl
  exact ⟨u,v,k,Nat.pos_of_mul_pos_right hp,lt_of_not_ge (fun h =>
    (not_le_of_gt hl) (Nat.mul_le_mul_right m h)),he.trans (Nat.mul_comm m k)⟩

lemma mod3 (x : ℕ) : x^2%3 = 0 ∨ x^2%3 = 1 := by
  rw [Nat.pow_mod]
  have : x%3<3 := Nat.mod_lt _ (by decide)
  interval_cases x%3 <;> decide

lemma mod5 (x : ℕ) : x^2%5 = 0 ∨ x^2%5 = 1 ∨ x^2%5 = 4 := by
  rw [Nat.pow_mod]
  have : x%5<5 := Nat.mod_lt _ (by decide)
  interval_cases x%5 <;> decide

lemma mod8 (x : ℕ) : (x%2=0 ∧ (x^2%8=0 ∨ x^2%8=4)) ∨ (x%2=1 ∧ x^2%8=1) := by
  have h : x%2=x%8%2 := (Nat.mod_mod_of_dvd x (show 2 ∣ 8 by decide)).symm
  rw [h,Nat.pow_mod x 2 8]
  have : x%8<8 := Nat.mod_lt _ (by decide)
  interval_cases x%8 <;> decide

lemma cleanup (M X Y k : ℕ) (hM : M%60=49)
    (lo : 0 < k) (hi : k < 8) (e : X^2+15*Y^2=k*M) :
    ∃ z y : ℕ, M=z^2+60*y^2 := by
  have a := mod3 X
  have b := mod5 X
  have hx := mod8 X
  have hy := mod8 Y
  have cases : k=1 ∨ k=4 := by
    interval_cases k <;> omega
  have H : ∃ u v : ℕ, M=u^2+15*v^2 := by
    rcases cases with rfl|rfl
    · exact ⟨X,Y,by omega⟩
    obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero (show X%2=0 by omega)
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero (show Y%2=0 by omega)
    rw [hu,hv] at e
    exact ⟨u,v,by linarith only [e]⟩
  obtain ⟨u,v,h⟩ := H
  have hu := mod8 u
  have hv := mod8 v
  obtain ⟨y,hy'⟩ := Nat.dvd_of_mod_eq_zero (show v%2=0 by omega)
  rw [hy'] at h
  exact ⟨u,y,by linarith only [h]⟩

theorem main : H1 → H2 → OMA.R_oeis_a349957_R1.H2 := by
  intro h1 h2 n hn
  by_cases e : n ∈ [11823,19192,19798,24699,30359,32517,46630,65147,119838,236105]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact represented 11823 0 2 842 1 (by decide) (by decide)
    · exact represented 19192 0 6 1072 1 (by decide) (by decide)
    · exact represented 19798 1 137 248 1 (by decide) (by decide)
    · exact represented 24699 0 72 1082 1 (by decide) (by decide)
    · exact represented 30359 0 142 782 1 (by decide) (by decide)
    · exact represented 32517 2 113 1088 1 (by decide) (by decide)
    · exact represented 46630 7 57 1568 1 (by decide) (by decide)
    · exact represented 65147 4 200 1222 1 (by decide) (by decide)
    · exact represented 119838 1 29 2672 1 (by decide) (by decide)
    · exact represented 236105 4 235 3292 1 (by decide) (by decide)
  obtain ⟨x,M,he,hp⟩ := h1 n hn e
  have hM : M%60=49 := by omega
  obtain ⟨d,m,hd,r,hr⟩ := h2 M (by omega) hp
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by rw [← hd]; omega : 0 < d^2*m)
  obtain ⟨u,v,k,hk,hl,h⟩ := small m hm r hr
  obtain ⟨z,y,hzy⟩ := cleanup M (d*u) (d*v) k hM hk hl (by
    rw [hd]
    linear_combination d^2*h)
  apply represented n x y z 0 (by decide)
  simp only [pow_zero,mul_one]
  omega

end
end OMA.R_oeis_a349957_R1_H2_R1
