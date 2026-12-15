import OMAReductions.R_OeisA255916_conjecture_3_R1

-- Credit: @Zihanbubu
/-!
OEIS A255916. For the first two rows it suffices to make a negative
determinant residue a square modulo one residual (after removing a square).
We prove the binary norm implication by integral reduction of the
leading coefficient. Both signs of a triangular index are accounted for.
-/
namespace OMA.R_OeisA255916_conjecture_3_R1_H1_R1
open OeisA255916

theorem descend (A B C : ℤ) (ha : 0 < A)
    (hd : 0 < A*C-B^2) (hu : A*C-B^2 ≤ 6) :
    ∃ x y : ℤ, 0 < A*x^2+2*B*x*y+C*y^2 ∧ A*x^2+2*B*x*y+C*y^2 ≤ 2 := by
  induction h : A.toNat using Nat.strong_induction_on generalizing A B C with
  | h n ih =>
    by_cases small : A ≤ 2
    · exact ⟨1,0,by simpa,by simpa⟩
    let k := (2*B+A)/(2*A)
    let R := B-k*A
    let D := A*k^2-2*B*k+C
    have det : A*D-R^2 = A*C-B^2 := by dsimp [D,R]; ring
    have e : 2*B+A = (2*B+A)%(2*A)+2*A*k := (Int.emod_add_mul_ediv _ _).symm
    have l := Int.emod_nonneg (2*B+A) (show 2*A ≠ 0 by omega)
    have u := Int.emod_lt_of_pos (2*B+A) (show 0 < 2*A by omega)
    have low : 0 ≤ A+2*R := by dsimp [R]; linarith
    have high : 0 ≤ A-2*R := by dsimp [R]; linarith
    have dp : 0 < D := by
      by_contra! h0
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h0]
    have lt : D < A := by
      by_contra! h0
      nlinarith [mul_nonneg low high, mul_le_mul_of_nonneg_left h0 ha.le,
        show 3 ≤ A by omega]
    obtain ⟨x,y,hx,hy⟩ := ih D.toNat (by omega) D R A dp
      (by rw [mul_comm D,det];exact hd) (by rw [mul_comm D,det];exact hu) rfl
    refine ⟨y-k*x,x,?_⟩
    rw [show A*(y-k*x)^2+2*B*(y-k*x)*x+C*x^2 = D*x^2+2*R*x*y+A*y^2 by
      dsimp [D,R];ring]
    exact ⟨hx,hy⟩

theorem mod3 (x : ℤ) : x^2%3=0 ∨ x^2%3=1 := by
  rw [pow_two,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (3:ℤ) ≠ 0)
  have k := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 3)
  interval_cases x%3 <;> decide

theorem normRep (N d : ℤ) (hp : 0 < N) (h : N%3=1) (hd : d=3 ∨ d=6)
    (cert : ∃ s q t : ℤ, 0 < q ∧ N=s^2*q ∧ q ∣ t^2+d) :
    ∃ u v : ℤ, u^2+d*v^2=N := by
  obtain ⟨s,q,t,hq,r,c,hc⟩ := cert
  obtain ⟨x,y,lo,hi⟩ := descend q t c hq (by omega) (by omega)
  let u := s*(q*x+t*y)
  let v := s*y
  have en : u^2+d*v^2=N*(q*x^2+2*t*x*y+c*y^2) := by
    dsimp [u,v]
    rw [r]
    linear_combination s^2*y^2*hc
  refine ⟨u,v,?_⟩
  rcases show q*x^2+2*t*x*y+c*y^2=1 ∨ q*x^2+2*t*x*y+c*y^2=2 by omega with e|e
  · simpa [e] using en
  rw [e] at en
  have := mod3 u
  rcases hd with rfl|rfl <;> omega

theorem sign6 (u : ℤ) (h : u^2%6=1) : ∃ z : ℤ, (6*z-1)^2=u^2 := by
  rw [pow_two, Int.mul_emod] at h
  have ok : u%6=1 ∨ u%6=5 := by
    have l := Int.emod_nonneg u (by decide : (6:ℤ) ≠ 0)
    have k := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 6)
    interval_cases u%6 <;> norm_num at *
  rcases ok with f|f
  · exact ⟨(1-u)/6,by rw [show 6*((1-u)/6)-1 = -u by omega];ring⟩
  · exact ⟨(u+1)/6,by rw [show 6*((u+1)/6)-1 = u by omega]⟩

theorem parity (u : ℤ) : u^2%2=u%2 := by
  rw [pow_two,Int.mul_emod]
  have l := Int.emod_nonneg u (by decide : (2:ℤ) ≠ 0)
  have k := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 2)
  interval_cases u%2 <;> decide

theorem pentEq (z : ℤ) : 24*(Nat.generalizedPolygonalNumber 5 z : ℤ)+1=(6*z-1)^2 := by
  unfold Nat.generalizedPolygonalNumber
  rw [if_pos (by decide)]
  norm_num
  have hp : 0 ≤ 3*z^2-z := by
    rcases le_or_gt z 0 with h|h
    · nlinarith
    · nlinarith [show 1 ≤ z by omega]
  have e := parity z
  have hh : 2*((3*z^2-z)/2) = 3*z^2-z := by omega
  rw [max_eq_left (by omega)]
  linarith

theorem natForm (j x : ℕ) :
    2*(Nat.polygonalNumber j x : ℤ) = ((j-2 : ℕ) : ℤ)*x*((x:ℤ)-1)+2*x := by
  cases x with
  | zero => simp
  | succ x =>
    unfold Nat.polygonalNumber
    rw [Nat.succ_sub_one]
    have h : 2 ∣ (j-2)*(x+1)*x := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (by
        rcases Nat.even_or_odd x with h|h
        · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _
        · exact dvd_mul_of_dvd_left (by obtain ⟨k,hk⟩ := h; exact ⟨k+1,by omega⟩) _) _
    have eq := Nat.mul_div_cancel' h
    have eq' : 2*((((j-2)*(x+1)*x)/2 : ℕ):ℤ) = (((j-2)*(x+1)*x:ℕ):ℤ) := by exact_mod_cast eq
    push_cast at eq' ⊢
    linarith

theorem row3 (r : ℕ) (h : ∃ u v : ℤ, u^2+3*v^2=6*r+1) :
    ∃ z : ℤ, ∃ x : ℕ, Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber 3 x=r := by
  obtain ⟨u,v,h⟩ := h
  have e : (u+3*v)^2+3*(u-v)^2=24*r+4 := by linarith
  have odd : (u-v)%2=1 := by have par := parity u; have := parity v; omega
  have e2 : (u-v)^2%2=1 := by rw [parity,odd]
  obtain ⟨z,hz⟩ := sign6 (u+3*v) (by omega)
  obtain ⟨x,hx⟩ : ∃ x : ℕ, (2*(x:ℤ)+1)^2=(u-v)^2 := by
    by_cases p : u-v ≥ 0
    · exact ⟨((u-v)/2).toNat,by rw [show 2*(((u-v)/2).toNat:ℤ)+1 = u-v by omega]⟩
    · exact ⟨((v-u)/2).toNat,by rw [show 2*(((v-u)/2).toNat:ℤ)+1 = -(u-v) by omega];ring⟩
  refine ⟨z,x,?_⟩
  have f := natForm 3 x
  norm_num at f
  have g := pentEq z
  zify
  linarith

theorem row4 (r : ℕ) (h : ∃ u v : ℤ, u^2+6*v^2=24*r+1) :
    ∃ z : ℤ, ∃ x : ℕ, Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber 4 x=r := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨z,hz⟩ := sign6 u (by omega)
  have p : u^2%4=0 ∨ u^2%4=1 := by
    rw [pow_two,Int.mul_emod]
    have a := Int.emod_nonneg u (by decide : (4:ℤ) ≠ 0)
    have b := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 4)
    interval_cases u%4 <;> decide
  have ev : v%2=0 := by have := parity v;omega
  let x := (v/2).natAbs
  have e : (2*(x:ℤ))^2=v^2 := by
    dsimp [x]
    rw [mul_pow,Int.natCast_natAbs, sq_abs, ← mul_pow,show 2*(v/2)=v by omega]
  refine ⟨z,x,?_⟩
  have f := natForm 4 x
  norm_num at f
  have g := pentEq z
  zify
  linarith


def H1 : Prop :=
  ∀ p ∈ sunPolygonalPairsSet2, p.1 ≤ 4 → ∀ n : ℕ,
    ∃ y r : ℕ, n = r + Nat.polygonalNumber p.2 y ∧
      ∃ s q t : ℤ, 0 < q ∧
        (if p.1=3 then 6 else 24)*(r:ℤ)+1=s^2*q ∧
        q ∣ t^2+(if p.1=3 then 3 else 6)

def H2 : Prop :=
  ∀ p ∈ sunPolygonalPairsSet2, 5 ≤ p.1 → ∀ n : ℕ,
    ∃ x y : ℕ, ∃ w : ℤ,
      24*(n:ℤ)+1=w^2+24*((Nat.polygonalNumber p.1 x:ℤ)+Nat.polygonalNumber p.2 y)

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_3_R1.H1 := by
  intro h b p hp n
  have h3 : 3 ≤ p.1 := by
    have hall : ∀ v ∈ sunPolygonalPairsSet2, 3 ≤ v.1 := by decide +kernel
    exact hall p hp
  by_cases low : p.1 ≤ 4
  · obtain ⟨y,r,hr,hcert⟩ := h p hp low n
    have hrep : ∃ z : ℤ, ∃ x : ℕ,
        Nat.generalizedPolygonalNumber 5 z + Nat.polygonalNumber p.1 x=r := by
      rcases show p.1=3 ∨ p.1=4 by omega with hj|hj
      · simp only [hj,if_true] at hcert ⊢
        exact row3 r (normRep _ 3 (by omega) (by omega) (Or.inl rfl) hcert)
      · simp only [hj,if_neg (by decide : ¬(4:ℕ)=3)] at hcert ⊢
        exact row4 r (normRep _ 6 (by omega) (by omega) (Or.inr rfl) hcert)
    obtain ⟨z,x,hx⟩ := hrep
    exact ⟨z,x,y,by rw [hx,hr]⟩
  obtain ⟨x,y,w,hw⟩ := b p hp (by omega) n
  obtain ⟨z,hz⟩ := sign6 w (by omega)
  have hG := pentEq z
  exact ⟨z,x,y,by omega⟩

end OMA.R_OeisA255916_conjecture_3_R1_H1_R1
