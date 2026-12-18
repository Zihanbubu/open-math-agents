import OMAReductions.R_oeis_a343862_R2
import Mathlib

-- Credit: @Zihanbubu
/- Uses @sknowledge1's sector and divide_square from the imported R2.
The Legendre argument and size estimates adapt splitting_pair and
bounded_multiple there. The new seven forms allow removing a common
scale from the coordinates to make the perimeter odd. -/

open OMA.R_oeis_a343862_R2 OMA.S_oeis_a343862
namespace OddPerimeter

lemma forms (p : ℕ) [Fact p.Prime] :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      let A := a+b
      let B := a*b
      let D := 5*b^2+10*a^2
      A ≤ 121 ∧ B ≤ 3318 ∧ D ≤ 71230 ∧ A % 2 = 1 ∧
      ((D % 4 = 2 ∧ 2 ∣ B) ∨ (D % 8 = 5 ∧ 4 ∣ B)) ∧
      ¬ IsSquare (B^2 + A^2*D) ∧ IsSquare ((B^2+A^2*D : ℕ) : ZMod p) := by
  by_cases h0 : IsSquare ((26926130:ℕ) : ZMod p)
  · refine ⟨15,38,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel,?_⟩
    exact h0
  by_cases h1 : IsSquare ((1806826:ℕ) : ZMod p)
  · refine ⟨1,24,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel,?_⟩
    exact h1
  by_cases h2 : IsSquare ((178591034:ℕ) : ZMod p)
  · refine ⟨63,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel,?_⟩
    exact h2
  by_cases h3 : IsSquare ((11597410:ℕ) : ZMod p)
  · refine ⟨13,30,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel,?_⟩
    exact h3
  by_cases h4 : IsSquare ((146156794:ℕ) : ZMod p)
  · refine ⟨29,52,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel,?_⟩
    exact h4
  by_cases h5 : IsSquare ((13330:ℕ) : ZMod p)
  · refine ⟨5,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel,?_⟩
    exact h5
  by_cases h6 : IsSquare ((3598885:ℕ) : ZMod p)
  · refine ⟨16,15,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide +kernel,?_⟩
    exact h6
  exfalso
  have v0 := (legendreSym.eq_neg_one_iff' p).mpr h0
  have v1 := (legendreSym.eq_neg_one_iff' p).mpr h1
  have v2 := (legendreSym.eq_neg_one_iff' p).mpr h2
  have v3 := (legendreSym.eq_neg_one_iff' p).mpr h3
  have v4 := (legendreSym.eq_neg_one_iff' p).mpr h4
  have v5 := (legendreSym.eq_neg_one_iff' p).mpr h5
  have v6 := (legendreSym.eq_neg_one_iff' p).mpr h6
  have prod : (26926130:ℤ)*1806826*178591034*11597410*146156794*13330*3598885 =
      840550923253878066183800^2 := by norm_num
  have eq := congrArg (legendreSym p) prod
  simp only [pow_two, legendreSym.mul] at eq
  norm_num at v0 v1 v2 v3 v4 v5 v6
  rw [v0,v1,v2,v3,v4,v5,v6] at eq
  nlinarith [sq_nonneg (legendreSym p 840550923253878066183800)]

lemma squares (x : ℕ) :
    (x^2 % 8 = 1 ∧ x%2 = 1) ∨ (x^2 % 4 = 0 ∧ x%2 = 0) := by
  rw [pow_two, Nat.mul_mod, Nat.mul_mod x x 4]
  have r := Nat.mod_lt x (by decide : 0 < 8)
  have e : x % 4 = (x%8)%4 := by omega
  rw [e]
  interval_cases h : x%8 <;> norm_num <;> omega

/-- Remove a scale from V and Buv leaving V odd. Common factors of two
in the parameters contribute four to both coordinates. -/
lemma scale (D B : ℕ) (par : (D % 4 = 2 ∧ 2 ∣ B) ∨ (D % 8 = 5 ∧ 4 ∣ B))
    (v u V : ℕ) (hv : 0 < v) (eq : V + D*v^2 = u^2) :
    ∃ g w t : ℕ, 0 < g ∧ w % 2 = 1 ∧ V = g*w ∧ B*u*v = g*t := by
  induction v using Nat.strong_induction_on generalizing u V with
  | h v ih =>
    by_cases odd : V%2 = 1
    · exact ⟨1,V,B*u*v,by decide,odd,by simp,by simp⟩
    rcases squares v with ⟨vo,_⟩|⟨ve,ev⟩
    · rcases par with ⟨d,db⟩|⟨d,db⟩
      · have e : D*v^2 % 4 = 2 := by
          rw [Nat.mul_mod, d, show v^2%4 = 1 by omega]
        have ue : u^2 % 4 = 0 := by rcases squares u with h|h <;> omega
        exact ⟨2,V/2,B/2*u*v,by decide,by omega,by omega,by
          rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' db]⟩
      · have e : D*v^2 % 8 = 5 := by rw [Nat.mul_mod,d,vo]
        have ue : u^2 % 8 = 1 := by rcases squares u with h|h <;> omega
        exact ⟨4,V/4,B/4*u*v,by decide,by omega,by omega,by
          rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' db]⟩
    · have e : D*v^2 % 4 = 0 := by rw [Nat.mul_mod, ve]; simp
      have eu : u%2 = 0 ∧ u^2%4 = 0 := by rcases squares u with h|h <;> omega
      have ev' : v = 2*(v/2) := by omega
      have eu' : u = 2*(u/2) := by omega
      have eV : V = 4*(V/4) := by omega
      have small : V/4 + D*(v/2)^2 = (u/2)^2 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
        calc
          _ = V + D*v^2 := by
            conv_rhs => rw [eV, ev']
            ring
          _ = u^2 := eq
          _ = _ := by
            conv_lhs => rw [eu']
            ring
      obtain ⟨g,w,t,hg,hw,hV,hB⟩ := ih (v/2) (by omega) (u/2) (V/4) (by omega) small
      refine ⟨4*g,w,t,by omega,hw,?_,?_⟩
      · rw [eV, hV, mul_assoc]
      · calc
          B*u*v = 4*(B*(u/2)*(v/2)) := by
            conv_lhs => rw [eu', ev']
            ring
          _ = _ := by rw [hB, mul_assoc]

/-- This only uses the size and primality of p. -/
lemma odd_multiple (p : ℕ) (hp : p.Prime) (large : 10^24 < p) :
    ∃ j X Y Z : ℕ, j%2=1 ∧ j≤10^26 ∧ ¬p ∣ Z ∧ P (p*j) X Y Z := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,ha,hb,ab,hB,hD,hodd,par,hn,hs⟩ := forms p
  let A := a+b
  let B := a*b
  let D := 5*b^2+10*a^2
  have hA : 0<A ∧ A≤121 := by dsimp [A]; omega
  change A ≤ 121 at ab
  change A%2 = 1 at hodd
  change B ≤ 3318 at hB
  change D ≤ 71230 at hD
  obtain ⟨u,v,hv,lo,hi,lt,vsq,zero⟩ := sector p A B D (by omega) hA hB hD hn hs
  have gap : D*v^2 < u^2 := by
    have le := Nat.mul_le_mul_right (v^2) hD
    have sq := Nat.pow_le_pow_left lo 2
    nlinarith only [le,sq,show 0<v^2 by positivity]
  let V := u^2-D*v^2
  have eqV : V+D*v^2=u^2 := Nat.sub_add_cancel gap.le
  have hV : 0<V := Nat.sub_pos_of_lt gap
  let z := 2*B*u*v
  let N := A*V+z
  have pN : p ∣ N := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp only [N,V,z]
    push_cast [Nat.cast_sub gap.le]
    exact zero
  have hBpos : 0<B := Nat.mul_pos ha hb
  have hu : 0<u := by omega
  have hz : 0<z := by dsimp [z]; positivity
  have pos : 0<N := by dsimp [N]; omega
  have hpk : ¬p ∣ z := by
    dsimp only [z]
    intro dd
    rcases hp.dvd_mul.mp dd with dd | dd
    · rcases hp.dvd_mul.mp dd with dd | dd
      · have := Nat.le_of_dvd (show 0<2*B by positivity) dd; omega
      · have := Nat.le_of_dvd hu dd; omega
    · have := Nat.le_of_dvd hv dd; omega
  have Nbound : N ≤ 10^26*p := by
    calc
      N ≤ 121*((301*v)^2)+2*3318*(301*v)*v := by
        dsimp only [N,z]
        gcongr
        · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hi 2)
      _ ≤ _ := by nlinarith only [vsq,show 0≤p by omega]

  obtain ⟨g,w,t,hg,wo,eV,et⟩ := scale D B par v u V hv eqV
  have ez : z = g*(2*t) := by
    dsimp only [z]
    rw [show 2*B*u*v = 2*(B*u*v) by ring, et]
    ring
  have ng : ¬ p ∣ g := fun h => hpk (ez ▸ dvd_mul_of_dvd_left h _)
  have nz : ¬ p ∣ 2*t := fun h => hpk (ez ▸ dvd_mul_of_dvd_right h _)
  have en : N = g*(A*w+2*t) := by
    change A*V+z = _
    rw [eV,ez]
    ring
  rw [en] at pN
  obtain ⟨j,hj⟩ := (hp.dvd_mul.mp pN).resolve_left ng
  have jo : j%2 = 1 := by
    have odd : (A*w + 2*t)%2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hodd, wo, Nat.mul_mod 2]
      simp
    rw [hj, Nat.mul_mod, show p%2 = 1 by
      obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
      omega] at odd
    omega
  have bound : j ≤ 10^26 := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [←hj, mul_comm p]
    exact (Nat.le_mul_of_pos_left _ hg).trans (en ▸ Nbound)
  have wp : 0 < w := by omega
  have tp : 0 < 2*t := Nat.pos_of_mul_pos_left (ez ▸ hz)
  refine ⟨j,a*w,b*w,2*t,jo,bound,nz,Nat.mul_pos ha wp,Nat.mul_pos hb wp,tp,?_,?_⟩
  · apply divide_square hg (t := B*V*(u^2+D*v^2))
    rw [show g*(a*w) = a*V by rw [eV]; ring,
        show g*(b*w) = b*V by rw [eV]; ring, ←ez]
    dsimp only [z,B,D] at *
    have diff : V^2 + 4*((5*b^2+10*a^2)*v^2)*u^2 =
        (u^2+(5*b^2+10*a^2)*v^2)^2 := by rw [←eqV]; ring
    linear_combination (a*b*V)^2 * diff
  · rw [←hj]; dsimp [A]; ring

end OddPerimeter

theorem OMA.solution : OMA.R_oeis_a343862_R2.H1 := by
  intro p _ _ _ _ hp large _ _ _ _ _ _
  exact OddPerimeter.odd_multiple p hp large

