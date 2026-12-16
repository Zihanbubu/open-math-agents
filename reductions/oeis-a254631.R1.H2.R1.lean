import OMAReductions.R_oeis_a254631_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a254631_R1_H2_R1
open Finset OMA.S_oeis_a254631
open scoped Classical
noncomputable section

/- Separate the two orientations of a Gaussian multiplier. The second
factor only needs an ordinary sum-of-two-squares criterion. -/

private def T (x : ℕ) := x*(x+1)/2

private def hit (n x : ℕ) : Prop :=
  ∃ u v : ℕ, u%3=1 ∧ (v%3=2 ∨ v=1) ∧ 3*n+2 = 3*T x + u^2 + v^2

private def dual (h : ℕ) : Prop :=
  (∃ a b : ℕ, b ≤ a ∧ h = a^2+b^2 ∧ 3 ∣ a+b) ∧
  (∃ a b : ℕ, b ≤ a ∧ h = a^2+b^2 ∧ 3 ∣ a-b)

private def sift (n x : ℕ) : Prop :=
  ∃ h m : ℕ, 4 ≤ m ∧ m%3=1 ∧ 3*n+2 = 3*T x + h*m ∧ dual h ∧
    ∀ p ∈ m.primeFactors, p%4=3 → Even (padicValNat p m)

private theorem squareMod (x : ℕ) : x^2%3 = if x%3=0 then 0 else 1 := by
  rw [sq, Nat.mul_mod]
  have := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases x%3 <;> norm_num

private theorem orient {n x u v : ℕ} (he : 3*n+2 = 3*T x + u^2 + v^2)
    (hd : 3 ∣ u+v) : hit n x := by
  have hv := squareMod v
  have hu := squareMod u
  have hu0 : u%3 ≠ 0 := by split_ifs at hu hv <;> omega
  by_cases h : u%3=1
  · exact ⟨u,v,h,Or.inl (by omega),he⟩
  · exact ⟨v,u,by omega,Or.inl (by omega),by omega⟩

private theorem multiply {n x a b c d : ℕ} (ha : b ≤ a) (hc : d ≤ c)
    (he : 3*n+2 = 3*T x + (a^2+b^2)*(c^2+d^2))
    (h1 : 3 ∣ (a+b)*c) (h2 : 3 ∣ (a-b)*d) : hit n x := by
  have hab := Nat.mul_le_mul ha hc
  apply orient (u:=a*c-b*d) (v:=a*d+b*c)
  · zify [hab] at he ⊢
    rw [he]
    ring
  · have e : a*c-b*d+(a*d+b*c) = (a+b)*c+(a-b)*d := by
      rw [Nat.sub_mul, Nat.add_mul]
      have := Nat.mul_le_mul_right d ha
      omega
    rw [e]
    exact dvd_add h1 h2

private theorem useSieve {n x : ℕ} (hn : sift n x) : hit n x := by
  obtain ⟨h,m,_,hm,he,hs,hp⟩ := hn
  obtain ⟨u,v,hu⟩ := Nat.eq_sq_add_sq_iff.mpr hp
  obtain ⟨c,d,hc,hcd⟩ : ∃ c d : ℕ, d ≤ c ∧ m = c^2+d^2 := by
    rcases le_total v u with l|l
    · exact ⟨u,v,l,hu⟩
    · exact ⟨v,u,l,by rw [hu,add_comm]⟩
  have hr : 3 ∣ c ∨ 3 ∣ d := by
    have hu := squareMod c
    have hd := squareMod d
    split_ifs at hu hd <;> omega
  rw [hcd] at he
  rcases hr with l|l
  · obtain ⟨a,b,ha,hh,hab⟩ := hs.2
    rw [hh] at he
    exact multiply ha hc he (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_left hab _)
  · obtain ⟨a,b,ha,hh,hab⟩ := hs.1
    rw [hh] at he
    exact multiply ha hc he (dvd_mul_of_dvd_left hab _) (dvd_mul_of_dvd_right l _)

private def rows (n : ℕ) :=
  ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun t =>
    T t.1 + t.2.1*(3*t.2.1+2) + t.2.2*(3*t.2.2-2) = n)

private theorem decode {n x : ℕ} (h : hit n x) :
    ∃ y z, (x,y,z) ∈ rows n := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨y,hy⟩ : ∃ y : ℕ, u=3*y+1 := ⟨u/3,by omega⟩
  obtain ⟨z,hz⟩ : ∃ z : ℕ, v^2=3*(z*(3*z-2))+1 := by
    rcases hv with h2|h1
    · let z := v/3+1
      refine ⟨z,?_⟩
      have hvz : v+1=3*z := by omega
      have h2z : 2 ≤ 3*z := by omega
      zify [h2z] at hvz ⊢
      rw [show (v : ℤ) = 3*z-1 by omega]
      ring
    · exact ⟨0,by rw [h1]; decide⟩
  have hy2 : u^2=3*(y*(3*y+2))+1 := by rw [hy];ring
  have hx : x ≤ T x := by
    unfold T
    have : 2*x ≤ x*(x+1) := by
      rcases Nat.eq_zero_or_pos x with l|l
      · simp [l]
      · nlinarith
    omega
  have hyl : y ≤ y*(3*y+2) := by nlinarith
  have hzl : z ≤ z*(3*z-2) := by
    by_cases z0 : z = 0
    · simp [z0]
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨y,z,?_⟩
  simp only [rows,mem_filter,mem_product,mem_range]
  omega

/-- Finite square-support test, allowing the zero z coordinate. -/
def H1 : Prop := ∀ n : ℕ, 35 < n → n ≤ 1000000 → n ≠ 59 →
  ∃ x y : ℕ, x < y ∧ hit n x ∧ hit n y

/-- A proper-factor sieve at two distinct triangular indices. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n →
  ∃ x y : ℕ, x < y ∧ sift n x ∧ sift n y

theorem main : H1 → H2 → OMA.R_oeis_a254631_R1.H2 := by
  intro h1 h2 n hn
  change 1 < (rows n).card
  apply one_lt_card_iff.mpr
  by_cases he : n = 59
  · subst n
    exact ⟨(2,2,4),(2,4,0),by norm_num [rows,mem_filter,mem_product,T],by norm_num [rows,mem_filter,mem_product,T],by decide⟩
  obtain ⟨x,y,hx,hp,hq⟩ : ∃ x y, x < y ∧ hit n x ∧ hit n y := by
    rcases le_or_gt n 1000000 with l|l
    · exact h1 n hn l he
    obtain ⟨x,y,hx,hp,hq⟩ := h2 n l
    exact ⟨x,y,hx,useSieve hp,useSieve hq⟩
  obtain ⟨a,b,ha⟩ := decode hp
  obtain ⟨c,d,hc⟩ := decode hq
  exact ⟨_,_,ha,hc,fun e => (ne_of_lt hx) (congrArg Prod.fst e)⟩

end
end OMA.R_oeis_a254631_R1_H2_R1

