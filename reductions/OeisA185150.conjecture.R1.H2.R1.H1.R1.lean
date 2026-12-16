import OMAReductions.R_OeisA185150_conjecture_R1_H2_R1
import Mathlib

/-! A short-interval reduction for the counting step of @Alewawa.
For each fixed exponent at least two, there is room for at most
one power. This lets us work with the von Mangoldt sum. The short
divisors are replaced by full periods with the rounding loss proved
here. The remaining sum is indexed by complementary factors, using
the same truncated divisor identity as in my reduction of the
prime-power step for OeisA232194.conjecture_5. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA185150_conjecture_R1_H2_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open ArithmeticFunction

private def J (n : ℕ) := Ioo (n^2) ((n+1)^2)
private def limit (n : ℕ) := Nat.log 2 ((n+1)^2)
private def slice (n k : ℕ) := (J n).filter (fun v => ∃ p : ℕ, v = p^(k+2))

private theorem gap {n p q r : ℕ} (hp : p^(r+2) ∈ J n) (hq : q^(r+2) ∈ J n)
    (lt : p < q) : False := by
  have lo := (mem_Ioo.mp hp).1
  have hi := (mem_Ioo.mp hq).2
  rw [pow_add] at lo hi
  have pp : 0 < p := by
    by_contra! he
    simp [show p=0 by omega] at lo
  have one := Nat.one_le_pow r p pp
  have sq : n < p^r*p := by
    have h : n^2 < (p^r*p)^2 := by
      rw [mul_pow]
      exact lo.trans_le (Nat.mul_le_mul_right _ (by nlinarith : p^r ≤ (p^r)^2))
    by_contra! no
    exact (not_le_of_gt h) (Nat.pow_le_pow_left no 2)
  have h := (Nat.mul_le_mul (Nat.pow_le_pow_left lt.le r)
    (Nat.pow_le_pow_left (show p+1 ≤ q from lt) 2)).trans_lt hi
  nlinarith

private theorem sparse (n k : ℕ) : (slice n k).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ia,p,rfl⟩ := mem_filter.mp ha
  obtain ⟨ib,q,rfl⟩ := mem_filter.mp hb
  rcases lt_trichotomy p q with h|h|h
  · exact (gap ia ib h).elim
  · rw [h]
  · exact (gap ib ia h).elim

private theorem powers (n : ℕ) :
    ((J n).filter IsPrimePow).card ≤ ((J n).filter Nat.Prime).card + (limit n+1) := by
  let U := (range (limit n+1)).biUnion (slice n)
  have sub : (J n).filter IsPrimePow ⊆ (J n).filter Nat.Prime ∪ U := by
    intro v hv
    obtain ⟨iv,pow⟩ := mem_filter.mp hv
    obtain ⟨k,hk,hk',p,_,ep,pr⟩ := (isPrimePow_nat_iff_bounded_log v).mp pow
    have bound : k ≤ limit n := hk.trans (Nat.log_mono_right (mem_Ioo.mp iv).2.le)
    apply mem_union.mpr
    by_cases e : k=1
    · left
      rw [e,pow_one] at ep
      exact mem_filter.mpr ⟨iv,ep.symm ▸ pr⟩
    · right
      exact mem_biUnion.mpr ⟨k-2,mem_range.mpr (by omega),
        mem_filter.mpr ⟨iv,p,by rw [show k-2+2=k by omega,← ep]⟩⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  calc
    U.card ≤ ∑ k ∈ range (limit n+1), (slice n k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (limit n+1), 1 := sum_le_sum (fun k _ => sparse n k)
    _ = _ := by simp

private def mult (n d : ℕ) := ((J n).filter (d ∣ ·)).card

private theorem period (n d : ℕ) :
    mult n d + n^2/d = (n^2+2*n)/d := by
  let A := (Ioc 0 (n^2)).filter (d ∣ ·)
  let B := (J n).filter (d ∣ ·)
  have join : B ∪ A = (Ioc 0 (n^2+2*n)).filter (d ∣ ·) := by
    ext v
    simp only [A,B,J,mem_union,mem_filter,mem_Ioo,mem_Ioc,
      show (n+1)^2=n^2+2*n+1 by ring]
    by_cases h : d ∣ v <;> simp [h]
    omega
  have dis : Disjoint B A := by
    rw [disjoint_left]
    exact fun _ h k => (not_le.mpr (mem_Ioo.mp (mem_filter.mp h).1).1)
      (mem_Ioc.mp (mem_filter.mp k).1).2
  have h := card_union_of_disjoint dis
  rw [join,Nat.Ioc_filter_dvd_card_eq_div] at h
  unfold A at h
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h
  exact h.symm

private theorem errorBound (n d : ℕ) (hd : 0 < d) :
    |(2*(n : ℝ))/d - mult n d| ≤ 1 := by
  have eq := congrArg (· * d) (period n d)
  simp only [add_mul] at eq
  have a := Nat.mod_add_div (n^2) d
  have b := Nat.mod_add_div (n^2+2*n) d
  rw [Nat.mul_comm d] at a b
  have h := Nat.mod_lt (n^2) hd
  have k := Nat.mod_lt (n^2+2*n) hd
  have dpos : (0:ℝ) < d := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ dpos,add_mul,neg_one_mul]
    have : mult n d * d ≤ 2*n + d := by omega
    linarith [show (mult n d:ℝ)*d ≤ 2*n+d by exact_mod_cast this]
  · rw [sub_le_iff_le_add, div_le_iff₀ dpos,add_mul,one_mul]
    exact_mod_cast (show 2*n ≤ d + mult n d*d by omega)

private def w (n d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * (Real.log (Nat.sqrt n : ℝ) - Real.log (d : ℝ))

private def short (n v : ℕ) : ℝ :=
  ∑ d ∈ v.divisors, if d ≤ Nat.sqrt n then w n d else 0

private def switched (n v : ℕ) : ℝ :=
  ∑ e ∈ v.divisors, if v/e ≤ Nat.sqrt n then 0 else w n (v/e)

private theorem split (n v : ℕ) (hv : 1 < v) :
    short n v + switched n v = Λ v := by
  let f := fun d (_ : ℕ) => if d ≤ Nat.sqrt n then (0 : ℝ) else w n d
  have h : switched n v = ∑ d ∈ v.divisors, f d (v/d) := by
    exact (Nat.sum_divisorsAntidiagonal' f (n := v)).symm.trans
      (Nat.sum_divisorsAntidiagonal f)
  rw [h,short,← sum_add_distrib]
  have hm : (∑ d ∈ v.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [show v ≠ 1 by omega]
  calc
    _ = ∑ d ∈ v.divisors, w n d := by
      apply sum_congr rfl
      intro d _
      by_cases hd : d ≤ Nat.sqrt n <;> simp [f,hd]
    _ = Λ v := by
      simp only [w,mul_sub,sum_sub_distrib,← sum_mul,hm,zero_mul]
      have ht := sum_moebius_mul_log_eq (n := v)
      simp only [log_apply] at ht
      rw [ht,sub_neg_eq_add,zero_add]


private def model (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n.sqrt, ((2*(n : ℝ))/d * w n d - |w n d|)

private theorem majorize (n : ℕ) : model n ≤ ∑ v ∈ J n, short n v := by
  have convertSum (v : ℕ) (hv : v ∈ J n) :
      short n v = ∑ d ∈ Icc 1 n.sqrt, if d ∣ v then w n d else 0 := by
    have pos : v ≠ 0 := ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioo.mp hv).1)
    unfold short
    rw [← sum_filter,← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    have proof : d ∣ v → 1 ≤ d := fun h => Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero pos)
    grind
  rw [sum_congr rfl convertSum,sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change _ ≤ (mult n d : ℝ)*w n d
  have e : (2*(n : ℝ)/d-mult n d)*w n d ≤ |w n d| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (errorBound n d (mem_Icc.mp hd).1)
  linarith

private def cap (n : ℕ) := Real.log (((n+1)^2 : ℕ) : ℝ)
private def budget (n : ℕ) := n / n.log2 + (limit n+1)

private theorem upper (n : ℕ) (h : ((J n).filter Nat.Prime).card ≤ n / n.log2) :
    (∑ v ∈ J n, Λ v) ≤ (budget n : ℝ) * cap n := by
  have c : 0 ≤ cap n := Real.log_nonneg (by
    exact_mod_cast (Nat.one_le_pow 2 (n+1) (by omega)))
  have sz : ((J n).filter IsPrimePow).card ≤ budget n :=
    (powers n).trans (Nat.add_le_add_right h _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) c)
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨a,b⟩ := mem_Ioo.mp hv
  split
  · exact vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < v by omega)) (by exact_mod_cast b.le))
  · next g => exact (vonMangoldt_eq_zero_iff.mpr g).le

/-- A logarithmic Möbius mean with an absolute rounding allowance. -/
def H1 : Prop := ∀ n : ℕ, 10^9 < n → 7*(n:ℝ)/4 ≤ model n

/-- One-sided bound for the complementary factor sum. -/
def H2 : Prop := ∀ n : ℕ, 10^9 < n →
  (budget n : ℝ)*cap n - 7*(n:ℝ)/4 < ∑ v ∈ J n, switched n v

theorem main : H1 → H2 → OMA.R_OeisA185150_conjecture_R1_H2_R1.H1 := by
  intro a b n hn
  change n / n.log2 < ((J n).filter Nat.Prime).card
  by_contra! h
  have eq : (∑ v ∈ J n, short n v) + (∑ v ∈ J n, switched n v) =
      ∑ v ∈ J n, Λ v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => split n v ?_
    exact (Nat.one_le_pow 2 n (by omega)).trans_lt (mem_Ioo.mp hv).1
  linarith [upper n h,majorize n,a n hn,b n hn]

end
end OMA.R_OeisA185150_conjecture_R1_H2_R1_H1_R1

