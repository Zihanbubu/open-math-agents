import OMAStatements.S_oeis_a246783
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a246783_R1
open Finset OMA.S_oeis_a246783
open scoped Classical
noncomputable section

/-- Two matching short prime patterns, with the width selected by
one central threshold test only. No count of the interior is required. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ B ≥ n, ∀ N : ℕ, ∃ t ≥ N, ∃ D : ℕ,
    let q := Nat.nth Nat.Prime (t-1)
    2 ≤ t ∧ 3 ≤ q ∧ B < D ∧ D ≤ q ∧
    (∀ i < n, q ≤ Nat.nth Nat.Prime (t+i-1) ∧ Nat.nth Nat.Prime (t+i-1) ≤ q+B) ∧
    (∀ x ∈ Ioc q (q+B), x.Prime ↔ (x+D).Prime) ∧
      (4*(q+D)+1)^t < 4^t*q^(t+1) ∧ 4^t*q^(t+1) < (4*(q+D)+3)^t

/-- Sublinear growth of admissible widths on the prime index scale. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ t ≥ N, ∀ D : ℕ,
    let q := Nat.nth Nat.Prime (t-1)
    D ≤ q → (q+D)^t < q^(t+1) → 64*B*(D+1) ≤ t

open Real

lemma log_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * (log a - log b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h' := (le_div_iff₀ ha).mp (show log b - log a + 1 ≤ b / a by linarith)
  linarith

lemma gap {a b s K : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (le : b+s ≤ a) (cap : a ≤ K*s) :
    1 ≤ K*(log a-log b) := by
  have pos := sub_nonneg.mpr (Real.log_le_log hb (by linarith : b ≤ a))
  apply le_of_mul_le_mul_left _ hs
  nlinarith only [log_step ha hb,le,mul_le_mul_of_nonneg_right cap pos]

lemma drift_real (q r D B t i : ℝ) (haveq : 3 ≤ q) (ordered : q ≤ r)
    (span : r ≤ q+B) (hD : 0 ≤ D) (Dq : D ≤ q) (hi : 0 ≤ i)
    (ib : i ≤ B) (B1 : 1 ≤ B) (tq : t ≤ q) (enough : 64*B*(D+1) ≤ t)
    (low : t*log (4*(q+D)+1) < t*log 4 + (t+1)*log q)
    (high : t*log 4 + (t+1)*log q < t*log (4*(q+D)+3)) :
    (t+i)*log (r+D) < (t+i+1)*log r ∧
    (t+i+1)*log r ≤ (t+i)*log (r+D+1) := by
  have qp : 0 < q := by linarith
  have rp : 0 < r := by linarith
  have tp : 0 < t := by nlinarith
  have small : B+D+1 ≤ q := by nlinarith
  have lq := Real.log_le_log qp ordered
  have move : q*(log r-log q) ≤ B := by linarith [log_step qp rp]
  have growth : q*(log (r+D)-log r) ≤ D := by
    have le : log r ≤ log (r+D) := Real.log_le_log rp (by linarith)
    nlinarith [log_step rp (show 0 < r+D by positivity)]
  have h1 := gap (a := r*(4*(q+D)+1)) (b := 4*q*(r+D)) (s := q/2) (K := 40*q)
    (by positivity) (by positivity) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right ordered hD])
    (by nlinarith [mul_le_mul_of_nonneg_left Dq rp.le,show r ≤ 2*q by linarith])
  have h2 := gap (a := 4*q*(r+D+1)) (b := r*(4*(q+D)+3)) (s := q/2) (K := 40*q)
    (by positivity) (by positivity) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right span hD])
    (by nlinarith [show r+D+1 ≤ 2*q by linarith])
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at h1 h2
  constructor
  · apply lt_of_mul_lt_mul_left _ qp.le
    linarith only [mul_le_mul_of_nonneg_right h1 tp.le,
      mul_lt_mul_of_pos_left low qp,mul_le_mul_of_nonneg_left lq qp.le,
      mul_le_mul_of_nonneg_left growth hi, mul_le_mul_of_nonneg_right ib hD,enough,
      mul_nonneg (show 0 ≤ B by linarith) hD, (show 0 < B by linarith)]
  · have add : 0 ≤ log (r+D+1) - log r :=
      sub_nonneg.mpr (Real.log_le_log rp (by linarith))
    apply le_of_mul_le_mul_left _ qp
    linarith only [mul_le_mul_of_nonneg_right h2 tp.le,
      mul_lt_mul_of_pos_left high qp,move,enough,
      mul_nonneg (mul_nonneg qp.le hi) add,
      mul_nonneg (show 0 ≤ B by linarith) hD,B1]

lemma drift_nat (q r D B t i : ℕ) (haveq : 3 ≤ q) (ordered : q ≤ r)
    (span : r ≤ q+B) (Dq : D ≤ q) (ib : i ≤ B) (B1 : 1 ≤ B)
    (tq : t ≤ q) (enough : 64*B*(D+1) ≤ t)
    (low : (4*(q+D)+1)^t < 4^t*q^(t+1)) (high : 4^t*q^(t+1) < (4*(q+D)+3)^t) :
    (r+D)^(t+i) < r^(t+i+1) ∧ r^(t+i+1) ≤ (r+D+1)^(t+i) := by
  have hp : 0 < q := by omega
  have hr : 0 < r := by omega
  have lo : (4*((q:ℝ)+D)+1)^t < 4^t*(q:ℝ)^(t+1) := by exact_mod_cast low
  have hi : 4^t*(q:ℝ)^(t+1) < (4*((q:ℝ)+D)+3)^t := by exact_mod_cast high
  have l := Real.log_lt_log (by positivity) lo
  have h := Real.log_lt_log (by positivity) hi
  rw [Real.log_mul (by positivity) (by positivity)] at l h
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_one] at l h
  obtain ⟨a,b⟩ := drift_real q r D B t i (by exact_mod_cast haveq)
    (by exact_mod_cast ordered) (by exact_mod_cast span) (by positivity)
    (by exact_mod_cast Dq) (by positivity) (by exact_mod_cast ib)
    (by exact_mod_cast B1) (by exact_mod_cast tq) (by exact_mod_cast enough) l h
  have x : ((r:ℝ)+D)^(t+i) < (r:ℝ)^(t+i+1) := by
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simpa only [log_pow,Nat.cast_add,Nat.cast_one] using a
  have y : (r:ℝ)^(t+i+1) ≤ ((r:ℝ)+D+1)^(t+i) := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simpa only [log_pow,Nat.cast_add,Nat.cast_one] using b
  exact ⟨by exact_mod_cast x,by exact_mod_cast y⟩

lemma window (p D t : ℕ) (hp : 3 ≤ p) (hd : D ≤ p)
    (lo : (p+D)^t < p^(t+1)) (hi : p^(t+1) ≤ (p+D+1)^t) :
    npAt p t = ((Ioc p (p+D)).filter Nat.Prime).card := by
  unfold npAt
  congr 1
  ext x
  simp only [mem_filter,mem_Ioo,mem_Ioc]
  constructor
  · rintro ⟨⟨lt,_⟩,hx,hp'⟩
    refine ⟨⟨lt,?_⟩,hp'⟩
    by_contra! gt
    exact hx.not_ge (hi.trans (Nat.pow_le_pow_left gt _))
  · rintro ⟨⟨lt,le⟩,pr⟩
    exact ⟨⟨lt,by nlinarith⟩,(Nat.pow_le_pow_left le _).trans_lt lo,pr⟩

lemma split_count (x y z : ℕ) (l : x ≤ y) (r : y ≤ z) :
    ((Ioc x z).filter Nat.Prime).card =
      ((Ioc x y).filter Nat.Prime).card + ((Ioc y z).filter Nat.Prime).card := by
  have eq : Ioc x z = Ioc x y ∪ Ioc y z := by
    ext i
    simp only [mem_union,mem_Ioc]
    omega
  rw [eq,filter_union,card_union_of_disjoint]
  exact disjoint_left.mpr fun i h1 h2 =>
    (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h1).1).2

lemma slide (q r D : ℕ) (l : q ≤ r) (h : r ≤ q+D)
    (copy : ∀ x ∈ Ioc q r, x.Prime ↔ (x+D).Prime) :
    ((Ioc r (r+D)).filter Nat.Prime).card = ((Ioc q (q+D)).filter Nat.Prime).card := by
  have sides : ((Ioc q r).filter Nat.Prime).card =
      ((Ioc (q+D) (r+D)).filter Nat.Prime).card := by
    apply card_bij (fun x _ => x+D)
    · intro x hx
      obtain ⟨mem,pr⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := mem_Ioc.mp mem
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(copy x mem).mp pr⟩
    · intro a ha b hb e; omega
    · intro x hx
      obtain ⟨mem,pr⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := mem_Ioc.mp mem
      have m : x-D ∈ Ioc q r := mem_Ioc.mpr ⟨by omega,by omega⟩
      refine ⟨x-D,mem_filter.mpr ⟨m,(copy _ m).mpr ?_⟩,by omega⟩
      rwa [Nat.sub_add_cancel (by omega : D ≤ x)]
  rw [split_count r (q+D) (r+D) h (by omega),
    split_count q r (q+D) l h,sides,add_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246783.main := by
  intro pattern drift n hn
  obtain ⟨B,nb,hB⟩ := pattern n hn
  obtain ⟨N,st⟩ := drift B
  obtain ⟨t,tn,D,ht,hq,bd,dq,cluster,pair,low,high⟩ := hB N
  let q := Nat.nth Nat.Prime (t-1)
  have tq : t ≤ q := by
    have := Nat.add_two_le_nth_prime (t-1)
    unfold q
    omega
  have strict : (q+D)^t < q^(t+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4^t))
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (show 4*(q+D) ≤ 4*(q+D)+1 by omega) t).trans_lt low
  have size := st t tn D dq strict
  have calc_at (i : ℕ) (hi : i < n) :
      np (t+i) = ((Ioc q (q+D)).filter Nat.Prime).card := by
    let r := Nat.nth Nat.Prime (t+i-1)
    obtain ⟨le,up⟩ := cluster i hi
    obtain ⟨lo,h⟩ := drift_nat q r D B t i hq le up dq (by omega) (by omega) tq size low high
    change npAt r (t+i) = _
    change q ≤ r at le
    change r ≤ q+B at up
    change D ≤ q at dq
    change 3 ≤ q at hq
    rw [window r D (t+i) (by omega) (by omega) lo h]
    apply slide q r D le (by omega)
    intro x hx
    obtain ⟨l,hx⟩ := mem_Ioc.mp hx
    exact pair x (mem_Ioc.mpr ⟨l,hx.trans up⟩)
  refine ⟨t,by omega,?_⟩
  intro k hk kn
  rw [show t+k-1 = t+(k-1) by omega]
  exact (calc_at (k-1) (by omega)).trans (calc_at 0 hn).symm

end
end OMA.R_oeis_a246783_R1
