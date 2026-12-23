import OMAReductions.R_oeis_a069180_R1
import Mathlib

-- Credit: @Zihanbubu
/-!
An elementary second moment sieve for p and 2p-1.
This proves only H2 of the reduction by @William7743, not the root conjecture.
Background on the two forbidden residues: G. Oh, Selberg sieve notes,
https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf
The argument below uses centered local tests and a squarefree harmonic sum.
-/
open Finset Real Filter
open scoped Topology Classical
noncomputable section
namespace PairSieve069180

def bad (p : ℕ) : Finset ℕ := if p = 2 then {0} else {0, (p+1)/2}
def w (p : ℕ) : ℝ := ((bad p).card : ℝ) / p
def g (p r : ℕ) : ℝ := w p - if r ∈ bad p then 1 else 0

theorem sub_bad {p : ℕ} (hp : p.Prime) : bad p ⊆ range p := by
  have := hp.two_le
  intro r hr
  simp only [bad] at hr
  split at hr <;> simp at hr <;> exact mem_range.mpr (by omega)

theorem w0 (p : ℕ) : 0 ≤ w p := by unfold w; positivity

theorem w1 {p : ℕ} (hp : p.Prime) : w p ≤ 1 := by
  have h := card_le_card (sub_bad hp)
  rw [card_range] at h
  exact (div_le_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr (by exact_mod_cast h)

theorem g1 {p : ℕ} (hp : p.Prime) (r : ℕ) : |g p r| ≤ 1 := by
  have := w0 p
  have := w1 hp
  unfold g
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem total_bad {p : ℕ} (hp : p.Prime) :
    (∑ r ∈ range p, if r ∈ bad p then (1:ℝ) else 0) = p * w p := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub_bad hp)]
  have h : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp [w]
  field_simp

theorem centered {p : ℕ} (hp : p.Prime) : ∑ r ∈ range p, g p r = 0 := by
  simp only [g,sum_sub_distrib,total_bad hp,sum_const,card_range,nsmul_eq_mul,sub_self]

theorem variance {p : ℕ} (hp : p.Prime) :
    (∑ r ∈ range p, g p r * g p r) ≤ (p:ℝ) * w p := by
  have e (r : ℕ) : g p r * g p r =
      w p ^ 2 + (1 - 2*w p) * (if r ∈ bad p then 1 else 0) := by
    unfold g
    split <;> ring
  simp only [e,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,total_bad hp]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sq_nonneg (w p))]

theorem avoids {p n : ℕ} (hp : p.Prime) (hlt : p < n)
    (hn : n.Prime) (hq : (2*n-1).Prime) : g p (n%p) = w p := by
  have h0 : n % p ≠ 0 := by
    intro e
    exact hlt.ne ((Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero e) |>.resolve_left hp.ne_one)
  unfold g
  rw [if_neg,sub_zero]
  intro h
  unfold bad at h
  split at h
  · exact h0 (mem_singleton.mp h)
  · next ne =>
    have hr := (mem_insert.mp h).resolve_left h0
    have odd := (hp.eq_two_or_odd).resolve_left ne
    have e := mem_singleton.mp hr
    change p % 2 = 1 at odd
    have u := Nat.mod_add_div n p
    have dv : p ∣ 2*n-1 := ⟨1+2*(n/p),by rw [mul_add,mul_one,mul_left_comm p 2];omega⟩
    have := (Nat.dvd_prime hq).mp dv |>.resolve_left hp.ne_one
    omega

theorem blocks (m p : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (m*p), f x) =
      ∑ i ∈ range m, ∑ j ∈ range p, f (i+m*j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ, sum_add_distrib, Nat.add_comm (m*p)]

theorem affine (m p i : ℕ) (hc : p.Coprime m) (f : ℕ → ℝ) :
    (∑ j ∈ range p, f ((i+m*j)%p)) = ∑ r ∈ range p, f r := by
  by_cases hp : p = 0
  · simp [hp]
  let a := fun j => (i+m*j)%p
  have inj : Set.InjOn a (range p) := by
    intro x hx y hy e
    have t : m*x ≡ m*y [MOD p] := Nat.ModEq.add_left_cancel' i e
    have u : x%p=y%p := Nat.ModEq.cancel_left_of_coprime hc t
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] at u
  have eq : (range p).image a = range p := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ (by omega))
    · rw [card_image_of_injOn inj]
  conv_rhs => rw [← eq, sum_image inj]

def P (T : Finset ℕ) := ∏ p ∈ T, p
def V (T : Finset ℕ) : ℝ := ∏ p ∈ T, w p
def F (T : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ T, g p (n%p)
def AllP (T : Finset ℕ) := ∀ p ∈ T, Nat.Prime p

theorem periodSum (T : Finset ℕ) (hT : AllP T) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ range (P T), ∏ p ∈ T, f p (x%p)) =
      ∏ p ∈ T, ∑ r ∈ range p, f p r := by
  induction T using Finset.induction_on with
  | empty => simp [P]
  | @insert p T hp ih =>
    have h : AllP T := fun r hr => hT r (mem_insert_of_mem hr)
    have hc : p.Coprime (P T) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (hT p (mem_insert_self ..)) (h q hq)).mpr (by
        rintro rfl; contradiction)
    rw [show P (insert p T) = P T * p by simp [P,hp,mul_comm], blocks,prod_insert hp,← ih h,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← affine (P T) p i hc (f p), sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_insert hp]
    apply congrArg (fun z : ℝ => f p ((i + P T*j)%p) * z)
    refine prod_congr rfl fun q hq => ?_
    have dv : q ∣ P T := dvd_prod_of_mem (fun k => k) hq
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv j),add_zero,Nat.mod_mod]

def K (A B : Finset ℕ) (p r : ℕ) : ℝ :=
  (if p ∈ A then g p r else 1) * (if p ∈ B then g p r else 1)

theorem joinF (A B : Finset ℕ) (n : ℕ) :
    F A n * F B n = ∏ p ∈ A ∪ B, K A B p (n%p) := by
  simp only [K,prod_mul_distrib,← prod_filter,filter_mem_eq_inter]
  rw [inter_eq_right.mpr (subset_union_left : A ⊆ A ∪ B),
      inter_eq_right.mpr (subset_union_right : B ⊆ A ∪ B)]
  rfl

theorem orth (A B : Finset ℕ) (ha : AllP A) (hb : AllP B) :
    (∑ x ∈ range (P (A ∪ B)), F A x * F B x) ≤
      (P (A ∪ B) : ℝ) * (if A = B then V A else 0) := by
  have hu : AllP (A ∪ B) := fun p hp => (mem_union.mp hp).elim (ha p) (hb p)
  simp_rw [joinF A B, periodSum _ hu]
  by_cases e : A = B
  · subst B
    simp only [union_idempotent, if_true,P,V,Nat.cast_prod,← prod_mul_distrib]
    refine prod_le_prod ?_ ?_
    · intro p hp
      simp only [K,if_pos hp]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    · intro p hp
      simp only [K,if_pos hp]
      exact variance (ha p hp)
  · rw [if_neg e,mul_zero]
    obtain ⟨p,h⟩ := not_forall.mp (mt Finset.ext e)
    have hu' : p ∈ A ∪ B := by simp; tauto
    have z : (∑ r ∈ range p, K A B p r) = 0 := by
      have t := centered (hu p hu')
      by_cases a : p ∈ A
      · have b : p ∉ B := fun b => h (iff_of_true a b)
        simpa [K,a,b] using t
      · have b : p ∈ B := (mem_union.mp hu').resolve_left a
        simpa [K,a,b] using t
    exact (prod_eq_zero hu' z).le

theorem nonnegV (T : Finset ℕ) : 0 ≤ V T := prod_nonneg fun p _ => w0 p

theorem smallV {T : Finset ℕ} (ht : AllP T) : V T ≤ 1 :=
  prod_le_one (fun p _ => w0 p) (fun p hp => w1 (ht p hp))

theorem absF {T : Finset ℕ} (ht : AllP T) (x : ℕ) : |F T x| ≤ 1 := by
  unfold F
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => g1 (ht p hp) _)

theorem periodicF {T U : Finset ℕ} (h : T ⊆ U) (x : ℕ) : F T (P U + x) = F T x := by
  refine prod_congr rfl fun p hp => ?_
  have dv : p ∣ P U := dvd_prod_of_mem (fun k => k) (h hp)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod]

theorem posP {T : Finset ℕ} (ht : AllP T) : 0 < P T :=
  prod_pos fun p hp => (ht p hp).pos

theorem incomplete (A B : Finset ℕ) (ha : AllP A) (hb : AllP B) (N : ℕ) :
    (∑ x ∈ range N, F A x * F B x) ≤
      (N : ℝ) * (if A = B then V A else 0) + P A * (P B : ℝ) := by
  let M := P (A ∪ B)
  have pos : 0 < M := posP (T:=A ∪ B) fun p hp => (mem_union.mp hp).elim (ha p) (hb p)
  have lim : M ≤ P A * P B := by
    have z : 0 < P (A ∩ B) := posP fun p hp => ha p (mem_inter.mp hp).1
    calc
      M ≤ M * P (A ∩ B) := Nat.le_mul_of_pos_right _ z
      _ = P A * P B := prod_union_inter
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N < M
    · have plus : 0 ≤ (N : ℝ) * (if A = B then V A else 0) :=
        mul_nonneg (by positivity) (by split; exact nonnegV _; exact le_rfl)
      refine le_add_of_nonneg_of_le plus ?_
      calc
        _ ≤ ∑ _x ∈ range N, (1 : ℝ) := by
          refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_one₀ (absF ha x) (abs_nonneg _) (absF hb x)
        _ = (N : ℝ) := by simp
        _ ≤ _ := by exact_mod_cast (hn.le.trans lim)
    · have h := ih (N-M) (by omega)
      have e : N = M + (N-M) := by omega
      have per (i : ℕ) : F A (M+i) * F B (M+i) = F A i * F B i := by
        rw [periodicF (U:=A ∪ B) subset_union_left,periodicF (U:=A ∪ B) subset_union_right]
      calc
        _ = (∑ x ∈ range M, F A x * F B x) + ∑ x ∈ range (N-M), F A x * F B x := by
          conv_lhs => rw [e, sum_range_add]
          simp_rw [per]
        _ ≤ _ := by
          have v := add_le_add (orth A B ha hb) h
          rw [← add_assoc,← add_mul,← Nat.cast_add] at v
          simpa only [show P (A ∪ B) + (N-M)=N from e.symm] using v

def family (z : ℕ) : Finset (Finset ℕ) :=
  (z+1).primesBelow.powerset.filter fun T => P T ≤ z
def W (z : ℕ) := ∑ T ∈ family z, V T

theorem famP {z : ℕ} {T : Finset ℕ} (h : T ∈ family z) : AllP T :=
  fun _ hp => (Nat.mem_primesBelow.mp (mem_powerset.mp (mem_filter.mp h).1 hp)).2

theorem famBound {z : ℕ} {T : Finset ℕ} (h : T ∈ family z) : P T ≤ z :=
  (mem_filter.mp h).2

theorem famCard (z : ℕ) : (family z).card ≤ z := by
  have hi : Set.InjOn P (family z) := by
    intro A hA B hB e
    exact (Nat.primeFactors_prod (famP hA)).symm.trans
      ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (famP hB)))
  have h : (family z).image P ⊆ Icc 1 z := by
    intro q hq
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨posP (famP hA),famBound hA⟩
  have := card_le_card h
  simpa [card_image_of_injOn hi] using this

theorem mass (z : ℕ) : 0 ≤ W z ∧ W z ≤ z := by
  refine ⟨sum_nonneg fun _ _ => nonnegV _,?_⟩
  calc
    W z ≤ ∑ _ ∈ family z, (1:ℝ) := sum_le_sum fun _ h => smallV (famP h)
    _ ≤ _ := by simpa using (show ((family z).card:ℝ) ≤ z by exact_mod_cast famCard z)

theorem moment (z N : ℕ) :
    (∑ n ∈ range N, (∑ A ∈ family z, F A n)^2) ≤ N * W z + (z : ℝ)^4 := by
  have hA (A : Finset ℕ) (ha : A ∈ family z) :
      (∑ B ∈ family z, ∑ n ∈ range N, F A n * F B n) ≤
        N * V A + (family z).card * (z : ℝ)^2 := by
    calc
      _ ≤ ∑ B ∈ family z, ((N : ℝ) * (if A = B then V A else 0) + (z:ℝ)^2) := by
        refine sum_le_sum fun B hb => (incomplete A B (famP ha) (famP hb) N).trans ?_
        refine add_le_add le_rfl ?_
        rw [sq]
        exact_mod_cast Nat.mul_le_mul (famBound ha) (famBound hb)
      _ = _ := by rw [sum_add_distrib,← mul_sum]; simp [ha]
  calc
    _ = ∑ A ∈ family z, ∑ B ∈ family z, ∑ n ∈ range N, F A n * F B n := by
      simp_rw [sq,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      have u := sum_le_sum hA
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at u
      refine u.trans (add_le_add le_rfl ?_)
      have v : ((family z).card:ℝ) ≤ z := by exact_mod_cast famCard z
      calc
        _ ≤ (z:ℝ) * (z * (z:ℝ)^2) := by gcongr
        _ = _ := by ring

def C (N : ℕ) := Nat.count (fun p : ℕ => p.Prime ∧ (2*p-1).Prime) N

theorem count_est (z N : ℕ) (hz : 1 ≤ z) (hN : z^4 ≤ N) :
    C N * (W z)^2 ≤ (N : ℝ) * (W z + 3) := by
  let U := fun n => ∑ A ∈ family z, F A n
  let S := (range N).filter fun n => Nat.Prime n ∧ Nat.Prime (2*n-1)
  have pt (n : ℕ) (hn : n ∈ S) :
      (W z)^2 ≤ (U n)^2 + if n ≤ z then (z:ℝ)^2 else 0 := by
    by_cases lt : n ≤ z
    · rw [if_pos lt]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (mass _).1 (mass _).2 2)
    rw [if_neg lt,add_zero]
    have e : U n = W z := by
      refine sum_congr rfl fun T hT => prod_congr rfl fun p hp => ?_
      have l := Nat.mem_primesBelow.mp (mem_powerset.mp (mem_filter.mp hT).1 hp)
      have v := (mem_filter.mp hn).2
      exact avoids l.2 (by omega) v.1 v.2
    rw [e]
  have extra : (∑ n ∈ range N, if n ≤ z then (z:ℝ)^2 else 0) ≤ 2*(N:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have sub : ((range N).filter fun n => n ≤ z) ⊆ range (z+1) :=
      fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hn).2)
    have card := card_le_card sub
    rw [card_range] at card
    have t : ((range N).filter fun n => n ≤ z).card * z^2 ≤ 2 * N := calc
      _ ≤ 2*z*z^2 := Nat.mul_le_mul_right _ (by omega)
      _ = 2*z^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_right hz (by decide : 3 ≤ 4)).trans hN)
    exact_mod_cast t
  have q := sum_le_sum pt
  have c : C N = S.card := Nat.count_eq_card_filter_range _ _
  rw [sum_const,nsmul_eq_mul,← c] at q
  have lift := sum_le_sum_of_subset_of_nonneg (show S ⊆ range N from filter_subset _ _)
    (f := fun n => (U n)^2 + if n ≤ z then (z:ℝ)^2 else 0)
    (fun n _ _ => add_nonneg (sq_nonneg _) (by split <;> positivity))
  refine (q.trans lift).trans ?_
  rw [sum_add_distrib]
  have u : (z:ℝ)^4 ≤ N := by exact_mod_cast hN
  exact (add_le_add (moment z N) extra).trans (by linarith)

def U (T : Finset ℕ) : ℝ := 1 / P T

theorem U0 (T : Finset ℕ) : 0 ≤ U T := by unfold U; positivity

theorem weight_id (T : Finset ℕ) (ht : AllP T) :
    V T * P T = ∏ p ∈ T, ((bad p).card:ℝ) := by
  unfold V P
  rw [Nat.cast_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => div_mul_cancel₀ _ (by exact_mod_cast (ht p hp).ne_zero)

theorem weight_lb (T : Finset ℕ) (ht : AllP T) :
    (T.card:ℝ) * U T ≤ 2 * V T := by
  unfold U
  rw [mul_one_div,div_le_iff₀ (by exact_mod_cast posP ht : (0:ℝ) < P T),
    mul_assoc, weight_id T ht]
  have eq : ∏ p ∈ T, ((bad p).card:ℝ) = (2:ℝ)^(T.erase 2).card := by
    have h (p : ℕ) (hp : p ∈ T.erase 2) : ((bad p).card:ℝ) = 2 := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hp
      have := (ht p mem).two_le
      have pos : 0 ≠ (p+1)/2 := by omega
      simp [bad,ne,pos]
    have q : ∏ p ∈ T.erase 2, ((bad p).card:ℝ) = (2:ℝ)^(T.erase 2).card := by
      rw [prod_congr rfl h,prod_const]
    rw [← q]
    symm
    exact prod_subset (erase_subset _ _) (by
      intro p hp hn
      have : p = 2 := by by_contra e; exact hn (mem_erase.mpr ⟨e,hp⟩)
      simp [this,bad])
  rw [eq]
  have u : T.card ≤ 2 * 2^(T.erase 2).card := by
    have : (T.erase 2).card < 2^(T.erase 2).card := Nat.lt_two_pow_self
    by_cases h : 2 ∈ T
    · have le := card_erase_add_one h; omega
    · have le := erase_eq_of_notMem h; rw [le] at this ⊢; omega
  exact_mod_cast u

theorem mem_fam {T : Finset ℕ} {z : ℕ} (h : AllP T) (l : P T ≤ z) : T ∈ family z := by
  refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => Nat.mem_primesBelow.mpr ⟨?_, h p hp⟩, l⟩
  have := Nat.le_of_dvd (posP h) (show p ∣ P T from dvd_prod_of_mem (fun k => k) hp)
  omega

def H (z : ℕ) := ∑ T ∈ family z, U T
def R (z : ℕ) := ∑ p ∈ (z+1).primesBelow, (1:ℝ)/p

theorem attachPrime {p z : ℕ} (hp : p.Prime) (hz : p ≤ z) :
    (1/(p:ℝ)) * H z ≤ 2 * ∑ T ∈ family (z^2), if p ∈ T then U T else 0 := by
  let L := family z
  let D := (family (z^2)).filter fun T => p ∈ T
  have inD {T : Finset ℕ} (h : T ∈ L) : insert p T ∈ D := by
    have hT := famP h
    refine mem_filter.mpr ⟨mem_fam ?_ ?_,mem_insert_self ..⟩
    · intro q hq
      rcases mem_insert.mp hq with e|e
      · exact e.symm ▸ hp
      exact hT q e
    · have l := famBound h
      by_cases ht : p ∈ T
      · rw [insert_eq_of_mem ht]; exact l.trans (Nat.le_self_pow (by decide) z)
      simpa [P,prod_insert ht,sq] using Nat.mul_le_mul hz l
  have lo : (∑ T ∈ L.filter (p ∈ ·), (1/(p:ℝ)) * U T) ≤ ∑ T ∈ D, U T := by
    have h : L.filter (p ∈ ·) ⊆ D := by
      intro T ht
      obtain ⟨t,e⟩ := mem_filter.mp ht
      simpa only [insert_eq_of_mem e] using inD t
    refine (sum_le_sum (g:=U) ?_).trans (sum_le_sum_of_subset_of_nonneg h fun T _ _ => U0 T)
    intro T _
    exact mul_le_of_le_one_left (U0 _) (one_div_le_one_div_of_le (by norm_num)
      (show (1:ℝ) ≤ p by exact_mod_cast hp.pos) |>.trans (by norm_num))
  let B := L.filter (p ∉ ·)
  have inj : Set.InjOn (fun T : Finset ℕ => insert p T) (↑B : Set (Finset ℕ)) := by
    intro x hx y hy e
    have q := congrArg (fun s : Finset ℕ => s.erase p) e
    simpa [erase_insert (mem_filter.mp hx).2,erase_insert (mem_filter.mp hy).2] using q
  have hi : (∑ T ∈ B, (1/(p:ℝ)) * U T) ≤ ∑ T ∈ D, U T := by
    have h : B.image (fun T : Finset ℕ => insert p T) ⊆ D := by
      intro T ht
      obtain ⟨t,h,rfl⟩ := mem_image.mp ht
      exact inD (mem_filter.mp h).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (f:=U) fun T _ _ => U0 T)
    rw [sum_image inj]
    refine (sum_congr rfl fun T ht => ?_).le
    simp [U,P,prod_insert (mem_filter.mp ht).2,mul_comm]
  unfold H
  rw [mul_sum,← sum_filter, two_mul]
  exact (sum_filter_add_sum_filter_not L (p ∈ ·) _).symm.le.trans (add_le_add lo hi)

theorem gain (z : ℕ) : R z * H z ≤ 4 * W (z^2) := by
  unfold R
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ (z+1).primesBelow, 2 * ∑ T ∈ family (z^2), if p ∈ T then U T else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨l,t⟩ := Nat.mem_primesBelow.mp hp
      exact attachPrime t (by omega)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,show (4:ℝ)=2*2 by norm_num,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold W
      rw [mul_sum]
      refine sum_le_sum fun T ht => le_trans ?_ (weight_lb T (famP ht))
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_card (fun _ h => (mem_filter.mp h).2))) (U0 _)

def Z : ℝ := ∑' i : ℕ, 1 / (i : ℝ)^2

theorem series : Summable (fun i : ℕ => 1 / (i : ℝ)^2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

theorem harm (z : ℕ) : Real.log (z:ℝ) ≤ Z * H z := by
  let A := Icc 1 z ×ˢ family z
  let f := fun t : ℕ × Finset ℕ => t.1^2 * P t.2
  have sub : Icc 1 z ⊆ A.image f := by
    intro n hn
    obtain ⟨l,u⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,e,sq⟩ := Nat.sq_mul_squarefree_of_pos l
    have x : b ≤ z := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) b)
      (le_trans (Nat.le_mul_of_pos_right _ ha) (e.le.trans u))
    have y : a ≤ z := le_trans (Nat.le_mul_of_pos_left _ (pow_pos hb 2)) (e.le.trans u)
    have h : P a.primeFactors = a := Nat.prod_primeFactors_of_squarefree sq
    have m : a.primeFactors ∈ family z := mem_fam
      (fun _ hp => (Nat.mem_primeFactors.mp hp).1) (h.le.trans y)
    refine mem_image.mpr ⟨(b,a.primeFactors),mem_product.mpr ⟨mem_Icc.mpr ⟨hb,x⟩,m⟩,?_⟩
    change b^2 * P a.primeFactors = n
    rw [h,e]
  have q : (∑ i ∈ Icc 1 z, 1 / (i : ℝ)^2) ≤ Z :=
    series.sum_le_tsum _ (fun _ _ => by positivity)
  calc
    _ ≤ (harmonic z:ℝ) := by simpa using log_le_harmonic_floor (z:ℝ) (by positivity)
    _ = ∑ k ∈ Icc 1 z, (1:ℝ)/k := by
      rw [harmonic_eq_sum_Icc]
      simp
    _ ≤ ∑ k ∈ A.image f, (1:ℝ)/k := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ t ∈ A, (1:ℝ)/f t := sum_image_le_of_nonneg fun _ _ => by positivity
    _ = (∑ i ∈ Icc 1 z, 1 / (i : ℝ)^2) * H z := by
      unfold A H
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      exact sum_congr rfl fun T _ => by simp [U,f, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right q (sum_nonneg fun _ _ => U0 _)

theorem many (L : ℝ) : ∃ b, ∀ z : ℕ, b ≤ z → L ≤ R z := by
  obtain ⟨b,hb⟩ : ∃ b, L ≤ R b := by
    by_contra! no
    apply not_summable_one_div_on_primes
    refine summable_of_sum_range_le (c:=L) (fun i => ?_) (fun n => ?_)
    · simp only [Set.indicator_apply]; split <;> positivity
    · simp only [Set.indicator_apply,Set.mem_ofPred_eq,← sum_filter]
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (no n).le
      intro p hp
      obtain ⟨t,h⟩ := mem_filter.mp hp
      exact Nat.mem_primesBelow.mpr ⟨(mem_range.mp t).trans (Nat.lt_succ_self _),h⟩
  refine ⟨b,fun z hz => hb.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))⟩
  intro p hp
  obtain ⟨l,t⟩ := Nat.mem_primesBelow.mp hp
  exact Nat.mem_primesBelow.mpr ⟨by omega,t⟩

theorem mass_lb {z : ℕ} (hz : 1 ≤ z) : 1 ≤ W z := by
  have h : ∅ ∈ family z := mem_fam (by simp [AllP]) (by simpa [P] using hz)
  simpa [W,V] using single_le_sum (f:=V) (fun T _ => nonnegV T) h

theorem scale {N b : ℕ} (hN : 1024^(b+1) ≤ N) :
    ∃ z : ℕ, b ≤ z ∧ 1 ≤ z ∧ (z^2)^4 ≤ N ∧ log N ≤ 20 * log z := by
  let m := Nat.log 1024 N
  have pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have mb : b+1 ≤ m := Nat.le_log_of_pow_le (by decide) hN
  let z := 2^m
  have zb : m < z := Nat.lt_two_pow_self
  have up : z^10 ≤ N := by
    rw [show z^10=1024^m by unfold z;rw [pow_right_comm];rfl]
    exact Nat.pow_log_le_self _ pos.ne'
  have lo : N ≤ z^20 := by
    calc
      _ ≤ 1024^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 1024) N).le
      _ ≤ 1024^(2*m) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = z^20 := by
        rw [pow_mul]
        unfold z
        rw [pow_right_comm 2 m 20]
        rfl
  refine ⟨z,by omega,by omega,?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 1 ≤ z) (by decide : 2*4 ≤ 10)).trans up
  · have h := Real.log_le_log (by exact_mod_cast pos : (0:ℝ)<N)
      (show (N:ℝ) ≤ (z:ℝ)^20 by exact_mod_cast lo)
    simpa [Real.log_pow] using h

theorem pair_limit :
    Tendsto (fun N : ℕ => (C N : ℝ)*log N / N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have z0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  obtain ⟨b,hb⟩ := many (640*(Z+1)/ε)
  filter_upwards [eventually_ge_atTop (1024^(b+1))] with N hN
  obtain ⟨z,hz,z1,large,logs⟩ := scale hN
  have lp : 0 ≤ log z := Real.log_nonneg (by exact_mod_cast z1)
  have np : (0:ℝ) < N := by
    exact_mod_cast (show 0 < N from lt_of_lt_of_le (by positivity) hN)
  have npos : 0 < N := by exact_mod_cast np
  have ln : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from npos))
  let v := W (z^2)
  have v1 : 1 ≤ v := mass_lb (one_le_pow₀ z1)
  have v0 : 0 < v := by linarith
  have r := hb z hz
  have r0 : 0 ≤ R z := le_trans (by positivity) r
  have hl : R z * log z ≤ 4 * Z * v := calc
    _ ≤ R z * (Z * H z) := mul_le_mul_of_nonneg_left (harm z) r0
    _ = Z * (R z * H z) := by ring
    _ ≤ Z * (4 * v) := mul_le_mul_of_nonneg_left (gain z) z0
    _ = _ := by ring
  have hv : 8 * log N ≤ ε * v := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(Z+1) by positivity)
    calc
      _ ≤ 4*(Z+1)*(8 * (20 * log z)) := by gcongr
      _ = 640*(Z+1)*log z := by ring
      _ ≤ R z * ε * log z := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp r) lp
      _ = ε * (R z * log z) := by ring
      _ ≤ ε * (4*Z*v) := mul_le_mul_of_nonneg_left hl he.le
      _ ≤ _ := by nlinarith [mul_pos he v0]
  have cv : (C N:ℝ) * v ≤ 4*N := by
    apply le_of_mul_le_mul_right _ v0
    calc
      _ = (C N:ℝ) * v^2 := by ring
      _ ≤ (N:ℝ) * (v+3) := count_est _ _ (one_le_pow₀ z1) large
      _ ≤ _ := by nlinarith
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ np]
  apply lt_of_mul_lt_mul_right _ v0.le
  calc
    _ = (C N:ℝ)*v*log N := by ring
    _ ≤ 4*N*log N := mul_le_mul_of_nonneg_right cv ln
    _ ≤ ε*N*v/2 := by nlinarith [mul_le_mul_of_nonneg_left hv np.le]
    _ < _ := by have := mul_pos (mul_pos he np) v0; linarith

end PairSieve069180

theorem OMA.solution : OMA.R_oeis_a069180_R1.H2 := by
  exact PairSieve069180.pair_limit

end
