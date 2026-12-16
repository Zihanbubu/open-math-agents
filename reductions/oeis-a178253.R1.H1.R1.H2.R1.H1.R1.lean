import OMAReductions.R_oeis_a178253_R1_H1_R1_H2_R1
import Mathlib

/-! Compressing a four-bit base with two unbounded exponents.
The binary splitting identities follow @QYshen-0521's parent reduction.
Instead of separating every monomial we allow all carries within a
block of equal displacement. A rational approximation supplies a
direction that shortens both free exponents without changing any
of the first 64 digit sums. The two remaining checks are finite. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a178253_R1_H1_R1_H2_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

open OMA.R_oeis_a178253_R1_H1_R1

private def wt (n : ℕ) := (Nat.digits 2 n).sum

private theorem splitWeight (c n h : ℕ) (hc : c < 2^h) :
    wt (c+2^h*n) = wt c + wt n := by
  unfold wt
  rw [digits_split_pow (k := h)]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (by positivity : 0<2^h), Nat.div_eq_of_lt hc,Nat.zero_add]

private theorem shift (h n : ℕ) : wt (2^h*n) = wt n := by
  simpa [show wt 0 = 0 by simp [wt]] using splitWeight 0 n h (by positivity)

private theorem peel {x y h : ℕ} (hx : x < 2^h) (hy : 2^h ∣ y) :
    wt (x+y) = wt x + wt y := by
  obtain ⟨z,rfl⟩ := hy
  rw [splitWeight _ _ _ hx, shift]

private def value {α : Type} (s : Finset α) (v e : α → ℕ) :=
  ∑ i ∈ s, v i * 2^e i

private theorem gap {α : Type} {s t : Finset α} {v e : α → ℕ} {W L : ℕ}
    (mass : ∑ i ∈ s, v i < 2^W)
    (lo : ∀ i ∈ s, e i ≤ L) (hi : ∀ i ∈ t, L+W ≤ e i) :
    wt (value s v e + value t v e) = wt (value s v e) + wt (value t v e) := by
  apply peel (h := L+W)
  · calc
      value s v e ≤ ∑ i ∈ s, v i * 2^L := by
        exact sum_le_sum fun i h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (lo i h))
      _ < 2^(L+W) := by
        rw [← sum_mul,add_comm L,pow_add]
        exact Nat.mul_lt_mul_of_pos_right mass (by positivity)
  · exact dvd_sum fun i h => dvd_mul_of_dvd_right (pow_dvd_pow _ (hi i h)) _

private theorem translate {α : Type} (s : Finset α) (v e d : α → ℕ) (W : ℕ)
    (mass : ∑ i ∈ s, v i < 2^W)
    (sep : ∀ i ∈ s, ∀ j ∈ s, d i < d j → e i+W ≤ e j) :
    wt (value s v (fun i => e i + d i)) = wt (value s v e) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp h,value]
    obtain ⟨k,hk,hmin⟩ := exists_min_image s d h
    let P := fun i => d i = d k
    let a := s.filter P
    let b := s.filter fun i => ¬ P i
    have ka : k ∈ a := mem_filter.mpr ⟨hk,rfl⟩
    have sa : a ⊆ s := filter_subset _ _
    have sb : b ⊆ s := filter_subset _ _
    have sub : b ⊂ s := ⟨sb,fun h => (mem_filter.mp (h hk)).2 rfl⟩
    have small (t : Finset α) (ht : t ⊆ s) : ∑ i ∈ t, v i < 2^W :=
      lt_of_le_of_lt (sum_le_sum_of_subset ht) mass
    have ihb := ih b sub (small b sb)
      (fun i hi j hj => sep i (sb hi) j (sb hj))
    obtain ⟨m,hm,top⟩ := exists_max_image a e ⟨_,ka⟩
    have first (i) (hi : i ∈ a) : d i = d k := (mem_filter.mp hi).2
    have later (i) (hi : i ∈ b) : d k < d i :=
      lt_of_le_of_ne (hmin i (sb hi)) (Ne.symm (mem_filter.mp hi).2)
    have lower (i) (hi : i ∈ b) : e m + W ≤ e i :=
      sep m (sa hm) i (sb hi) (by rw [first m hm]; exact later i hi)
    have decomp (f : α → ℕ) : value s v f = value a v f + value b v f :=
      (sum_filter_add_sum_filter_not s P (fun i => v i * 2^f i)).symm
    have mov : value a v (fun i => e i + d i) = 2^d k * value a v e := by
      unfold value
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      dsimp only
      rw [first i hi,pow_add]
      ring
    rw [decomp,decomp e,
      gap (e := fun i => e i + d i) (L := e m+d k) (t := b) (small a sa)
        (fun i hi => by rw [first i hi]; exact Nat.add_le_add_right (top i hi) _)
        (fun i hi => by have := lower i hi; have := later i hi; omega),
      gap (small a sa) top lower, ihb,mov,shift]

private theorem approx (b c : ℕ) (hb : 700000 < b) (bc : b < c) :
    ∃ u v : ℕ, 1 ≤ u ∧ u ≤ 128 ∧ v < c ∧ b-u < c-v ∧
      (u*c ≤ v*b + b/128 ∧ v*b ≤ u*c + b/128) := by
  let L := b/128+1
  let r := fun i : ℕ => (i*c) % b
  let q := fun i : ℕ => (i*c) / b
  let f := fun i => r i / L
  have hl : 0 < L := by unfold L; omega
  have lands : ∀ i ∈ range 129, f i ∈ range 128 := by
    intro i _
    rw [mem_range]
    have e : r i < b := Nat.mod_lt _ (by omega)
    exact (Nat.div_lt_iff_lt_mul hl).mpr (by unfold L; omega)
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (range 128).card < (range 129).card by simp) lands
  wlog h : i < j generalizing i j
  · exact this j hj i hi ne.symm eq.symm (by omega)
  rw [mem_range] at hi hj
  have er (k : ℕ) : r k + b * q k = k*c := Nat.mod_add_div _ _
  have ef (k : ℕ) : r k % L + L*f k = r k := Nat.mod_add_div _ _
  have gap : r i ≤ r j + b/128 ∧ r j ≤ r i + b/128 := by
    have a := ef i
    rw [eq] at a
    have d := ef j
    have li := Nat.mod_lt (r i) hl
    have lj := Nat.mod_lt (r j) hl
    have ll : L = b/128+1 := rfl
    omega
  let u := j-i
  let v := q j-q i
  have hu : 1 ≤ u ∧ u ≤ 128 := by unfold u; omega
  have e : u*c + r i = v*b + r j := by
    have g : q i ≤ q j := Nat.div_le_div_right (Nat.mul_le_mul_right c h.le)
    have hi' := er i
    have hj' := er j
    rw [show j*c = i*c + u*c by rw [← add_mul,show i+u=j by unfold u;omega]] at hj'
    have t : b*q j = b*q i + v*b := by
      rw [mul_comm v,← mul_add,show q i+v=q j by unfold v;omega]
    omega
  have ct : v+b < c+u := by
    by_contra! contra
    have m := Nat.mul_le_mul_right b contra
    have z : (b : ℤ) - u ≤ ((b : ℤ) - u)*(c-b) := by
      exact le_mul_of_one_le_right (by omega) (by omega)
    have zz : (b : ℤ) * c + (u:ℤ)*b + u ≥ (b : ℤ)*b + (u:ℤ)*c + b := by nlinarith only [z]
    have gg : b*b + u*c + b ≤ b*c + u*b + u := by exact_mod_cast zz
    rw [add_mul,add_mul] at m
    rw [mul_comm c b] at m
    omega
  exact ⟨u,v,hu.1,hu.2,by omega,by omega,by omega,by omega⟩

private theorem ordered (b c u v : ℕ) (hb : 700000 < b) (hu : 1 ≤ u) (hh : u ≤ 128)
    (hv : v < c) (h₁ : u*c ≤ v*b + b/128) (h₂ : v*b ≤ u*c + b/128)
    (i j x y : ℕ) (hj : j ≤ 64) (hy : y ≤ 64) (lt : i*u+j*v < x*u+y*v) :
    i*(b-u)+j*(c-v)+2688 ≤ x*(b-u)+y*(c-v) := by
  have eq (a d : ℕ) :
      u*(a*(b-u)+d*(c-v)) + d*(v*b) = (a*u+d*v)*(b-u) + d*(u*c) := by
    have s : b = b-u+u := by omega
    have t : c = c-v+v := by omega
    conv_lhs => rhs; rhs; rhs; rw [s]
    conv_rhs => rhs; rhs; rhs; rw [t]
    ring
  have h := Nat.mul_le_mul_right (b-u) (show i*u+j*v+1 ≤ x*u+y*v from lt)
  rw [add_mul, one_mul] at h
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add]
  have e₁ := eq i j
  have e₂ := eq x y
  rcases le_total (u*c) (v*b) with hle | hle
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hle
    have z := Nat.mul_le_mul hy (show r ≤ b/128 by omega)
    rw [hr,mul_add j (u*c) r] at e₁
    rw [hr,mul_add y (u*c) r] at e₂
    omega
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hle
    have z := Nat.mul_le_mul hj (show r ≤ b/128 by omega)
    rw [hr,mul_add j (v*b) r] at e₁
    rw [hr,mul_add y (v*b) r] at e₂
    omega

private abbrev Idx := (Σ _ : ℕ, ℕ)
private def grid (m : ℕ) : Finset Idx :=
  (range (m+1)).sigma (fun i => range (i+1))
private def coef (a m : ℕ) (z : Idx) :=
  m.choose z.1 * z.1.choose z.2 * (1+2^a)^(m-z.1)
private def loc (b c : ℕ) (z : Idx) := z.2*b + (z.1-z.2)*c

private theorem expand (a b c m : ℕ) :
    (1+2^a+2^b+2^c)^m = value (grid m) (coef a m) (loc b c) := by
  simp only [value,grid,coef,loc,sum_sigma]
  rw [show 1+2^a+2^b+2^c = (2^b+2^c)+(1+2^a) by omega,add_pow]
  refine sum_congr rfl fun i hi => ?_
  rw [add_pow,sum_mul,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  simp only [Nat.cast_id,pow_add,pow_mul']
  ring

private theorem budget (a m : ℕ) (ha : a < 42) (hm : m ≤ 64) :
    ∑ z ∈ grid m, coef a m z < 2^2688 := by
  have eq := expand a 0 0 m
  simp only [value,loc,mul_zero,add_zero,pow_zero,mul_one] at eq
  rw [← eq]
  have u : 2^a ≤ 2^41 := Nat.pow_le_pow_right (by decide) (by omega)
  have v : 1+2^a+1+1 < 2^42 := by omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by positivity) hm)
    (by rw [show 2688 = 42*64 by decide,pow_mul]; exact Nat.pow_lt_pow_left v (by decide))

private theorem compress (a b c u v m : ℕ) (ha : a < 42) (hm : m ≤ 64)
    (hb : 700000 < b) (hu : 1 ≤ u) (hh : u ≤ 128) (hv : v < c)
    (h₁ : u*c ≤ v*b + b/128) (h₂ : v*b ≤ u*c + b/128) :
    wt ((1+2^a+2^b+2^c)^m) = wt ((1+2^a+2^(b-u)+2^(c-v))^m) := by
  rw [expand,expand]
  have h : loc b c = fun z => loc (b-u) (c-v) z + loc u v z := by
    funext z
    unfold loc
    rw [add_add_add_comm (z.2*(b-u)),← mul_add,← mul_add,Nat.sub_add_cancel (by omega : u ≤ b),
      Nat.sub_add_cancel hv.le]
  rw [h]
  apply translate _ _ _ _ 2688 (budget a m ha hm)
  intro i hi j hj
  simp only [grid,mem_sigma,mem_range] at hi hj
  exact ordered b c u v hb hu hh hv h₁ h₂ i.2 (i.1-i.2) j.2 (j.1-j.2) (by omega) (by omega)

private theorem separate (v : ℕ → ℕ) (k n : ℕ) (hv : ∀ i < n, v i < 2^k) :
    wt (∑ i ∈ range n, v i * 2^(i*k)) = ∑ i ∈ range n, wt (v i) := by
  induction n generalizing v with
  | zero => simp [wt]
  | succ n ih =>
    have h : (∑ i ∈ range n, v (i+1) * 2^((i+1)*k)) =
        2^k * ∑ i ∈ range n, v (i+1) * 2^(i*k) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [add_mul, one_mul, pow_add]
      ring
    rw [sum_range_succ',sum_range_succ' (fun i => wt (v i)),h,
      zero_mul,pow_zero,mul_one,add_comm _ (v 0),splitWeight _ _ _ (hv 0 (by omega)),
      add_comm (wt (v 0))]
    exact congrArg (· + wt (v 0)) (ih (fun i => v (i+1)) (fun i hi => hv _ (by omega)))

private def row (a b m i : ℕ) := m.choose i * (1+2^a+2^b)^(m-i)

private theorem wide (a b c m : ℕ) (ha : 4 ≤ a) (hab : a < b)
    (hc : (b+2)*64 ≤ c) (hm : m ≤ 64) :
    wt ((1+2^a+2^b+2^c)^m) = ∑ i ∈ range (m+1), wt (row a b m i) := by
  have h (d : ℕ) : (1+2^a+2^b+2^d)^m =
      ∑ i ∈ range (m+1), row a b m i * 2^(i*d) := by
    rw [add_comm _ (2^d),add_pow]
    refine sum_congr rfl fun i hi => ?_
    simp only [row,Nat.cast_id,pow_mul']
    ring
  rw [h c]
  apply separate
  intro i hi
  have s := h 0
  simp only [mul_zero,pow_zero,mul_one] at s
  have p : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) hab.le
  have r : 2^2 ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
  have u : 1+2^a+2^b+1 < 2^(b+2) := by rw [pow_add]; omega
  calc
    _ ≤ ∑ j ∈ range (m+1), row a b m j :=
      single_le_sum (f := row a b m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    _ = _ := s.symm
    _ ≤ (1+2^a+2^b+1)^64 := Nat.pow_le_pow_right (by positivity) hm
    _ < (2^(b+2))^64 := Nat.pow_lt_pow_left u (by decide)
    _ ≤ 2^c := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hc

/-- The bounded overlapping region. -/
def H1 : Prop := ∀ a b c : ℕ, 4 ≤ a → a < 42 → a < b → b ≤ 700000 →
  b < c → c < (b+2)*64 → ∃ m : ℕ, 0 < m ∧ m ≤ 64 ∧ Odd (wt ((1+2^a+2^b+2^c)^m))

/-- When the last bit is isolated only binomial row weights remain. -/
def H2 : Prop := ∀ a b : ℕ, 4 ≤ a → a < 42 → a < b → b ≤ 700000 →
  ∃ m : ℕ, 0 < m ∧ m ≤ 64 ∧ Odd (∑ i ∈ range (m+1), wt (row a b m i))

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1_H1_R1_H2_R1.H1 := by
  intro near far a b c ha ha' ab bc
  suffices ∃ m : ℕ, 0 < m ∧ m ≤ 64 ∧ Odd (wt ((1+2^a+2^b+2^c)^m)) by
    obtain ⟨m,hm,_,ho⟩ := this
    exact ⟨m,hm,ho⟩
  induction b using Nat.strong_induction_on generalizing c with
  | h b ih =>
    by_cases sm : b ≤ 700000
    · by_cases w : (b+2)*64 ≤ c
      · obtain ⟨m,pm,hm,ho⟩ := far a b ha ha' ab sm
        exact ⟨m,pm,hm,by rw [wide a b c m ha ab w hm]; exact ho⟩
      exact near a b c ha ha' ab sm bc (by omega)
    obtain ⟨u,v,hu,hh,hv,lt,h₁,h₂⟩ := approx b c (by omega) bc
    obtain ⟨m,pm,hm,ho⟩ := ih (b-u) (by omega) (c-v) (by omega) lt
    refine ⟨m,pm,hm,?_⟩
    rw [compress a b c u v m ha' hm (by omega) hu hh hv h₁ h₂]
    exact ho

end
end OMA.R_oeis_a178253_R1_H1_R1_H2_R1_H1_R1

