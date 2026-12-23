import OMAStatements.S_oeis_a330920
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a330920_R1
open Finset OMA.S_oeis_a330920
open scoped Classical
noncomputable section

open Filter Function

-- Products use a common denominator 20. The two local growth bounds
-- above the checked initial range are 4/20 and 25/20.
def H1 : Prop :=
  let T := (fun n : ℕ => if 5 ∣ n then n / 5 else n + n/5 + 1)
  ∀ C : ℕ, ∀ᶠ j : ℕ in atTop,
    C * ((Icc 1 (16^j)).filter fun n =>
      20^(800*j) < 16^j * ∏ i ∈ range (800*j),
        (if 5 ∣ T^[i] n then 4 else 25 : ℕ)).card ≤ 2^j

-- Expansion inside one bounded scale, independent of any stopping condition.
-- Multiples of six have only the trivial inverse branch and are omitted.
def H2 : Prop :=
  let T := (fun n : ℕ => if 5 ∣ n then n / 5 else n + n/5 + 1)
  ∃ r d : ℕ, 1 ≤ r ∧ ∀ y : ℕ, 16 ≤ y → ¬ 6 ∣ y →
    2^r ≤ ((Icc 1 (16^r*y)).filter fun x => ¬ 6 ∣ x ∧ T^[d] x = y).card

set_option maxRecDepth 4096 in
lemma small (n : ℕ) (hp : 1 ≤ n) (hn : n < 16) : ∃ k, f^[k] n = 1 := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨31, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨29, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨27, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨25, by decide⟩
  · exact ⟨6, by decide⟩

lemma advance (T : ℕ → ℕ) (ht : T = (fun n : ℕ => if 5 ∣ n then n / 5 else n + n/5 + 1)) (x : ℕ)
    (hp : 0 < x) (bad : ∀ k, f^[k] x ≠ 1) (d : ℕ) :
    16 ≤ T^[d] x ∧ ∀ k, f^[k] (T^[d] x) ≠ 1 := by
  have above (y : ℕ) (hy : 0 < y) (h : ∀ k, f^[k] y ≠ 1) : 16 ≤ y := by
    by_contra! lt
    obtain ⟨u,hu⟩ := small y hy lt
    exact h u hu
  induction d with
  | zero => exact ⟨above x hp bad, bad⟩
  | succ d ih =>
    rw [iterate_succ_apply']
    let y := T^[d] x
    have hy : 16 ≤ y := ih.1
    have pos : 0 < T y := by rw [ht]; dsimp; split <;> omega
    have step : ∀ k, f^[k] (T y) ≠ 1 := by
      intro k
      by_cases h : 5 ∣ y
      · have hx : T y = f y := by rw [ht]; simp [f,h]
        rw [hx]; exact ih.2 (k+1)
      · have hx : T y = f (f y) := by
          rw [ht]; simp only [f, if_neg h]
          split <;> omega
        rw [hx]; exact ih.2 (k+2)
    exact ⟨above _ pos step, step⟩

lemma mass (T : ℕ → ℕ) (ht : T = (fun n : ℕ => if 5 ∣ n then n / 5 else n + n/5 + 1)) (x : ℕ)
    (hp : 0 < x) (bad : ∀ k, f^[k] x ≠ 1) (d : ℕ) :
    20^d * T^[d] x ≤ x * ∏ i ∈ range d, (if 5 ∣ T^[i] x then 4 else 25 : ℕ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let a := if 5 ∣ T^[d] x then 4 else 25
    have h : 20 * T (T^[d] x) ≤ T^[d] x * a := by
      have hy := (advance T ht x hp bad d).1
      have hx := congrFun ht (T^[d] x)
      rw [hx]
      unfold a; split <;> omega
    rw [iterate_succ_apply', pow_succ, prod_range_succ]
    calc
      _ = 20^d * (20 * T (T^[d] x)) := by ring
      _ ≤ 20^d * (T^[d] x * a) := Nat.mul_le_mul_left _ h
      _ = 20^d * T^[d] x * a := by ring
      _ ≤ _ := by rw [← mul_assoc x]; exact Nat.mul_le_mul_right _ ih

set_option maxHeartbeats 1800000 in
-- Perron-type lower weights for the two inverse branches.  The second
-- table is the minimum of the first on each residue class modulo six.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
lemma weights : ∃ w : ℕ → ℕ, (∀ y, w y ≤ 179) ∧ (∀ y, 6 ∣ y → w y = 0) ∧
    (∀ y, ¬ 6 ∣ y → 31 ≤ w y) ∧
    ∀ y, 29*w y ≤ 20*(w (5*y) + if 2 ≤ y%6 then w (5*y/6) else 0) := by
  let v : List ℕ := [0,66,121,122,139,97,0,44,95,67,145,70,
    0,31,118,84,86,86,0,35,136,117,83,51,0,59,102,179,116,45,0,48,124,126,127,64]
  let a : List ℕ := [0,31,95,67,83,45]
  let w := fun y : ℕ => v[y%36]?.getD 0
  let m := fun y : ℕ => a[y%6]?.getD 0
  have tab : ∀ i : Fin 36, w i ≤ 179 ∧ (i.val%6 = 0 → w i = 0) ∧
      (i.val%6 ≠ 0 → 31 ≤ w i) ∧ m i ≤ w i ∧
      29*w i ≤ 20*(w (5*i.val) + if 2 ≤ i.val%6 then m (5*i.val/6) else 0) := by
    unfold w m v a
    decide +kernel
  have all (y : ℕ) : w y ≤ 179 ∧ (6 ∣ y → w y = 0) ∧
      (¬ 6 ∣ y → 31 ≤ w y) ∧ m y ≤ w y ∧
      29*w y ≤ 20*(w (5*y) + if 2 ≤ y%6 then m (5*y/6) else 0) := by
    have hh := tab ⟨y%36,by omega⟩
    dsimp only at hh
    rw [show w (y%36) = w y by unfold w; rw [Nat.mod_mod],
        show m (y%36) = m y by unfold m; rw [show y%36%6 = y%6 by omega],
        show w (5*(y%36)) = w (5*y) by unfold w; rw [show 5*(y%36)%36 = 5*y%36 by omega],
        show m (5*(y%36)/6) = m (5*y/6) by unfold m; rw [show 5*(y%36)/6%6 = 5*y/6%6 by
          rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (5*y),
            show 5*(y%36)%(6*6) = 5*y%(6*6) by omega]],
        show y%36%6 = y%6 by omega] at hh
    rw [Nat.dvd_iff_mod_eq_zero]
    exact hh
  refine ⟨w,fun y => (all y).1,fun y => (all y).2.1,fun y => (all y).2.2.1,?_⟩
  intro y
  apply (all y).2.2.2.2.trans
  gcongr
  split
  · exact (all _).2.2.2.1
  · exact le_rfl

-- M is the fixed cutoff. Even when a preimage exceeds it, its loss
-- is covered by the first moment, which grows by at most six per step.
set_option maxHeartbeats 350000 in
lemma expansion : H2 := by
  obtain ⟨w,cap,van,low,step⟩ := weights
  let T := fun n : ℕ => if 5 ∣ n then n / 5 else n + n/5 + 1
  refine ⟨90,173,by decide,?_⟩
  intro y hy hgood
  let M := 16^90*y
  let F := fun (d z : ℕ) => (Icc 1 M).filter fun x => ¬ 6 ∣ x ∧ T^[d] x = z
  have bound (d z : ℕ) (hz : 0 < z) :
      29^d*M*w z ≤ 20^d*179*(M*(F d z).card + 6^d*z) := by
    induction d generalizing z with
    | zero =>
      simp only [pow_zero,one_mul]
      by_cases dv : 6 ∣ z
      · simp [van z dv]
      have up := Nat.mul_le_mul_left M (cap z)
      by_cases b : z ≤ M
      · have mem : z ∈ F 0 z := mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,b⟩,dv,rfl⟩
        have x := Nat.mul_le_mul_left M (show 1 ≤ (F 0 z).card from card_pos.mpr ⟨z,mem⟩)
        linarith
      · have x := Nat.zero_le (M*(F 0 z).card)
        linarith
    | succ d ih =>
      have a := ih (5*z) (by omega)
      have sub (u : ℕ) (hu : T u = z) : F d u ⊆ F (d+1) z := by
        intro x hx
        obtain ⟨hi,dv,eq⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hi,dv,by rw [iterate_succ_apply',eq,hu]⟩
      have left := sub (5*z) (by unfold T; split <;> omega)
      have g := Nat.mul_le_mul_left (29^d*M) (step z)
      rw [pow_succ,pow_succ,pow_succ]
      by_cases ok : 2 ≤ z%6
      · rw [if_pos ok] at g
        have right := sub (5*z/6) (by unfold T; split <;> omega)
        have dis : Disjoint (F d (5*z)) (F d (5*z/6)) := by
          rw [disjoint_left]
          intro x hx hx'
          have h := (mem_filter.mp hx).2.2
          have h' := (mem_filter.mp hx').2.2
          omega
        have c := card_le_card (union_subset left right)
        rw [card_union_of_disjoint dis] at c
        have z2 := ok.trans (Nat.mod_le z 6)
        have b := ih (5*z/6) (by omega)
        have t := Nat.mul_le_mul_left (20^d*179*M) c
        have r := Nat.mul_le_mul_left (20^d*179*6^d) (show 5*z/6 ≤ z by omega)
        linarith only [g,a,b,t,r]
      · rw [if_neg ok] at g
        have t := Nat.mul_le_mul_left (20^d*179*M) (card_le_card left)
        have r := Nat.zero_le (20^d*179*6^d*z)
        linarith only [g,a,t,r]
  change 2^90 ≤ (F 173 y).card
  by_contra! bad
  have goal := (Nat.mul_le_mul_left (29^173*M) (low y hgood)).trans (bound 173 y (by omega))
  have upper := Nat.mul_le_mul_left (20^173*179)
    (Nat.add_le_add_right (Nat.mul_le_mul_left M bad.le) (6^173*y))
  have strict : (20:ℕ)^173*179*(16^90*2^90+6^173) < 29^173*16^90*31 := by decide
  have x := Nat.mul_lt_mul_of_pos_right strict (by omega : 0 < y)
  have done := goal.trans upper
  unfold M at done
  apply x.not_ge
  convert done using 1 <;> ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330920.main := by
  intro h₁ h₂ n hp
  by_contra! bad
  let T := (fun n : ℕ => if 5 ∣ n then n / 5 else n + n/5 + 1)
  obtain ⟨r,d,hr,expand⟩ := h₂
  let S := fun j : ℕ => (Icc 1 (16^j)).filter fun y =>
    ¬ 6 ∣ y ∧ ∀ k, f^[k] y ≠ 1
  have seed : ∃ y, 0 < y ∧ ¬ 6 ∣ y ∧ ∀ k, f^[k] y ≠ 1 := by
    induction n using Nat.strong_induction_on with
    | h x ih =>
      by_cases h : 5 ∣ x
      · apply ih (f x) (by simp only [f, if_pos h]; omega)
          (by simp only [f, if_pos h]; omega)
        exact fun k => bad (k+1)
      · refine ⟨f x,?_,?_,fun k => bad (k+1)⟩ <;> simp only [f, if_neg h] <;> omega
  obtain ⟨y,hy,h6,by'⟩ := seed
  have start : 1 ≤ (S y).card := by
    apply card_pos.mpr
    have h : y ≤ 16^y := (Nat.lt_two_pow_self (n := y)).le.trans (Nat.pow_le_pow_left (by decide) _)
    exact ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,h⟩,h6,by'⟩⟩
  have grow : ∀ j, (S j).card * 2^r ≤ (S (j+r)).card := by
    intro j
    let F := fun z => (Icc 1 (16^r*z)).filter fun x => ¬ 6 ∣ x ∧ T^[d] x = z
    have dis : Set.PairwiseDisjoint (↑(S j)) F := by
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro x ha hb
      exact hab ((mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2)
    have sub : (S j).biUnion F ⊆ S (j+r) := by
      intro x hx
      obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hx
      obtain ⟨hi,_,hzbad⟩ := mem_filter.mp hz
      obtain ⟨lo,hh,he⟩ := mem_filter.mp hxz
      obtain ⟨px,up⟩ := mem_Icc.mp lo
      have high : x ≤ 16^(j+r) := by
        rw [pow_add,mul_comm]
        exact up.trans (Nat.mul_le_mul_left _ (mem_Icc.mp hi).2)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨px,high⟩,hh,?_⟩
      intro k hk
      have rel : ∀ l, ∃ t, T^[l] x = f^[t] x := by
        intro l
        induction l with
        | zero => exact ⟨0,rfl⟩
        | succ l ih =>
          obtain ⟨t,ht⟩ := ih
          rw [iterate_succ_apply',ht]
          by_cases h : 5 ∣ f^[t] x
          · refine ⟨t+1,?_⟩
            rw [iterate_succ_apply']; simp [T,f,h]
          · refine ⟨t+2,?_⟩
            rw [show f^[t+2] x = f (f (f^[t] x)) by rw [iterate_succ_apply',iterate_succ_apply' f t]]
            simp only [T,f,if_neg h]
            split <;> omega
      obtain ⟨t,ht⟩ := rel d
      have zz := he.symm.trans ht
      have unit : ∀ l, ∃ u, f^[u] (f^[l] 1) = 1 := by
        intro l
        induction l with
        | zero => exact ⟨0,rfl⟩
        | succ l ih =>
          obtain ⟨u,hu⟩ := ih
          rw [iterate_succ_apply']
          refine ⟨u+8,?_⟩
          rw [← iterate_succ_apply, show (u+8).succ = 9+u by omega, iterate_add_apply, hu]
          decide
      obtain ⟨u,hu⟩ := unit t
      apply hzbad (u+k)
      rw [zz,iterate_add_apply,← iterate_add_apply f k t, add_comm k t, iterate_add_apply, hk]
      exact hu
    have low : ∑ _ ∈ S j, 2^r ≤ ∑ z ∈ S j, (F z).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hi,hh,hb⟩ := mem_filter.mp hz
      exact expand z (advance T rfl z (mem_Icc.mp hi).1 hb 0).1 hh
    rw [sum_const, smul_eq_mul, ← card_biUnion dis] at low
    exact low.trans (card_le_card sub)
  have many (t : ℕ) : 2^(t*r) ≤ (S (y+t*r)).card := by
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [Nat.succ_mul, ← add_assoc, pow_add]
      exact (Nat.mul_le_mul_right _ ih).trans (grow _)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h₁ (2^y+1))
  let j := y+N*r
  have hn : N ≤ j := by have := Nat.le_mul_of_pos_right N hr; unfold j; omega
  have sub : S j ⊆ ((Icc 1 (16^j)).filter fun x =>
      20^(800*j) < 16^j * ∏ i ∈ range (800*j), (if 5 ∣ T^[i] x then 4 else 25 : ℕ)) := by
    intro x hx
    obtain ⟨hi,_,hb⟩ := mem_filter.mp hx
    obtain ⟨px,ux⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    have big := (advance T rfl x px hb (800*j)).1
    exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity : 0 < (20:ℕ)^(800*j)) (show 1 < T^[800*j] x by omega))
      ((mass T rfl x px hb _).trans (Nat.mul_le_mul_right _ ux))
  have stop : (2^y+1) * 2^(N*r) ≤ 2^j :=
    (Nat.mul_le_mul_left _ ((many N).trans (card_le_card sub))).trans (hN j hn)
  unfold j at stop
  rw [pow_add, add_mul, one_mul] at stop
  have : 0 < 2^(N*r) := by positivity
  omega

end
end OMA.R_oeis_a330920_R1
