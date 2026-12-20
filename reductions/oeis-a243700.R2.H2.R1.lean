import OMAReductions.R_oeis_a243700_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a243700_R2_H2_R1
open OMA.S_oeis_a243700

open Finset Filter

/-- Location of compatible pairs in the image of a strict prefix. -/
def H1 : Prop :=
  ∀ a, IsA243700 a → ∀ᶠ n : ℕ in atTop,
    let V := (Icc 1 (n-1)).image a
    n ∈ V → ∀ x, n < x → x ≤ 2*n →
      n ∣ (∑ k ∈ Icc 1 (n-1), a k) + x → x ∈ V → x+n ∈ V → 10*x ≤ 17*n

/-- No full compatible progression of three slots in that image. -/
def H2 : Prop :=
  ∀ a, IsA243700 a → ∀ᶠ n : ℕ in atTop,
    let V := (Icc 1 (n-1)).image a
    n ∈ V → ∀ x, n < x → x ≤ 2*n →
      n ∣ (∑ k ∈ Icc 1 (n-1), a k) + x → x ∈ V → x+n ∈ V → x+2*n ∉ V

/-- Adapted from A243700Greedy.le_of_fresh_large in the parent R2
(PR #181967 by @bouchetcyril-commits, cf. @perturbedmuffin #596848).
Here n may already have occurred. The extra boundary divisibility
is checked at the end of the modified prefix. -/
lemma le_of_fresh_compatible {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (hcompat : n ∣ (∑ k ∈ Finset.Icc 1 (n-1), a k) + t)
    (ht : n < t)
    (htfree : ∀ k, 1 ≤ k → k < n → a k ≠ t) :
    a n ≤ t := by
  classical
  rcases ha.1 with ⟨ha0, ha1, hapos, hainj, hadiv⟩
  let c : ℕ → ℕ := fun k => if k < n then a k else t
  let S : ℕ := ∑ k ∈ Finset.Icc 1 n, c k
  let D : ℕ := S + 1
  let b : ℕ → ℕ := fun k =>
    if k ≤ n then c k else
    if k = n + 1 then n * D + 1 else (2 * k - n - 1) * D
  have hD : D = S + 1 := rfl
  have hDpos : 0 < D := by omega
  have hcpos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ c k := by
    dsimp [c]
    split
    · exact hapos k hk
    · omega
  have hcS {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : c k ≤ S := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  have htS : t ≤ S := by
    simpa [c] using hcS (k := n) (by omega) le_rfl
  have hnS : n < S := ht.trans_le htS
  have hbsmall {k : ℕ} (hk : k ≤ n) : b k = c k := by simp [b, hk]
  have hback {k : ℕ} (hk : k < n) : b k = a k := by
    simp [b, hk.le, c, hk]
  have hbnt : b n = t := by simp [b, c]
  have hbfirst : b (n + 1) = n * D + 1 := by simp [b]
  have hbnext {k : ℕ} (hk : n + 1 < k) : b k = (2 * k - n - 1) * D := by
    simp [b, show ¬k ≤ n by omega, show k ≠ n + 1 by omega]
  have hblarge {k : ℕ} (hk : n < k) : S < b k := by
    by_cases hfirst : k = n + 1
    · rw [hfirst, hbfirst]
      have hmul := Nat.mul_le_mul_right D (show 1 ≤ n by omega)
      simp only [one_mul] at hmul
      omega
    · rw [hbnext (by omega)]
      have hcoeff : 1 ≤ 2 * k - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      simp only [one_mul] at hmul
      omega
  have hbtail {i j : ℕ} (hi : n < i) (hij : i < j) : b i < b j := by
    by_cases hfirst : i = n + 1
    · rw [hfirst, hbfirst, hbnext (by omega)]
      have hcoeff : n + 3 ≤ 2 * j - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      nlinarith
    · rw [hbnext (by omega), hbnext (by omega)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hDpos
  have hcinj {i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (hi : i ≤ n) (hj : j ≤ n) (heq : c i = c j) : i = j := by
    by_cases hil : i < n
    · by_cases hjl : j < n
      · exact hainj i j hi1 hj1 (by simpa [c, hil, hjl] using heq)
      · have hjn : j = n := by omega
        subst j
        exact False.elim (htfree i hi1 hil (by simpa [c, hil] using heq))
    · have hin : i = n := by omega
      subst i
      by_cases hjl : j < n
      · exact False.elim (htfree j hj1 hjl (by simpa [c, hjl] using heq.symm))
      · omega
  have hbpos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ b k := by
    by_cases hkn : k ≤ n
    · rw [hbsmall hkn]
      exact hcpos hk
    · have := hblarge (show n < k by omega)
      omega
  have hbinj (i j : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (heq : b i = b j) : i = j := by
    by_cases hi : i ≤ n
    · by_cases hj : j ≤ n
      · exact hcinj hi1 hj1 hi hj (by simpa only [hbsmall hi, hbsmall hj] using heq)
      · have his := hcS hi1 hi
        have hjs := hblarge (show n < j by omega)
        rw [hbsmall hi] at heq
        omega
    · by_cases hj : j ≤ n
      · have hjs := hcS hj1 hj
        have his := hblarge (show n < i by omega)
        rw [hbsmall hj] at heq
        omega
      · rcases lt_trichotomy i j with hij | hij | hij
        · have := hbtail (show n < i by omega) hij
          omega
        · exact hij
        · have := hbtail (show n < j by omega) hij
          omega
  have hprefix : (∑ k ∈ Finset.Icc 1 n, b k) = S := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hbsmall (Finset.mem_Icc.mp hk).2
  have hsum : ∀ j, n + 1 ≤ j →
      (∑ k ∈ Finset.Icc 1 j, b k) = j * (j - n) * D := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hprefix, hbfirst]
        rw [show n + 1 - n = 1 by omega]
        dsimp [D]
        ring
    | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih, hbnext (by omega)]
        rw [show j + 1 - n = (j - n) + 1 by omega,
          show 2 * (j + 1) - n - 1 = j + (j - n) + 1 by omega]
        ring
  have hdivtail (j : ℕ) (hj : n < j) : j ∣ ∑ k ∈ Finset.Icc 1 j, b k := by
    rw [hsum j (by omega)]
    exact ⟨(j - n) * D, by ring⟩
  have hbvalid : IsValidA243700 b := by
    refine ⟨?_, ?_, hbpos, hbinj, ?_⟩
    · rw [hback (by omega : 0 < n)]
      exact ha0
    · rw [hback (by omega : 1 < n)]
      exact ha1
    · intro k hk
      by_cases hlarge : n < b k
      · exact hdivtail (b k) hlarge
      · have hkn : k ≤ n := by
          by_contra h
          have := hblarge (show n < k by omega)
          omega
        have hklt : k < n := by
          by_contra h
          have he : k = n := by omega
          rw [he, hbnt] at hlarge
          exact hlarge ht
        by_cases hekn : a k = n
        · have hpref : (∑ j ∈ Finset.Icc 1 (n-1), b j) =
              ∑ j ∈ Finset.Icc 1 (n-1), a j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hback (by have := (Finset.mem_Icc.mp hj).2; omega)
          have hs : n-1+1=n := by omega
          have hadd := Finset.sum_Icc_succ_top (f := b) (by omega : 1 ≤ n-1+1)
          rw [hs,hpref,hbnt] at hadd
          rw [hback hklt,hekn,hadd]
          exact hcompat
        have haklt : a k < n := by
          rw [hback hklt] at hlarge
          omega
        have heq : (∑ j ∈ Finset.Icc 1 (a k), b j) =
            ∑ j ∈ Finset.Icc 1 (a k), a j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hback (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 haklt)
        rw [hback hklt, heq]
        exact hadiv k hk
  by_contra hnot
  have hta : t < a n := by omega
  rcases ha.2 b hbvalid with heq | ⟨m, hm, hprev, hlt⟩
  · have := congrFun heq n
    rw [hbnt] at this
    omega
  · by_cases hmn : m < n
    · rw [hback hmn] at hlt
      exact (lt_irrefl _ hlt)
    · by_cases he : m = n
      · subst m
        rw [hbnt] at hlt
        omega
      · have heq := hprev n (by omega) (by omega)
        rw [hbnt] at heq
        omega



theorem freeBound {a : ℕ → ℕ} (ha : IsA243700 a) {n : ℕ} (hn : 2 ≤ n)
    (hf : n ∉ (Icc 1 (n-1)).image a) : a n ≤ 2*n := by
  let V := (Icc 1 (n-1)).image a
  have hfresh {t} (ht : t ∉ V) : ∀ k, 1 ≤ k → k < n → a k ≠ t := by
    intro k hk hkn he
    exact ht (mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,he⟩)
  have hc : V.card < (Ioc n (2*n)).card := by
    have hle : V.card ≤ (Icc 1 (n-1)).card := card_image_le
    rw [Nat.card_Icc] at hle
    rw [Nat.card_Ioc]
    omega
  have hns : ¬ Ioc n (2*n) ⊆ V := fun h => hc.not_ge (card_le_card h)
  obtain ⟨t,ht,hv⟩ := not_subset.mp hns
  obtain ⟨h1,h2⟩ := mem_Ioc.mp ht
  exact (A243700Greedy.le_of_fresh_large ha hn (hfresh hf) h1 (hfresh hv)).trans h2

theorem main : H1 → H2 → OMA.R_oeis_a243700_R2.H2 := by
  intro h1 h2 a ha
  filter_upwards [h1 a ha, h2 a ha, eventually_ge_atTop 2] with n hl hu hn
  let V := (Icc 1 (n-1)).image a
  let S := ∑ k ∈ Icc 1 (n-1), a k
  have bound : 10*a n ≤ 37*n := by
    by_cases he : n ∈ V
    · let x := 2*n-S%n
      have hr := Nat.mod_lt S (show 0 < n by omega)
      have hnx : n < x := by unfold x; omega
      have hx2 : x ≤ 2*n := by unfold x; omega
      have hx : n ∣ S+x := by
        refine ⟨S/n+2,?_⟩
        rw [Nat.mul_add]
        have := Nat.mod_add_div S n
        unfold x
        omega
      have step : ∀ t, n < t → n ∣ S+t → t ∉ V → a n ≤ t := by
        intro t ht hd hf
        apply le_of_fresh_compatible ha hn hd ht
        intro k hk hkn heq
        exact hf (mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,heq⟩)
      by_cases v1 : x ∈ V
      · have hxn : n ∣ S+(x+n) := by
          rw [← add_assoc]
          exact dvd_add hx (dvd_refl n)
        by_cases v2 : x+n ∈ V
        · have hloc := hl he x hnx hx2 hx v1 v2
          have hlast := hu he x hnx hx2 hx v1 v2
          have hxl : n ∣ S+(x+2*n) := by
            rw [← add_assoc]
            exact dvd_add hx (dvd_mul_left n 2)
          have := step (x+2*n) (by omega) hxl hlast
          omega
        · have := step (x+n) (by omega) hxn v2
          omega
      · have := step x hnx hx v1
        omega
    · have := freeBound ha hn he
      omega
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ)<10), mul_comm (a n : ℝ)]
  exact_mod_cast bound

end OMA.R_oeis_a243700_R2_H2_R1

