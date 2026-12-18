import OMAReductions.R_oeis_a261301_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a261301_R1_H2_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a261301
open scoped Classical
noncomputable section


-- Keep the diagonal j+a(j) constant up to the first large gcd.
private lemma move {j : ℕ} (hj : 0 < j) (p : 0 < a j) :
    a (j+1) + Nat.gcd (a j) j = a j := by
  have le := Nat.le_of_dvd p (Nat.gcd_dvd_left (a j) j)
  rw [a, if_neg hj.ne', ← Int.ofNat_sub le]
  exact Nat.sub_add_cancel le

private lemma cover {r i : ℕ} (pos : ∀ j ∈ Ioc r i, 0 < a j)
    (last : 1 < Nat.gcd (a i) i) :
    let J := (Ioc r i).filter fun u => 1 < Nat.gcd (a u) u
    i-r ≤ ∑ u ∈ J, Nat.gcd (a u) u := by
  intro J
  let B := fun u => Ioc (u - Nat.gcd (a u) u) u
  have sub : Ioc r i ⊆ J.biUnion B := by
    intro j hj
    obtain ⟨rj,ji⟩ := mem_Ioc.mp hj
    let S := (Icc j i).filter fun u => 1 < Nat.gcd (a u) u
    have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨ji,le_rfl⟩,last⟩⟩
    let u := S.min' ne
    have hu : u ∈ S := S.min'_mem ne
    obtain ⟨h,large⟩ := mem_filter.mp hu
    obtain ⟨ju,ui⟩ := mem_Icc.mp h
    refine mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_Ioc.mpr ⟨rj.trans_le ju,ui⟩,large⟩,
      mem_Ioc.mpr ⟨?_,ju⟩⟩
    have unit (v : ℕ) (lo : j ≤ v) (hi : v < u) : Nat.gcd (a v) v = 1 := by
      have pp := pos v (mem_Ioc.mpr ⟨by omega,by omega⟩)
      have gp := Nat.gcd_pos_of_pos_left v pp
      by_contra bad
      exact hi.not_ge (S.min'_le v (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨lo,by omega⟩,by omega⟩))
    have diag (v : ℕ) (lo : j ≤ v) (hi : v ≤ u) : a v + v = a j + j := by
      induction v, lo using Nat.le_induction with
      | base => rfl
      | succ v hv ih =>
        have mv := move (show 0 < v by omega)
          (pos v (mem_Ioc.mpr ⟨by omega,by omega⟩))
        rw [unit v hv (by omega)] at mv
        have := ih (by omega)
        omega
    let g := Nat.gcd (a u) u
    have gu : g ∣ u := Nat.gcd_dvd_right _ _
    have gv : g ∣ a u := Nat.gcd_dvd_left _ _
    by_contra! bad
    change j ≤ u-g at bad
    have eq : a (u-g) = a u + g := by
      have d := diag (u-g) bad (by omega)
      have d' := diag u ju le_rfl
      omega
    have dvd : g ∣ Nat.gcd (a (u-g)) (u-g) :=
      Nat.dvd_gcd (by rw [eq]; exact dvd_add gv dvd_rfl) (Nat.dvd_sub gu dvd_rfl)
    rw [unit _ bad (by change 1 < g at large; omega), Nat.dvd_one] at dvd
    exact large.ne dvd.symm
  have h := (card_le_card sub).trans (card_biUnion_le)
  rw [Nat.card_Ioc] at h
  exact h.trans (sum_le_sum fun u _ => by dsimp [B]; rw [Nat.card_Ioc]; omega)

/-- A frequency bound within a positive excursion starting after a large zero. -/
def H1 : Prop :=
  ∀ r i : ℕ, 1500 ≤ r → a r = 0 → r < i → (∀ j ∈ Ioc r i, 0 < a j) →
    6 * ((Ioc r i).filter fun j => 1 < Nat.gcd (a j) j).card ≤ r.sqrt

/-- A size bound for individual jumps in such an excursion. -/
def H2 : Prop :=
  ∀ r j : ℕ, 1500 ≤ r → a r = 0 → r < j → (∀ v ∈ Ioc r j, 0 < a v) →
    Nat.gcd (a j) j ≤ 2*r.sqrt

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a261301_R1_H2_R1_H2_R1.H1 := by
  intro freq size i k hi hk hg ha big cut
  let Z := (Icc 1 i).filter fun j => a j = 0
  have ne : Z.Nonempty := ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩⟩
  let r := Z.max' ne
  have mem : r ∈ Z := Z.max'_mem ne
  obtain ⟨h,zero⟩ := mem_filter.mp mem
  obtain ⟨rp,ri⟩ := mem_Icc.mp h
  have lt : r < i := lt_of_le_of_ne ri (by intro e; rw [e] at zero; omega)
  have pos (v : ℕ) (hv : v ∈ Ioc r i) : 0 < a v := by
    obtain ⟨lo,up⟩ := mem_Ioc.mp hv
    by_contra! bad
    exact lo.not_ge (Z.le_max' v (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,up⟩,by omega⟩))
  let g := fun j => Nat.gcd (a j) j
  have cost (v : ℕ) (lo : r ≤ v) (up : v ≤ i) :
      a (v+1) + (∑ j ∈ Ioc r v, g j) = r := by
    induction v, lo using Nat.le_induction with
    | base => rw [a, if_neg (by omega), zero]; simp
    | succ v hv ih =>
      rw [sum_Ioc_succ_top hv]
      have mv := move (show 0 < v+1 by omega)
        (pos (v+1) (mem_Ioc.mpr ⟨by omega,up⟩))
      change a (v+1+1) + g (v+1) = a (v+1) at mv
      have := ih (by omega)
      omega
  have tot := cost i ri le_rfl
  have low : ∑ j ∈ Ioc r i, (1:ℕ) ≤ ∑ j ∈ Ioc r i, g j :=
    sum_le_sum fun j hj => Nat.gcd_pos_of_pos_left j (pos j hj)
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Ioc] at low
  have mv := move (show 0 < i by omega) (pos i (mem_Ioc.mpr ⟨lt,le_rfl⟩))
  have hr : 1500 ≤ r := by omega
  let J := (Ioc r i).filter fun j => 1 < g j
  have lim : 6*J.card ≤ r.sqrt := freq r i hr zero lt pos
  have mass : 3*(∑ j ∈ J, g j) ≤ r := by
    have le : (∑ j ∈ J, g j) ≤ ∑ _j ∈ J, 2*r.sqrt := by
      apply sum_le_sum
      intro j hj
      obtain ⟨lo,up⟩ := mem_Ioc.mp (mem_filter.mp hj).1
      exact size r j hr zero lo fun v hv => pos v (mem_Ioc.mpr
        ⟨(mem_Ioc.mp hv).1,(mem_Ioc.mp hv).2.trans up⟩)
    rw [sum_const, smul_eq_mul] at le
    nlinarith [Nat.le_sqrt.mp (le_refl r.sqrt), Nat.mul_le_mul_right r.sqrt lim]
  have span : i-r ≤ ∑ j ∈ J, g j := cover pos (by omega)
  have high : (∑ j ∈ Ioc r i, g j) ≤ i-r + ∑ j ∈ J, g j := by
    calc
      _ ≤ ∑ j ∈ Ioc r i, (1 + if 1 < g j then g j else 0) :=
        sum_le_sum fun j _ => by split <;> omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, Nat.card_Ioc]
  by_contra np
  have sq := Nat.minFac_sq_le_self (show 0 < i + 1 + k*3 by omega) np
  have l : r ≤ 3*(k*3) := by omega
  have b : i + 1 + k*3 ≤ 2*r+1 := by omega
  nlinarith [Nat.pow_le_pow_left cut.le 2, Nat.mul_self_le_mul_self l]

end
end OMA.R_oeis_a261301_R1_H2_R1_H2_R1_H1_R1
