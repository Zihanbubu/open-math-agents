import OMAReductions.R_oeis_a346643_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a346643_R1_H2_R1
open Finset OMA.S_oeis_a346643
open scoped Classical
noncomputable section

private theorem small (n : ℕ) (h : n ∈ ([28,52,56,72,152,168,172,228,232,312,392,472,542,552,632,712,788,792,872,952,1032,1112,1192,1272,1342,1352,1432,1452,1512,1592,1640,1672,1752,1832,2152] : List ℕ)) :
    ∃ w x y z, P n w x y z := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,2,0,1, by unfold P; decide⟩
  · exact ⟨4,4,0,1, by unfold P; decide⟩
  · exact ⟨7,0,1,1, by unfold P; decide⟩
  · exact ⟨8,2,0,0, by unfold P; decide⟩
  · exact ⟨12,2,0,0, by unfold P; decide⟩
  · exact ⟨6,8,0,1, by unfold P; decide⟩
  · exact ⟨10,6,0,0, by unfold P; decide⟩
  · exact ⟨14,4,0,0, by unfold P; decide⟩
  · exact ⟨14,4,0,1, by unfold P; decide⟩
  · exact ⟨16,2,2,0, by unfold P; decide⟩
  · exact ⟨0,14,0,0, by unfold P; decide⟩
  · exact ⟨20,6,0,0, by unfold P; decide⟩
  · exact ⟨21,7,1,0, by unfold P; decide⟩
  · exact ⟨6,16,0,1, by unfold P; decide⟩
  · exact ⟨25,0,1,1, by unfold P; decide⟩
  · exact ⟨8,18,0,0, by unfold P; decide⟩
  · exact ⟨28,0,0,1, by unfold P; decide⟩
  · exact ⟨28,2,0,0, by unfold P; decide⟩
  · exact ⟨6,16,0,3, by unfold P; decide⟩
  · exact ⟨25,0,1,3, by unfold P; decide⟩
  · exact ⟨32,2,0,0, by unfold P; decide⟩
  · exact ⟨12,22,0,0, by unfold P; decide⟩
  · exact ⟨34,4,0,1, by unfold P; decide⟩
  · exact ⟨32,10,2,0, by unfold P; decide⟩
  · exact ⟨35,5,1,2, by unfold P; decide⟩
  · exact ⟨0,26,0,0, by unfold P; decide⟩
  · exact ⟨28,18,0,0, by unfold P; decide⟩
  · exact ⟨38,2,0,0, by unfold P; decide⟩
  · exact ⟨34,4,0,3, by unfold P; decide⟩
  · exact ⟨24,22,2,0, by unfold P; decide⟩
  · exact ⟨22,24,0,1, by unfold P; decide⟩
  · exact ⟨40,6,0,0, by unfold P; decide⟩
  · exact ⟨28,22,0,0, by unfold P; decide⟩
  · exact ⟨26,24,0,1, by unfold P; decide⟩
  · exact ⟨46,4,0,1, by unfold P; decide⟩

/-- Binary form criterion, proved below for every positive modulus. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → IsSquare (-2 : ZMod r) → ∃ a b : ℕ, a^2 + 2*b^2 = r

/-- A search over two nonnegative quartic variables. The excluded
inputs other than 158 are all certified separately in this file. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ¬16 ∣ n → n ≠ 158 →
    n ∉ ([28,52,56,72,152,168,172,228,232,312,392,472,542,552,632,712,788,792,872,952,1032,1112,1192,1272,1342,1352,1432,1452,1512,1592,1640,1672,1752,1832,2152] : List ℕ) →
    ∃ y z : ℕ, 3*y^4+4*z^4 < n ∧ IsSquare (-2 : ZMod (n-(3*y^4+4*z^4)))

theorem binary : H1 := by
  rintro r hr ⟨m, hm⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  let k := Nat.sqrt r
  by_cases e : k*k = r
  · exact ⟨k,0,by simpa [pow_two] using e⟩
  have hk : k*k < r := lt_of_le_of_ne (Nat.sqrt_le _) e
  let f : Fin (k+1) × Fin (k+1) → ZMod r := fun p => p.1.val + m*p.2.val
  have hc : Fintype.card (ZMod r) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt r
  obtain ⟨p,q,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let x : ℤ := (p.1.val : ℤ) - q.1.val
  let y : ℤ := (p.2.val : ℤ) - q.2.val
  have hx : x.natAbs ≤ k := by
    have hp := p.1.isLt
    have hq := q.1.isLt
    dsimp [x]; omega
  have hy : y.natAbs ≤ k := by
    have hp := p.2.isLt
    have hq := q.2.isLt
    dsimp [y]; omega
  have nz : x.natAbs ≠ 0 ∨ y.natAbs ≠ 0 := by
    by_contra! h
    dsimp [x,y] at h
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have eq : (x : ZMod r) = -m * (y : ZMod r) := by
    dsimp [x,y]
    push_cast
    dsimp [f] at he
    linear_combination he
  have hd : (r : ℤ) ∣ x^2 + 2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [eq]
    linear_combination -(y : ZMod r)^2 * hm
  let v := x.natAbs^2 + 2*y.natAbs^2
  have dv : r ∣ v := by
    have : (r : ℤ) ∣ (v : ℤ) := by
      dsimp [v]; push_cast
      rw [sq_abs,sq_abs]
      exact hd
    exact_mod_cast this
  have vp : 0 < v := by
    dsimp [v]
    rcases nz with h|h <;> positivity
  have vl : v < 3*r := by
    dsimp [v]
    nlinarith [Nat.mul_self_le_mul_self hx, Nat.mul_self_le_mul_self hy]
  obtain ⟨j,hj⟩ := dv
  have lo : j ≠ 0 := by intro e0; rw [e0,mul_zero] at hj; omega
  have hi : j < 3 := by nlinarith
  interval_cases j
  · omega
  · exact ⟨x.natAbs,y.natAbs,by simpa [v] using hj⟩
  · have vv : x.natAbs^2 + 2*y.natAbs^2 = r*2 := hj
    have ev : Even (x.natAbs^2) := ⟨r-y.natAbs^2,by omega⟩
    have evx : Even x.natAbs := (Nat.even_pow.mp ev).1
    obtain ⟨a,ha⟩ := evx
    refine ⟨y.natAbs,a,?_⟩
    rw [ha] at vv
    nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1.H2 := by
  intro h1 h2 n evenN n16 n158
  by_cases h : n ∈ ([28,52,56,72,152,168,172,228,232,312,392,472,542,552,632,712,788,792,872,952,1032,1112,1192,1272,1342,1352,1432,1452,1512,1592,1640,1672,1752,1832,2152] : List ℕ)
  · exact small n h
  obtain ⟨y,z,lt,hs⟩ := h2 _ evenN n16 n158 h
  obtain ⟨w,x,he⟩ := h1 _ (Nat.sub_pos_of_lt lt) hs
  exact ⟨w,x,y,z,by unfold P; omega⟩

end
end OMA.R_oeis_a346643_R1_H2_R1
