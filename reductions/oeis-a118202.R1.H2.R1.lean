import OMAReductions.R_oeis_a118202_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a118202_R1_H2_R1
open Finset OMA.S_oeis_a118202
open scoped Classical
noncomputable section

private theorem chosen {b : ℕ → ℕ} (hb : IsA118201 b) (n : ℕ) :
    ∃ d, IsLeast {d | Admissible b n d} d ∧
      Nat.dist (b (n+1)) (b n) = d ∧
      ((d < b n ∧ ∀ j ≤ n, b j ≠ b n-d) → b (n+1) = b n-d) ∧
      ∀ j ≤ n, b (n+1) ≠ b j := by
  obtain ⟨d,hd,step⟩ := hb.2 n
  refine ⟨d,hd,?_,?_,?_⟩
  · rw [step]
    split <;> unfold Nat.dist <;> omega
  · intro h
    rw [step,if_pos h]
  · intro j hj
    rw [step]
    split
    · next h => exact (h.2 j hj).symm
    · next h => exact ((hd.1.2.2.resolve_left h) j hj).symm

private theorem record {b : ℕ → ℕ} (hb : IsA118201 b) (N : ℕ) :
    ∃ n ≥ N, ∀ j ≤ n, b j ≤ b n := by
  let M := ((range (N+1)).image b).max' ⟨b 0,mem_image.mpr ⟨0,by simp,rfl⟩⟩
  obtain ⟨n,hn,hi⟩ := exists_max_image (range (M+2)) b ⟨0,by simp⟩
  refine ⟨n,?_,fun j hj => hi j (mem_range.mpr (hj.trans_lt (mem_range.mp hn)))⟩
  by_contra! h
  have le : b n ≤ M := le_max' _ _ (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)
  obtain ⟨x,_,y,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (M+2)) (t := range (M+1)) (f := b)
    (by simp) (fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((hi j hj).trans le)))
  have diff (i j : ℕ) (lt : i < j) : b j ≠ b i := by
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨_,_,_,_,fresh⟩ := chosen hb j
      exact fresh i (by omega)
  exact (lt_or_gt_of_ne ne).elim (fun l => diff x y l eq.symm) (fun l => diff y x l eq)

def H1 : Prop :=
  ∀ b, IsA118201 b → ∃ τ : ℕ → ℕ,
    ∀ d ≥ 1, Nat.dist (b (τ d+1)) (b (τ d)) = d

/-- A near inversion in the difference order, allowing equality. -/
def H2 : Prop :=
  ∀ b, IsA118201 b → ∀ τ : ℕ → ℕ,
    (∀ d ≥ 1, Nat.dist (b (τ d+1)) (b (τ d)) = d) →
    ∀ m, 5 ≤ m → Odd m → m ≠ 7 → m ≠ 13 →
    ∃ d r : ℕ, 1 ≤ r ∧ r ≤ d ∧ d ≤ r+40 ∧ τ d ≤ τ r ∧ b (τ d) = m+r

theorem differences : H1 := by
  intro b hb
  have full (d : ℕ) : ∃ N, ∀ r : ℕ, 1 ≤ r → r ≤ d →
      ∃ j < N, Nat.dist (b (j+1)) (b j) = r := by
    induction d with
    | zero => exact ⟨0,by intros; omega⟩
    | succ d ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨n,hn,recn⟩ := record hb N
      refine ⟨n+1,?_⟩
      intro r hr hrd
      by_contra miss
      have adm : Admissible b n r := by
        refine ⟨hr, fun j hj eq => miss ⟨j,by omega,eq.symm⟩,.inr ?_⟩
        intro j hj
        have := recn j hj
        omega
      obtain ⟨w,hw,ew,_⟩ := chosen hb n
      have wr := hw.2 adm
      by_cases small : w ≤ d
      · obtain ⟨j,hj,ej⟩ := hN w hw.1.1 small
        exact hw.1.2.1 j (by omega) ej.symm
      exact miss ⟨n,Nat.lt_succ_self n,ew.trans (by omega)⟩
  have point (r : ℕ) : ∃ j, 1 ≤ r → Nat.dist (b (j+1)) (b j) = r := by
    by_cases pos : 1 ≤ r
    · obtain ⟨_,h⟩ := full r
      obtain ⟨j,_,e⟩ := h r pos le_rfl
      exact ⟨j,fun _ => e⟩
    exact ⟨0,fun h => (pos h).elim⟩
  exact Classical.axiomOfChoice point

theorem main : H1 → H2 → OMA.R_oeis_a118202_R1.H2 := by
  intro _ near b hb m hm ho h7 h13
  obtain ⟨τ,hτ⟩ := differences b hb
  obtain ⟨d,r,hr,rd,_,ord,eq⟩ := near b hb τ hτ m hm ho h7 h13
  obtain ⟨w,hw,we,down,_⟩ := chosen hb (τ d)
  obtain ⟨v,hv,ve,_⟩ := chosen hb (τ r)
  have wd := we.symm.trans (hτ d (by omega))
  have vr := ve.symm.trans (hτ r hr)
  by_contra miss
  have ok : r < b (τ d) ∧ ∀ j ≤ τ d, b j ≠ b (τ d)-r :=
    ⟨by omega,fun j _ e => miss ⟨j,by omega⟩⟩
  have ad : Admissible b (τ d) r := by
    refine ⟨hr,?_,.inl ok⟩
    intro j hj e
    exact hv.1.2.1 j (by omega) (vr.trans e)
  have wr : w = r := le_antisymm (hw.2 ad) (by omega)
  rw [wr] at down
  exact miss ⟨τ d+1,(down ok).trans (by omega)⟩

end
end OMA.R_oeis_a118202_R1_H2_R1
