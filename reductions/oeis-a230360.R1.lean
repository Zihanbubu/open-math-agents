import OMAStatements.S_oeis_a230360
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a230360_R1
open Finset OMA.S_oeis_a230360
open scoped Classical
noncomputable section

/-- Unbounded mass of prefix pairs in the widened strip on every tail. -/
def H1 : Prop :=
  ∀ N K : ℕ, ∃ L : ℕ,
    let P : Finset (ℕ × ℕ) := ((range (2*4^L)) ×ˢ (Ico (4^N) (4^L))).filter fun p =>
      BinaryIn 3 p.1 ∧ BinaryIn 4 p.2 ∧ 16*p.2 ≤ 9*p.1 + 7 ∧ 9*p.1 ≤ 16*p.2 + 8
    K < P.card

/-- A bound on the centered second moment of their signed gaps. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ K : ℕ, ∀ L : ℕ,
    let P : Finset (ℕ × ℕ) := ((range (2*4^L)) ×ˢ (Ico (4^N) (4^L))).filter fun p =>
      BinaryIn 3 p.1 ∧ BinaryIn 4 p.2 ∧ 16*p.2 ≤ 9*p.1 + 7 ∧ 9*p.1 ≤ 16*p.2 + 8
    K < P.card → (∑ p ∈ P, ((18*(p.1:ℤ)-32*(p.2:ℤ)-1).natAbs)^2) ≤ 110 * P.card

lemma pushDigit {b x r : ℕ} (hb : 1 < b) (h : BinaryIn b x) (hr : r ≤ 1) :
    BinaryIn b (r+b*x) := by
  by_cases hz : r = 0 ∧ x = 0
  · simp [BinaryIn,hz.1,hz.2]
  intro d hd
  rw [Nat.digits_add b hb _ _ (by omega) (by omega)] at hd
  rcases List.mem_cons.mp hd with rfl|old
  · exact hr
  · exact h d old

lemma fill (u v : ℕ) (hu : BinaryIn 3 u) (hv : BinaryIn 4 v)
    (lo : 16*v ≤ 9*u+4) (hi : 9*u ≤ 16*v+5) :
    ∃ m ≥ 16*v, BinaryIn 3 m ∧ BinaryIn 4 m := by
  let d : ℤ := 9*(u:ℤ)-16*v
  have dl : -4 ≤ d := by unfold d; omega
  have dh : d ≤ 5 := by unfold d; omega
  have table : ∃ r s t w : ℕ, r ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1 ∧ w ≤ 1 ∧
      d = ((t:ℤ)+4*w) - (r+3*s) := by
    interval_cases d
    · exact ⟨1,1,0,0,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨0,1,0,0,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨0,1,1,0,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨1,0,0,0,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨0,0,1,0,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨0,1,1,1,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨1,0,0,1,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨0,0,0,1,by decide,by decide,by decide,by decide,by omega⟩
    · exact ⟨0,0,1,1,by decide,by decide,by decide,by decide,by omega⟩
  obtain ⟨r,s,t,w,hr,hs,ht,hw,e⟩ := table
  have eq : t+4*(w+4*v) = r+3*(s+3*u) := by unfold d at e; omega
  refine ⟨t+4*(w+4*v),by omega,?_,pushDigit (by decide) (pushDigit (by decide) hv hw) ht⟩
  rw [eq]
  exact pushDigit (by decide) (pushDigit (by decide) hu hs) hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230360.main := by
  intro h g N
  obtain ⟨K,bd⟩ := g N
  obtain ⟨L,many⟩ := h N K
  let P : Finset (ℕ × ℕ) := ((range (2*4^L)) ×ˢ (Ico (4^N) (4^L))).filter fun p =>
    BinaryIn 3 p.1 ∧ BinaryIn 4 p.2 ∧ 16*p.2 ≤ 9*p.1 + 7 ∧ 9*p.1 ≤ 16*p.2 + 8
  let G := fun p : ℕ × ℕ => (18*(p.1:ℤ)-32*(p.2:ℤ)-1).natAbs
  have low : K < P.card := many
  have high : (∑ p ∈ P, G p ^ 2) ≤ 110 * P.card := bd L many
  have existsGood : ∃ p ∈ P, G p < 11 := by
    by_contra! bad
    have lower : 121 * P.card ≤ ∑ p ∈ P, G p ^ 2 := calc
      _ = ∑ _p ∈ P, 121 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun p hp => Nat.pow_le_pow_left (bad p hp) 2
    omega
  obtain ⟨⟨u,v⟩,mem,near⟩ := existsGood
  obtain ⟨inBox,hu,hv,_⟩ := mem_filter.mp mem
  have tall : 4^N ≤ v := (mem_Ico.mp (mem_product.mp inBox).2).1
  change (18*(u:ℤ)-32*(v:ℤ)-1).natAbs < 11 at near
  obtain ⟨m,hm,b3,b4⟩ := fill u v hu hv (by omega) (by omega)
  have size : 4^N ≤ m := by omega
  have pos : 0 < m := lt_of_lt_of_le (by positivity) size
  have lg := Nat.le_log_of_pow_le (by decide : 1 < 4) size
  refine ⟨Nat.log 4 m + 1,by omega,card_pos.mpr ⟨m,mem_filter.mpr ⟨?_,?_,b3,b4⟩⟩⟩
  · exact mem_range.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 4) m)
  · exact Or.inr (Nat.pow_log_le_self 4 pos.ne')

end
end OMA.R_oeis_a230360_R1
