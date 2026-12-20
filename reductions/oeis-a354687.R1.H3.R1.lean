import OMAReductions.R_oeis_a354687_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a354687_R1_H3_R1
open Finset OMA.S_oeis_a354687
open scoped Classical
noncomputable section

/- Inspired by the bands in Scott R. Shannon's OEIS A354687.
A value omitted after all smaller values have appeared forces an injection
from large multiples to long differences, even far from record times. -/

/-- For each prime, a positive limsup density of very large multiples. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ b : ℕ, ∃ n ≥ b,
  n ≤ c * ((terms n).toFinset.filter fun x => p ∣ x ∧ 23*n < 10*x).card

/-- Long differences have density zero. The two thresholds have slack
for translating by any fixed candidate. -/
def H2 : Prop := ∀ c : ℕ, ∃ b : ℕ, ∀ n ≥ b,
  c * ((diffs (terms n)).toFinset.filter fun d => 22*n < 10*d).card < n

lemma seen {w n : ℕ} (hw : w ∈ terms n) : ∃ i ≥ 1, a i = w := by
  have hl (k : ℕ) : (terms k).reverse.length = k+2 := by
    simp only [List.length_reverse]
    induction k with
    | zero => rfl
    | succ k h => simp [terms,h]
  induction n with
  | zero =>
    simp [terms] at hw
    rcases hw with rfl|rfl
    · refine ⟨2, by decide, ?_⟩
      simp [a, terms, List.getD_eq_getElem?_getD]
    · refine ⟨1, by decide, ?_⟩
      simp [a, terms, List.getD_eq_getElem?_getD]
  | succ n ih =>
    rw [terms,List.mem_cons] at hw
    rcases hw with rfl | h
    · refine ⟨n+3, by omega, ?_⟩
      rw [a,if_neg (by omega),show n+3-1=n+2 by omega]
      rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [hl]; omega)]
      rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [hl]; omega)]
      rw [terms, List.reverse_cons, List.getD_append_right _ _ _ _ (by rw [hl]),hl,Nat.sub_self]
      rfl
    · exact ih h

lemma older {b n w : ℕ} (bn : b ≤ n) (hw : w ∈ terms b) : w ∈ terms n := by
  induction n, bn using Nat.le_induction with
  | base => exact hw
  | succ n _ h => rw [terms]; exact List.mem_cons_of_mem _ h

lemma older_gap {b n w : ℕ} (bn : b ≤ n) (hw : w ∈ diffs (terms b)) :
    w ∈ diffs (terms n) := by
  induction n, bn using Nat.le_induction with
  | base => exact hw
  | succ n _ h =>
    rw [terms]
    generalize terms n = l at *
    cases l with
    | nil => exact (List.not_mem_nil h).elim
    | cons x xs => exact List.mem_cons_of_mem _ h

lemma arrival {b n x : ℕ} (bn : b ≤ n) (hx : x ∈ terms n) (hb : x ∉ terms b) :
    ∃ j, b ≤ j ∧ j ≤ n ∧ (terms j).getD 0 0 = x := by
  induction n, bn using Nat.le_induction with
  | base => exact (hb hx).elim
  | succ n hn ih =>
    rw [terms,List.mem_cons] at hx
    rcases hx with e | h
    · exact ⟨n+1,by omega,le_rfl,by rw [terms]; exact e.symm⟩
    obtain ⟨j,hb',hj,he⟩ := ih h
    exact ⟨j,hb',by omega,he⟩

lemma obstruction {b n w x : ℕ} (bn : b ≤ n)
    (prev : ∀ t : ℕ, 0 < t → t < w → t ∈ terms b)
    (miss : w ∉ terms (n+1)) (hw : 0 < w) (xw : w ≤ x)
    (hx : x ∈ terms n) (hb : x ∉ terms b) (g : 1 < Nat.gcd w x) :
    x - w ∈ diffs (terms n) := by
  obtain ⟨j,hbj,hjn,head⟩ := arrival bn hx hb
  apply older_gap hjn
  by_contra fresh
  let S := {t : ℕ | 0 < t ∧ t ∉ terms j ∧ 1 < Nat.gcd t ((terms j).getD 0 0) ∧
      Int.natAbs ((t : ℤ) - (terms j).getD 0 0) ∉ diffs (terms j)}
  have ws : w ∈ S := by
    refine ⟨hw, fun h => miss (older (by omega) h), by rwa [head], ?_⟩
    rw [head,show Int.natAbs ((w : ℤ) - x) = x - w by omega]
    exact fresh
  have sn : sInf S ∈ S := Nat.sInf_mem ⟨w,ws⟩
  have le : sInf S ≤ w := Nat.sInf_le ws
  have e : sInf S = w := by
    rcases le.eq_or_lt with eq|lt
    · exact eq
    exact (sn.2.1 (older hbj (prev _ sn.1 lt))).elim
  apply miss
  apply older (show j+1 ≤ n+1 by omega)
  rw [terms,List.mem_cons]
  exact Or.inl e.symm

theorem main : H1 → H2 → OMA.R_oeis_a354687_R1.H3 := by
  intro dense sparse
  have cover (k : ℕ) : ∃ b, ∀ t : ℕ, 0 < t → t ≤ k+1 → t ∈ terms b := by
    induction k with
    | zero =>
      refine ⟨0,fun t ht le => ?_⟩
      rw [show t = 1 by omega]
      simp [terms]
    | succ k ih =>
      obtain ⟨b,prev⟩ := ih
      let w := k+2
      obtain ⟨p,hp,pw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by dsimp [w]; omega)
      obtain ⟨c,hc⟩ := dense p hp
      obtain ⟨a₀,ha⟩ := sparse c
      obtain ⟨n,hn,hnc⟩ := hc (b + a₀ + 10*w + (terms b).toFinset.sup id + 1)
      refine ⟨n+1,fun t ht le => ?_⟩
      by_cases small : t ≤ k+1
      · exact older (by omega) (prev t ht small)
      have eq : t = w := by unfold w; omega
      rw [eq]
      by_contra miss
      let A := (terms n).toFinset.filter fun x => p ∣ x ∧ 23*n < 10*x
      let B := (diffs (terms n)).toFinset.filter fun d => 22*n < 10*d
      have data {x : ℕ} (h : x ∈ A) : w ≤ x ∧ x-w ∈ B := by
        obtain ⟨xm,px,large⟩ := mem_filter.mp h
        have old : x ∉ terms b := by
          intro hh
          have : x ≤ (terms b).toFinset.sup id :=
            le_sup (f := id) (List.mem_toFinset.mpr hh)
          omega
        have wp : 0 < w := by dsimp [w]; omega
        have g := hp.one_lt.trans_le
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x wp) (Nat.dvd_gcd pw px))
        have hm := obstruction (b := b) (by omega)
          (fun z hz lt => prev z hz (by unfold w at lt; omega)) miss wp (by omega)
          (List.mem_toFinset.mp xm) old g
        exact ⟨by omega, mem_filter.mpr ⟨List.mem_toFinset.mpr hm,by omega⟩⟩
      have bd : A.card ≤ B.card := by
        apply card_le_card_of_injOn (fun x => x-w)
        · exact fun _ h => (data h).2
        · intro x hx y hy e
          have := (data hx).1
          have := (data hy).1
          change x-w = y-w at e
          omega
      exact (ha n (by omega)).not_ge (hnc.trans (Nat.mul_le_mul_left _ bd))
  intro w hw
  obtain ⟨b,h⟩ := cover w
  exact seen (h w hw (by omega))

end
end OMA.R_oeis_a354687_R1_H3_R1
