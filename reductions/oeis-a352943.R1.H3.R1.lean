import OMAReductions.R_oeis_a352943_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a352943_R1_H3_R1
open Finset OMA.S_oeis_a352943
open scoped Classical
noncomputable section

/- Follow only changes of the two largest values. The next value above
the smaller of the pair has no historical exclusions except the larger. -/

/-- Each prime occurs somewhere as a factor of a compressed sum. -/
def H1 : Prop :=
  let F := fun q : ℕ × ℕ =>
    let z := sInf {i : ℕ | q.2 < i ∧ i ≠ q.1 ∧ 1 < Nat.gcd i (q.1 + q.2)}
    (max q.1 z, min q.1 z)
  let s := fun k : ℕ => (F^[k] (2,1)).1 + (F^[k] (2,1)).2
  ∀ p : ℕ, p.Prime → ∃ k, p ∣ s k

/-- A prime divisor seen along the compressed orbit returns later. -/
def H2 : Prop :=
  let F := fun q : ℕ × ℕ =>
    let z := sInf {i : ℕ | q.2 < i ∧ i ≠ q.1 ∧ 1 < Nat.gcd i (q.1 + q.2)}
    (max q.1 z, min q.1 z)
  let s := fun k : ℕ => (F^[k] (2,1)).1 + (F^[k] (2,1)).2
  ∀ p : ℕ, p.Prime → ∀ k, p ∣ s k → ∃ j > k, p ∣ s j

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

-- A whole block of the original process. It consumes every small admissible
-- value before changing the pair, and at the change has forgotten the list.
lemma block {x y z n : ℕ} (hy : 0 < y) (hxy : y < x)
    (hz : IsLeast {i : ℕ | y < i ∧ i ≠ x ∧ 1 < Nat.gcd i (x+y)} z)
    (hh : ∃ l, (terms n).insertionSort (· ≥ ·) = x::y::l)
    (bx : ∀ w ∈ terms n, w ≤ y ∨ w = x) :
    ∃ m, (∃ l, (terms m).insertionSort (· ≥ ·) = max x z :: min x z :: l) ∧
      (∀ w ∈ terms m, w ≤ min x z ∨ w = max x z) ∧
      ∀ w : ℕ, 0 < w → w ≤ y → 1 < Nat.gcd w (x+y) → w ∈ terms m := by
  generalize he : ((Icc 1 y) \ (terms n).toFinset).card = c
  induction c using Nat.strong_induction_on generalizing n with
  | h c ih =>
    obtain ⟨l,hl⟩ := hh
    have tx : x ∈ terms n := by
      rw [← List.mem_insertionSort (· ≥ ·),hl]
      simp
    have ts : top2 (terms n) = x+y := by
      unfold top2
      rw [hl]
      rfl
    have zz : y < z ∧ z ≠ x ∧ 1 < Nat.gcd z (x+y) := hz.1
    let A := {w : ℕ | 0 < w ∧ w ∉ terms n ∧ 1 < Nat.gcd w (x+y)}
    have za : z ∈ A := by
      refine ⟨by omega,fun h => ?_, zz.2.2⟩
      have := bx z h
      omega
    let v := sInf A
    have va : 0 < v ∧ v ∉ terms n ∧ 1 < Nat.gcd v (x+y) :=
      Nat.sInf_mem (show A.Nonempty from ⟨z,za⟩)
    have step : terms (n+1) = v :: terms n := by
      rw [terms, OMA.S_oeis_a352943.next, ts]
    by_cases vy : v ≤ y
    · have dc : ((Icc 1 y) \ (terms (n+1)).toFinset).card < c := by
        rw [← he,step]
        apply card_lt_card
        refine ⟨fun w hw => ?_,fun h => ?_⟩
        · simp only [mem_sdiff,List.mem_toFinset,List.mem_cons] at *
          exact ⟨hw.1, fun hw' => hw.2 (Or.inr hw')⟩
        · have vm : v ∈ (Icc 1 y) \ (terms n).toFinset :=
            mem_sdiff.mpr ⟨mem_Icc.mpr ⟨va.1,vy⟩, by simpa using va.2.1⟩
          exact (mem_sdiff.mp (h vm)).2 (by simp)
      apply ih _ dc (n := n+1)
      · rw [step,List.insertionSort_cons,hl]
        refine ⟨l.orderedInsert (· ≥ ·) v,?_⟩
        have ny : v ≠ y := by
          intro e
          apply va.2.1
          rw [e,← List.mem_insertionSort (· ≥ ·),hl]
          simp
        simp [List.orderedInsert,show ¬v ≥ x by omega,show ¬v ≥ y by omega]
      · intro w hw
        rw [step,List.mem_cons] at hw
        rcases hw with rfl|hw
        · exact Or.inl vy
        · exact bx _ hw
      · rfl
    have vz : v = z := by
      refine le_antisymm (Nat.sInf_le za) (hz.2 ?_)
      exact ⟨by omega, fun e => va.2.1 (e.symm ▸ tx), va.2.2⟩
    rw [vz] at step
    refine ⟨n+1, ?_, ?_, ?_⟩
    · rw [step,List.insertionSort_cons,hl]
      refine ⟨y::l,?_⟩
      rcases lt_or_gt_of_ne zz.2.1 with lt|lt
      · simp [List.orderedInsert, not_le.mpr lt, zz.1.le, max_eq_left lt.le, min_eq_right lt.le]
      · simp [List.orderedInsert, lt.le]
    · intro w hw
      rw [step,List.mem_cons] at hw
      have : w = z ∨ w ≤ y ∨ w = x := hw.imp_right (bx w)
      omega
    · intro w pos wy ok
      rw [step,List.mem_cons]
      right
      by_contra hn
      have : v ≤ w := Nat.sInf_le (show w ∈ A from ⟨pos,hn,ok⟩)
      omega

theorem main : H1 → H2 → OMA.R_oeis_a352943_R1.H3 := by
  intro hit again
  let F := fun q : ℕ × ℕ =>
    let z := sInf {i : ℕ | q.2 < i ∧ i ≠ q.1 ∧ 1 < Nat.gcd i (q.1 + q.2)}
    (max q.1 z, min q.1 z)
  let s := fun k : ℕ => (F^[k] (2,1)).1 + (F^[k] (2,1)).2
  let R := fun q : ℕ × ℕ => ∃ n,
    (∃ l, (terms n).insertionSort (· ≥ ·) = q.1 :: q.2 :: l) ∧
    ∀ w ∈ terms n, w ≤ q.2 ∨ w = q.1
  have move (q : ℕ × ℕ) (pos : 0 < q.2) (lt : q.2 < q.1) (r : R q) :
      q.2 < (F q).2 ∧ (F q).2 < (F q).1 ∧ R (F q) ∧
      ∀ w, 0 < w → w ≤ q.2 → 1 < Nat.gcd w (q.1+q.2) → ∃ i ≥ 1, a i = w := by
    rcases q with ⟨x,y⟩
    change 0 < y at pos
    change y < x at lt
    obtain ⟨n,l,bx⟩ := r
    let B := {i : ℕ | y < i ∧ i ≠ x ∧ 1 < Nat.gcd i (x+y)}
    have ne : B.Nonempty := by
      refine ⟨x+y, by omega, by omega, ?_⟩
      rw [Nat.gcd_self]
      omega
    let z := sInf B
    have hz : IsLeast B z := ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩
    have zz : y < z ∧ z ≠ x ∧ 1 < Nat.gcd z (x+y) := hz.1
    obtain ⟨m,t,bm,cov⟩ := block pos lt hz l bx
    refine ⟨?_, ?_, ⟨m,t,bm⟩, fun w h hw g => seen (cov w h hw g)⟩
    · change y < min x z
      omega
    · change min x z < max x z
      omega
  have traj (k : ℕ) : let q := F^[k] (2,1); k < q.2 ∧ q.2 < q.1 ∧ R q := by
    induction k with
    | zero =>
      change 0 < 1 ∧ 1 < 2 ∧ R (2,1)
      exact ⟨by decide,by decide,0,⟨[],rfl⟩,by simp [terms]⟩
    | succ k ih =>
      obtain ⟨h,lt,r⟩ := ih
      obtain ⟨up,l,t,_⟩ := move _ (Nat.zero_lt_of_lt h) lt r
      rw [Function.iterate_succ_apply']
      exact ⟨Nat.succ_le_of_lt h |>.trans_lt up, l, t⟩
  intro w hw
  change 1 ≤ w at hw
  by_cases e : w = 1
  · subst w
    exact seen (n := 0) (by simp [terms])
  obtain ⟨p,hp,pw⟩ := Nat.exists_prime_and_dvd e
  have visits (b : ℕ) : ∃ k ≥ b, p ∣ s k := by
    induction b with
    | zero =>
      obtain ⟨k,hk⟩ := hit p hp
      exact ⟨k,Nat.zero_le _,hk⟩
    | succ b ih =>
      obtain ⟨k,hk,d⟩ := ih
      obtain ⟨j,hj,dj⟩ := again p hp k d
      exact ⟨j,by omega,dj⟩
  obtain ⟨k,hk,d⟩ := visits w
  obtain ⟨h,lt,r⟩ := traj k
  have g : 1 < Nat.gcd w (s k) := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) (Nat.dvd_gcd pw d))
  exact (move _ (Nat.zero_lt_of_lt h) lt r).2.2.2 w hw (hk.trans h.le) g

end
end OMA.R_oeis_a352943_R1_H3_R1
