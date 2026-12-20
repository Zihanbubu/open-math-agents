import OMAReductions.R_oeis_a275604_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a275604_R1_H3_R1
open Finset OMA.S_oeis_a275604
open scoped Classical
noncomputable section

/- A decimal band where old links do not obstruct a newly arrived
predecessor. The prime estimate and prefix density are open. -/

/-- Arbitrarily large scales with a positive proportion on the prime scale.
One cannot require every scale, e.g. 1001 shares a factor with 7. -/
def H1 : Prop := ∀ w : ℕ, 0 < w → ∃ c : ℕ, ∀ b : ℕ, ∃ k ≥ b,
  let D := 10^k
  D ≤ c * (k+1) * ((Icc (2*D) (4*D)).filter fun x =>
    ((10*D+1)*x-w).Prime).card

/-- Before crossing a decimal power, the unvisited part of the middle
band is negligible on the same scale. No single value must be visited. -/
def H2 : Prop := ∀ c : ℕ, ∃ b : ℕ, ∀ k ≥ b,
  let D := 10^k
  ∃ n, (∀ x ∈ terms n, x < 10*D) ∧
    c * (k+1) * (Icc (2*D) (4*D) \ (terms n).toFinset).card < D

lemma width {k d : ℕ} (h : d < 10 * 10^k) : (Nat.digits 10 d).length ≤ k+1 := by
  by_cases e : d = 0
  · simp [e]
  have ht := Nat.base_pow_length_digits_le 10 d (by decide) e
  by_contra hh
  have hr := Nat.pow_le_pow_right (by decide : 0 < 10)
    (show k+2 ≤ (Nat.digits 10 d).length by omega)
  rw [pow_succ,pow_succ] at hr
  omega

lemma band_link {k x w : ℕ} (lo : 2*10^k ≤ x) (hi : x ≤ 4*10^k) (hw : w ≤ 10^k) :
    link x w = x * (10*10^k) + (x-w) := by
  have powPos : 0 < 10^k := by positivity
  have h := width (k:=k) (d:=x-w) (by omega)
  have e : (Nat.digits 10 (x-w)).length = k+1 := by
    by_contra hn
    have b := Nat.pow_le_pow_right (by decide : 0 < 10)
      (show (Nat.digits 10 (x-w)).length ≤ k by omega)
    have := Nat.lt_base_pow_length_digits (m:=x-w) (by decide : 1 < 10)
    omega
  unfold link concat
  rw [show Int.natAbs ((x : ℤ) - w) = x-w by omega, e,pow_succ, Nat.mul_comm (10^k) 10]

lemma separate {k x w u v : ℕ} (lo : 2*10^k ≤ x) (hi : x ≤ 4*10^k)
    (hw : w ≤ 10^k) (hu : u < 10*10^k) (hv : v < 10*10^k) (hx : u ≠ x) :
    link u v ≠ link x w := by
  rw [band_link lo hi hw]
  let d := Int.natAbs ((u : ℤ) - v)
  change u * 10^(Nat.digits 10 d).length + d ≠ _
  have hd : d < 10*10^k := by unfold d; omega
  rcases (width hd).eq_or_lt with full|short
  · rw [full,pow_succ, Nat.mul_comm (10^k) 10]
    rcases lt_or_gt_of_ne hx with l|l
    · have := Nat.mul_le_mul_right (10*10^k) (Nat.succ_le_of_lt l)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right (10*10^k) (Nat.succ_le_of_lt l)
      rw [Nat.succ_mul] at this
      omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt_succ short)
    have hd' : d < 10^(Nat.digits 10 d).length :=
      Nat.lt_base_pow_length_digits (by decide)
    have b := Nat.mul_le_mul (Nat.succ_le_of_lt hu) hp
    rw [Nat.succ_mul] at b
    have c := Nat.mul_le_mul_right (10*10^k) (show 10^k ≤ x by omega)
    rw [Nat.mul_comm (10^k) (10*10^k)] at c
    omega

lemma fresh {k x w : ℕ} {l : List ℕ} (lo : 2*10^k ≤ x) (hi : x ≤ 4*10^k)
    (hw : w ≤ 10^k) (bound : ∀ z ∈ x::l, z < 10*10^k) (hx : x ∉ l) :
    link x w ∉ links (x::l) := by
  intro hit
  obtain ⟨⟨v,u⟩,mem,eq⟩ := List.mem_map.mp hit
  obtain ⟨vm,um⟩ := List.of_mem_zip mem
  have ne : u ≠ x := by rintro rfl; exact hx um
  exact separate lo hi hw (bound u (List.mem_cons_of_mem _ um)) (bound v vm) ne eq

lemma seen {w n : ℕ} (hw : w ∈ terms n) : ∃ i ≥ 1, a i = w := by
  have hl (k : ℕ) : (terms k).reverse.length = k+1 := by
    simp only [List.length_reverse]
    induction k with
    | zero => rfl
    | succ k h => simp [terms,h]
  induction n with
  | zero =>
    simp [terms] at hw
    subst w
    exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    rw [terms,List.mem_cons] at hw
    rcases hw with rfl | h
    · refine ⟨n+2, by omega, ?_⟩
      rw [a,show n+2-1=n+1 by omega]
      rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [hl]; omega)]
      rw [terms, List.reverse_cons, List.getD_append_right _ _ _ _ (by rw [hl]),hl,Nat.sub_self]
      rfl
    · exact ih h

lemma older {b n w : ℕ} (bn : b ≤ n) (hw : w ∈ terms b) : w ∈ terms n := by
  induction n, bn using Nat.le_induction with
  | base => exact hw
  | succ n _ h => rw [terms]; exact List.mem_cons_of_mem _ h

lemma first_arrival {b n x : ℕ} (hx : x ∈ terms n) (hb : x ∉ terms b) :
    ∃ j, b ≤ j ∧ j+1 ≤ n ∧ x ∉ terms j ∧ terms (j+1) = x :: terms j := by
  induction n with
  | zero => exact (hb (older (Nat.zero_le _) hx)).elim
  | succ n ih =>
    by_cases h : x ∈ terms n
    · obtain ⟨j,a,t,e,f⟩ := ih h
      exact ⟨j,a,by omega,e,f⟩
    have bn : b ≤ n := by
      by_contra l
      exact hb (older (by omega) hx)
    rw [terms, List.mem_cons] at hx
    exact ⟨n,bn,le_rfl,h,by rw [terms,hx.resolve_right h]⟩

theorem main : H1 → H2 → OMA.R_oeis_a275604_R1.H3 := by
  intro primes prefixBound
  have cover (r : ℕ) : ∃ b, ∀ t : ℕ, 0 < t → t ≤ r+1 → t ∈ terms b := by
    induction r with
    | zero =>
      refine ⟨0,fun t ht le => ?_⟩
      rw [show t = 1 by omega]
      simp [terms]
    | succ r ih =>
      obtain ⟨b,prev⟩ := ih
      let w := r+2
      have wp : 0 < w := by unfold w; omega
      obtain ⟨c,hc⟩ := primes w wp
      obtain ⟨u,hu⟩ := prefixBound c
      obtain ⟨k,hk,pc⟩ := hc (u + w + (terms b).toFinset.sup id)
      obtain ⟨n,bound,holes⟩ := hu k (by omega)
      let D : ℕ := 10^k
      have kd : k < D := (Nat.lt_two_pow_self).trans_le
        (Nat.pow_le_pow_left (by decide : 2 ≤ 10) k)
      let A := (Icc (2*D) (4*D)).filter fun x => ((10*D+1)*x-w).Prime
      have someX : ∃ x ∈ A, x ∈ terms n := by
        by_contra! absent
        have sub : A ⊆ Icc (2*D) (4*D) \ (terms n).toFinset := by
          intro x hx
          exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,by simpa using absent x hx⟩
        exact holes.not_ge (pc.trans (Nat.mul_le_mul_left _ (card_le_card sub)))
      obtain ⟨x,hx,xn⟩ := someX
      obtain ⟨rangeX,pr⟩ := mem_filter.mp hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp rangeX
      have xb : x ∉ terms b := by
        intro old
        have : x ≤ (terms b).toFinset.sup id := le_sup (f := id) (List.mem_toFinset.mpr old)
        omega
      obtain ⟨j,bj,jn,newX,hj⟩ := first_arrival xn xb
      refine ⟨j+2,fun t ht le => ?_⟩
      by_cases small : t ≤ r+1
      · exact older (by omega) (prev t ht small)
      rw [show t = w by unfold w; omega]
      by_contra miss
      have wd : w ≤ D := by omega
      have prime : (link x w).Prime := by
        rw [band_link lo hi wd]
        rw [show x * (10*10^k) + (x-w) = (10*D+1)*x-w by
          change x * (10*D) + (x-w) = _
          rw [Nat.add_mul,one_mul,Nat.mul_comm x]
          omega]
        exact pr
      have bounded : ∀ z ∈ x::terms j, z < 10*D := by
        rw [← hj]
        exact fun z hz => bound z (older jn hz)
      have unused := fresh lo hi wd bounded newX
      let S := {m : ℕ | 0 < m ∧ m ∉ terms (j+1) ∧
        (link ((terms (j+1)).headD 0) m).Prime ∧
        link ((terms (j+1)).headD 0) m ∉ links (terms (j+1))}
      have ws : w ∈ S := by
        refine ⟨wp,fun h => miss (older (by omega) h),?_,?_⟩
        · rw [hj]; exact prime
        · rw [hj]; exact unused
      have sn : sInf S ∈ S := Nat.sInf_mem ⟨w,ws⟩
      have eq : sInf S = w := by
        rcases (Nat.sInf_le ws).eq_or_lt with h|h
        · exact h
        exact (sn.2.1 (older (by omega) (prev _ sn.1 (by unfold w at h; omega)))).elim
      apply miss
      rw [terms,List.mem_cons]
      exact Or.inl eq.symm
  intro w hw
  obtain ⟨b,h⟩ := cover w
  exact seen (h w hw (by omega))

end
end OMA.R_oeis_a275604_R1_H3_R1
