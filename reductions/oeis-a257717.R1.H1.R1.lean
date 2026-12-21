import OMAReductions.R_oeis_a257717_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a257717_R1_H1_R1
open Finset OMA.S_oeis_a257717
open scoped Classical
noncomputable section

-- For any fixed even difference, separate the size of the prime-pair
-- set from imbalance between the two possible index parities.
-- The failure mode sInf of the empty set was noted by @Stewasev, note #2960935.

/-- Unbounded supply, with no condition on the prime index. -/
def H1 : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 2 = 0 → ∀ B : ℕ, ∃ N : ℕ,
    B < ((Icc 3 N).filter fun p => p.Prime ∧ (p+d).Prime).card

/-- Bounded relative bias up to a shift-dependent error.
This estimate alone permits even a finite set of pairs. -/
def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 2 = 0 → ∃ C : ℕ, ∀ N : ℕ,
    let P := (Icc 3 N).filter fun p => p.Prime ∧ (p+d).Prime
    let E := (P.filter fun p => Nat.count Nat.Prime p % 2 = 0).card
    3*E ≤ 2*P.card+C ∧ P.card ≤ 3*E+C

lemma fresh (supply : H1) (bias : H2) (d e : ℕ)
    (hd : 6 ≤ d) (he : e < 2) (hpar : d % 2 = 0) (l : List ℕ) :
    ∃ p : ℕ, p.Prime ∧ Nat.count Nat.Prime p % 2 = e ∧ p ∉ l ∧ (p+d).Prime := by
  obtain ⟨C,hc⟩ := bias d hd hpar
  obtain ⟨N,hN⟩ := supply d hd hpar (3*l.toFinset.card+C)
  let P := (Icc 3 N).filter fun p => p.Prime ∧ (p+d).Prime
  let E := P.filter fun p => Nat.count Nat.Prime p % 2 = 0
  let D := P.filter fun p => Nat.count Nat.Prime p % 2 = e
  change 3*l.toFinset.card+C < P.card at hN
  have h : 3*E.card ≤ 2*P.card+C ∧ P.card ≤ 3*E.card+C := hc N
  have more : l.toFinset.card < D.card := by
    by_cases hz : e = 0
    · have hd' : D = E := by simp [D,E,hz]
      rw [hd']; omega
    have eq : D = P.filter (fun p => ¬Nat.count Nat.Prime p % 2 = 0) := by
      ext p
      simp only [D,mem_filter]
      apply and_congr_right
      intro _
      omega
    have hsum := card_filter_add_card_filter_not (s := P)
      (fun p => Nat.count Nat.Prime p % 2 = 0)
    rw [← eq] at hsum
    change E.card + D.card = P.card at hsum
    omega
  obtain ⟨p,hp,hmiss⟩ := exists_mem_notMem_of_card_lt_card more
  obtain ⟨hp',hi⟩ := mem_filter.mp hp
  obtain ⟨_,pp,ps⟩ := mem_filter.mp hp'
  exact ⟨p,pp,hi,by simpa using hmiss,ps⟩

lemma safe (u : H1) (v : H2) (e x y : ℕ) (he : e < 2)
    (hx : x.Prime ∧ x ≠ 2) (hy : y.Prime ∧ y ≠ 2) (n : ℕ) :
    ∃ b c t, build e x y n = b :: c :: t ∧
      ∀ p ∈ build e x y n, p.Prime ∧ p ≠ 2 := by
  induction n with
  | zero =>
    refine ⟨y,x,[],rfl,?_⟩
    simp only [build,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl)
    · exact hy
    · exact hx
  | succ n ih =>
    obtain ⟨b,c,t,eq,all⟩ := ih
    rw [eq] at all
    have hb := all b (by simp)
    have hc := all c (by simp)
    have bo := hb.1.eq_two_or_odd.resolve_left hb.2
    have co := hc.1.eq_two_or_odd.resolve_left hc.2
    obtain ⟨p,pp,pi,pu,ps⟩ := fresh u v (b+c) e
      (by have := hb.1.two_le; have := hc.1.two_le; omega) he (by omega) (b::c::t)
    let S := {q : ℕ | q.Prime ∧ Nat.count Nat.Prime q % 2 = e ∧ q ∉ b::c::t ∧
      (q+b+c).Prime}
    have hs : S.Nonempty := ⟨p,pp,pi,pu,by rwa [add_assoc]⟩
    have hq : sInf S ∈ S := Nat.sInf_mem hs
    have hn : sInf S ≠ 2 := by
      intro er
      have hp := hq.2.2.2
      rw [er] at hp
      have := hp.eq_two_or_odd
      omega
    rw [build,eq]
    change ∃ r s l, sInf S :: b :: c :: t = r :: s :: l ∧
      ∀ a ∈ sInf S :: b :: c :: t, Nat.Prime a ∧ a ≠ 2
    refine ⟨_,_,_,rfl,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨hq.1,hn⟩
    · exact all z hz

theorem main : H1 → H2 → OMA.R_oeis_a257717_R1.H1 := by
  intro supply bias p h
  obtain ⟨n,first|second⟩ := h
  · obtain ⟨_,_,_,_,h⟩ := safe supply bias 0 5 11 (by decide) (by decide) (by decide) n
    exact h p first
  · obtain ⟨_,_,_,_,h⟩ := safe supply bias 1 3 7 (by decide) (by decide) (by decide) n
    exact h p second

end
end OMA.R_oeis_a257717_R1_H1_R1
