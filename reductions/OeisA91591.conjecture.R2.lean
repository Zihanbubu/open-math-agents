import FormalConjectures.OEIS.«91591»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA91591_conjecture_R2

/- A near-diagonal hyperbola in a square interval.
For a composite survivor the two factors are odd primes symmetric
about n+1. Their product spoils at most one slot congruent to 5 mod 6.
These are conditional estimates, not an assertion of twin prime asymptotics. -/
open Finset OeisA91591
def H1 : Prop := ∀ n : ℕ, 122 < n → n < 2048 →
  ∃ p ∈ Ioo (n^2) ((n+1)^2), p.Prime ∧ (p+2).Prime ∧ p+2 < (n+1)^2

def H2 : Prop := ∀ n : ℕ, 2048 ≤ n →
  n.sqrt / 4 < ((Ioo (n^2) ((n+1)^2)).filter fun p =>
    p%6=5 ∧ p+2 < (n+1)^2 ∧
    n+1 ≤ p.minFac+n.sqrt ∧ n+1 ≤ (p+2).minFac+n.sqrt).card

def H3 : Prop := ∀ n : ℕ, 2048 ≤ n →
  ((Icc 1 n.sqrt).filter fun d => (n+1-d).Prime ∧ (n+1+d).Prime).card ≤ n.sqrt / 4

set_option maxHeartbeats 600000 in
lemma diagonal {n v : ℕ} (hn : 2048 ≤ n) (lo : n^2 < v) (hi : v < (n+1)^2)
    (rough : n+1 ≤ v.minFac+n.sqrt) (bad : ¬ v.Prime) :
    ∃ d ∈ Icc 1 n.sqrt, (n+1-d).Prime ∧ (n+1+d).Prime ∧ v=(n+1-d)*(n+1+d) := by
  let r := v.minFac
  have hv : 1 < v := by nlinarith
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have rle : r ≤ n := by
    have a : r^2 ≤ v := Nat.minFac_sq_le_self (by omega) bad
    by_contra! h
    have := Nat.pow_le_pow_left (show n+1 ≤ r by omega) 2
    omega
  let d := n+1-r
  have de : r+d=n+1 := by unfold d; omega
  have dl : d ≤ n.sqrt := by change n+1 ≤ r+n.sqrt at rough; omega
  have ds : d^2 ≤ n := by
    have := Nat.pow_le_pow_left dl 2
    nlinarith only [this, Nat.sqrt_le n]
  have big : n < 2*r := by
    by_contra! z
    have h : 2*d ≥ n := by omega
    nlinarith only [Nat.pow_le_pow_left h 2, ds, hn]
  obtain ⟨s,e⟩ := Nat.minFac_dvd v
  change v=r*s at e
  have u : s < n+1+d+2 := by
    by_contra! z
    have h := Nat.mul_le_mul_left r z
    have eq : r*(n+1+d)+d^2=(n+1)^2 := by rw [← de]; ring
    nlinarith only [h,eq,big,ds,hi,e]
  have l : n+1+d ≤ s+1 := by
    by_contra! z
    have h := Nat.mul_le_mul_left r (show s+2 ≤ n+1+d by omega)
    have eq : r*(n+1+d)+d^2=(n+1)^2 := by rw [← de]; ring
    have hd : 2*d ≤ d^2+1 := by nlinarith
    nlinarith only [h,eq,lo,e,de,hd]
  have hs : s.Prime := by
    by_contra h
    have sd : s ∣ v := by rw [e]; exact dvd_mul_left _ _
    have lr : r ≤ s.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
        ((Nat.minFac_dvd s).trans sd)
    have le : r^2 ≤ s := (Nat.pow_le_pow_left lr 2).trans (Nat.minFac_sq_le_self (by omega) h)
    nlinarith only [le,show 10 ≤ r by omega,show s ≤ 4*r+2 by omega]
  obtain ⟨a,ha⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := hs.odd_of_ne_two (by omega)
  have se : s=n+1+d := by omega
  refine ⟨d,mem_Icc.mpr ⟨by omega,dl⟩,?_,?_,?_⟩
  · rwa [show n+1-d=r by omega]
  · rwa [← se]
  · rwa [show n+1-d=r by omega,← se]

theorem main : H1 → H2 → H3 → type_of% @OeisA91591.conjecture := by
  intro small supply pairs n hn
  unfold a
  apply card_pos.mpr
  by_cases low : n < 2048
  · obtain ⟨p,hp,h⟩ := small n hn low
    exact ⟨p,mem_filter.mpr ⟨hp,h⟩⟩
  replace low := le_of_not_gt low
  let g := fun d : ℕ => (n+1-d)*(n+1+d)
  let slot := fun d : ℕ => if g d % 6 = 5 then g d else g d-2
  let D := (Icc 1 n.sqrt).filter fun d => (n+1-d).Prime ∧ (n+1+d).Prime
  by_contra miss
  apply not_le_of_gt (supply n low)
  refine le_trans (card_le_card (t := D.image slot) ?_) (card_image_le.trans (pairs n low))
  intro p hp
  obtain ⟨hi,hmod,hu,h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨l,u⟩ := mem_Ioo.mp hi
  by_cases pr : p.Prime
  · have bad : ¬ (p+2).Prime := fun h => miss ⟨p,mem_filter.mpr ⟨hi,pr,h,hu⟩⟩
    obtain ⟨d,hd,a,b,e⟩ := diagonal low (by omega : n^2 < p+2) hu h₂ bad
    refine mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,a,b⟩,?_⟩
    change p+2 = g d at e
    unfold slot
    rw [← e,if_neg (by omega : (p+2)%6 ≠ 5)]
    omega
  · obtain ⟨d,hd,a,b,e⟩ := diagonal low l u h₁ pr
    refine mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,a,b⟩,?_⟩
    change p = g d at e
    unfold slot
    rw [← e,if_pos hmod]

end OMA.R_OeisA91591_conjecture_R2
