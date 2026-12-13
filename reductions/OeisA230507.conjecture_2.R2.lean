import FormalConjectures.OEIS.«230507»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA230507_conjecture_2_R2

/- Distance-three autocorrelation of holes in the MIXED sumset.
Contrast R1.H2.R1, which uses a normalized moment for plus-plus rows.
Both quantitative hypotheses are conjectural. -/
open Finset
def H1 : Prop := ∀ X : ℕ, 5 ≤ X →
  let P := fun x : ℕ => (2*x+1).Prime ∧ (2*x^4-1).Prime
  (if X < 9 then 0 else 2 + X/(Nat.log 2 X+1)^4) <
    ((Icc 1 X).filter fun x => x+3 ≤ X ∧ P x ∧ P (x+3)).card

open scoped Classical in
def H2 : Prop := ∀ X : ℕ, 5 ≤ X →
  let hole := fun m : ℕ => ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ y+z=m ∧
    (2*y+1).Prime ∧ (2*z-1).Prime ∧ (2*y^4-1).Prime ∧ (2*z^4-1).Prime
  ((Icc X (2*X+1)).filter fun m => m+3 ≤ 2*X+1 ∧ hole m ∧ hole (m+3)).card ≤
    if X < 9 then 0 else 2 + X/(Nat.log 2 X+1)^4

theorem main : H1 → H2 → type_of% @OeisA230507.conjecture_2 := by
  classical
  intro supply gaps n hn
  by_cases hn9 : n = 9
  · subst n
    refine ⟨2,5,2, ?_⟩
    norm_num
  let X := n/2
  have hx : 5 ≤ X := by unfold X; omega
  by_contra bad
  have missing (x m : ℕ) (h : 0 < x) (he : x+m=n)
      (hp : (2*x+1).Prime ∧ (2*x^4-1).Prime) :
      ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ y+z=m ∧
      (2*y+1).Prime ∧ (2*z-1).Prime ∧ (2*y^4-1).Prime ∧ (2*z^4-1).Prime := by
    rintro ⟨y,z,hy,hz,e,a,b,c,d⟩
    exact bad ⟨x,y,z,h,hy,hz,by omega,hp.1,a,b,hp.2,c,d⟩
  apply not_le_of_gt (supply X hx)
  refine le_trans ?_ (gaps X hx)
  apply card_le_card_of_injOn (fun x => n-(x+3))
  · intro x h
    obtain ⟨hm,hl,hp,hq⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    have b : 2*X ≤ n ∧ n ≤ 2*X+1 := by unfold X; omega
    simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩,by omega,
      missing (x+3) (n-(x+3)) (by omega) (by omega) hq, missing x (n-(x+3)+3) h1 (by omega) hp⟩
  · intro x h y g e
    have hx' := (mem_filter.mp h).2.1
    have hy' := (mem_filter.mp g).2.1
    dsimp at e
    unfold X at hx' hy'
    omega

end OMA.R_OeisA230507_conjecture_2_R2
