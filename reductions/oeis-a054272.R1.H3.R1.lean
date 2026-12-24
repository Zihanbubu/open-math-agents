import OMAReductions.R_oeis_a054272_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a054272_R1_H3_R1
open Finset OMA.S_oeis_a054272
open scoped Classical
noncomputable section

def H1 : Prop := ∀ p : ℕ, ∀ hp : p.Prime,
  let C := fun r : Fin p => if r.val = 0 then 2 else r.val % 2
  let τ := Equiv.swap (⟨0,hp.pos⟩ : Fin p) (⟨p-1,by have := hp.pos; omega⟩ : Fin p)
  ∀ t : ℕ, t < 2 → ∀ S : Finset {r : Fin p // C r = t},
    2*S.card ≤ Fintype.card {r : Fin p // C r = t} + 1 →
    S.card ≤ (univ.filter (fun y : {r : Fin p // C r = t} =>
      ∃ x ∈ S, IsPrimeCell p x.val (τ y.val))).card

def H2 : Prop := ∀ p : ℕ, ∀ hp : p.Prime,
  let C := fun r : Fin p => if r.val = 0 then 2 else r.val % 2
  let τ := Equiv.swap (⟨0,hp.pos⟩ : Fin p) (⟨p-1,by have := hp.pos; omega⟩ : Fin p)
  ∀ t : ℕ, t < 2 → ∀ S : Finset {r : Fin p // C r = t},
    2*S.card ≤ Fintype.card {r : Fin p // C r = t} + 1 →
    S.card ≤ (univ.filter (fun y : {r : Fin p // C r = t} =>
      ∃ x ∈ S, IsPrimeCell p y.val (τ x.val))).card

theorem smallHall {α : Type} [Fintype α] (R : α → α → Prop)
    (hr : ∀ S : Finset α, 2*S.card ≤ Fintype.card α + 1 →
      S.card ≤ (univ.filter (fun y => ∃ x ∈ S, R x y)).card)
    (hc : ∀ S : Finset α, 2*S.card ≤ Fintype.card α + 1 →
      S.card ≤ (univ.filter (fun y => ∃ x ∈ S, R y x)).card) :
    ∃ e : Equiv.Perm α, ∀ x, R x (e x) := by
  suffices h : ∀ S : Finset α, S.card ≤ (univ.filter (fun y => ∃ x ∈ S, R x y)).card by
    obtain ⟨f,hf,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp h
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),ok⟩
  intro S
  by_cases h : 2*S.card ≤ Fintype.card α + 1
  · exact hr S h
  let N := univ.filter fun y => ∃ x ∈ S, R x y
  obtain ⟨T,hT,eq⟩ := Finset.exists_subset_card_eq
    (show Fintype.card α / 2 ≤ S.card by omega)
  have sub : (univ.filter fun y => ∃ x ∈ T, R x y) ⊆ N := by
    intro y hy
    obtain ⟨u,x,hx,r⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨u,x,hT hx,r⟩
  have l := (hr T (by omega)).trans (card_le_card sub)
  have a : 2*(Nᶜ).card ≤ Fintype.card α + 1 := by
    rw [card_compl]
    omega
  have sub' : (univ.filter fun y => ∃ x ∈ Nᶜ, R y x) ⊆ Sᶜ := by
    intro y hy
    obtain ⟨_,x,hx,r⟩ := mem_filter.mp hy
    exact mem_compl.mpr (fun hs => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,y,hs,r⟩))
  have l' := (hc _ a).trans (card_le_card sub')
  rw [card_compl,card_compl] at l'
  have s := card_le_univ S
  change S.card ≤ N.card
  omega

theorem main : H1 → H2 → OMA.R_oeis_a054272_R1.H3 := by
  intro rows cols p hp
  let C := fun r : Fin p => if r.val = 0 then 2 else r.val % 2
  let τ := Equiv.swap (⟨0,hp.pos⟩ : Fin p) (⟨p-1,by have := hp.pos; omega⟩ : Fin p)
  have block (t : ℕ) : ∃ e : Equiv.Perm {r : Fin p // C r = t},
      ∀ x, IsPrimeCell p x.val (τ (e x).val) := by
    by_cases h : t < 2
    · exact smallHall (fun x y : {r : Fin p // C r = t} => IsPrimeCell p x.val (τ y.val))
        (rows p hp t h) (cols p hp t h)
    refine ⟨Equiv.refl _,?_⟩
    intro x
    have e : x.val = (⟨0,hp.pos⟩ : Fin p) := by
      apply Fin.ext
      have u := x.property
      unfold C at u
      change x.val.val = 0
      split at u <;> omega
    change IsPrimeCell p x.val (τ x.val)
    unfold τ IsPrimeCell
    rw [e,Equiv.swap_apply_left]
    change Nat.Prime (0*p+(p-1)+1)
    rw [zero_mul,zero_add,Nat.sub_add_cancel hp.pos]
    exact hp
  choose e he using block
  let σ := (Equiv.sigmaFiberEquiv C).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv C))
  exact ⟨σ.trans τ,fun r => he (C r) ⟨r,rfl⟩⟩

end
end OMA.R_oeis_a054272_R1_H3_R1
