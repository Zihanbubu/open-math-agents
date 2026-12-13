import FormalConjectures.OEIS.«238568»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA238568_conjecture_5_R2
open Finset
/-! Use the support of the von Mangoldt function with the square contribution removed.
The loss can be bounded by a count of prime bases, without exponent multiplicity. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 5000 →
  ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1)

def H2 : Prop := ∀ n : ℕ, 5000 < n →
  let a := Nat.primeCounting (n^2)
  n/(5*(n.log2+1)) <
    (((Ioo 0 n).image fun k => a + Nat.primeCounting (k*n) - 1).filter fun v =>
      a ≤ v ∧ v < 2*a ∧ IsPrimePow v ∧ v.sqrt^2 ≠ v).card

def H3 : Prop := ∀ n : ℕ, 5000 < n →
  let a := Nat.primeCounting (n^2)
  ((range (2*a)).filter fun p => p.Prime ∧ p^3 < 2*a).card ≤ n/(5*(n.log2+1))

private theorem rigid {p k l a : ℕ} (hp : 2 ≤ p) (lo : a ≤ p^k) (hi : p^l < 2*a) :
    l ≤ k := by
  by_contra! h
  have z : p^(k+1) ≤ p^l := Nat.pow_le_pow_right (by omega) h
  rw [pow_succ] at z
  exact (not_le.mpr hi) (le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul lo hp) z)

theorem main : H1 → H2 → H3 → type_of% @OeisA238568.conjecture_5 := by
  intro low supply err n hn
  by_cases small : n ≤ 5000
  · exact low n hn small
  have big := Nat.lt_of_not_ge small
  let a := Nat.primeCounting (n^2)
  let S := (((Ioo 0 n).image fun k => a + Nat.primeCounting (k*n) - 1).filter fun v =>
      a ≤ v ∧ v < 2*a ∧ IsPrimePow v ∧ v.sqrt^2 ≠ v)
  by_contra miss
  have rep (v : ℕ) (hv : v ∈ S) : ∃ k : ℕ, 3 ≤ k ∧ v = v.minFac^k ∧ v.minFac.Prime := by
    obtain ⟨hm,_,_,pp,ns⟩ := mem_filter.mp hv
    obtain ⟨i,hi,e⟩ := mem_image.mp hm
    obtain ⟨l,u⟩ := mem_Ioo.mp hi
    obtain ⟨p,k,pr,pos,eq⟩ := (isPrimePow_nat_iff v).mp pp
    have bad : ¬v.Prime := fun h => miss ⟨i,l,u,by rw [← e] at h; exact h⟩
    clear e
    subst v
    rw [pr.pow_minFac pos.ne']
    refine ⟨k,?_,rfl,pr⟩
    by_contra! h
    rcases (by omega : k = 1 ∨ k = 2) with h1|h2
    · exact bad (by simpa [h1] using pr)
    · exact ns (by rw [h2,Nat.sqrt_eq'])
  apply not_le_of_gt (supply n big)
  refine le_trans ?_ (err n big)
  change S.card ≤ _
  apply card_le_card_of_injOn Nat.minFac
  · intro v hv
    obtain ⟨k,hk,e,pr⟩ := rep v hv
    have u := (mem_filter.mp hv).2.2.1
    have cube : v.minFac^3 < 2*a := calc
      _ ≤ v.minFac^k := Nat.pow_le_pow_right pr.pos hk
      _ = v := e.symm
      _ < _ := u
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right pr.pos (by decide : 1 ≤ 3)) cube),pr,cube⟩
  · intro x hx y hy he
    obtain ⟨k,_,ek,pr⟩ := rep x hx
    obtain ⟨l,_,el,_⟩ := rep y hy
    rw [← he] at el
    obtain ⟨_,lx,ux,_⟩ := mem_filter.mp hx
    obtain ⟨_,ly,uy,_⟩ := mem_filter.mp hy
    rw [ek] at lx ux
    rw [el] at ly uy
    have eq := le_antisymm (rigid pr.two_le ly ux) (rigid pr.two_le lx uy)
    exact ek.trans ((congrArg (fun j => x.minFac ^ j) eq).trans el.symm)
end OMA.R_OeisA238568_conjecture_5_R2
