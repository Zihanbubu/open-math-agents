import OMAStatements.S_oeis_a366833
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a366833_R1
open Finset OMA.S_oeis_a366833
open scoped Classical
noncomputable section

private theorem jump {x p z : ℕ} (h : x < p) (hp : p.Prime) (le : p ≤ z) :
    Nat.primeCounting x < Nat.primeCounting z := by
  apply lt_of_lt_of_le _ (Nat.monotone_primeCounting le)
  have left := Nat.monotone_primeCounting' (show x+1 ≤ p from h)
  change Nat.count Nat.Prime (x+1) ≤ Nat.count Nat.Prime p at left
  change Nat.count Nat.Prime (x+1) < Nat.count Nat.Prime (p+1)
  conv_rhs => rw [Nat.count_succ,if_pos hp]
  omega

private theorem small (S : Set ℕ)
    (no : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → False) :
    ∃ x y : ℕ, S ⊆ {x,y} := by
  by_cases ex : ∃ x, x ∈ S
  · let x := Nat.find ex
    have hx : x ∈ S := Nat.find_spec ex
    by_cases ey : ∃ y ∈ S, x < y
    · let y := Nat.find ey
      have hy : y ∈ S ∧ x < y := Nat.find_spec ey
      refine ⟨x,y,?_⟩
      intro z hz
      have h : x ≤ z := Nat.find_min' ex hz
      rcases h.eq_or_lt with he|hl
      · exact Or.inl he.symm
      have yz : y ≤ z := Nat.find_min' ey ⟨hz,hl⟩
      exact Or.inr (le_antisymm (le_of_not_gt (no x hx y hy.1 z hz hy.2)) yz)
    · refine ⟨x,x,?_⟩
      intro z hz
      have h : x ≤ z := Nat.find_min' ex hz
      exact Or.inl (le_antisymm (le_of_not_gt fun l => ey ⟨z,hz,l⟩) h)
  · exact ⟨0,0,fun z hz => False.elim (ex ⟨z,hz⟩)⟩

def H1 : Prop := ∀ x : ℕ, IsPrimePow x → ¬x.Prime →
  ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (Nat.log 2 x)^2 / 2 + 2

def H2 : Prop := ∀ x y z : ℕ, IsPrimePow x → ¬x.Prime →
  IsPrimePow y → ¬y.Prime → IsPrimePow z → ¬z.Prime → x < y → y < z →
  z ≤ x + (Nat.log 2 x)^2 / 2 + 2 →
  (x = 25 ∧ 32 ≤ z) ∨ (x = 121 ∧ 128 ≤ z) ∨ (x = 2187 ∧ 2209 ≤ z)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366833.main := by
  intro gaps clusters n hn
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have pc : Nat.primeCounting p = n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1) + 1) = n
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  let S := {q : ℕ | IsPrimePow q ∧ Nat.primeCounting q = n}
  let R := {q : ℕ | q ∈ S ∧ ¬q.Prime}
  have unique (q : ℕ) (hq : q ∈ S) (pr : q.Prime) : q = p := by
    rcases lt_trichotomy q p with h|h|h
    · exact False.elim ((jump h hp le_rfl).ne (hq.2.trans pc.symm))
    · exact h
    · exact False.elim ((jump h pr le_rfl).ne (pc.trans hq.2.symm))
  have cover : ∃ a b : ℕ, R ⊆ {a,b} := by
    apply small
    intro x hx y hy z hz l r
    have sep (v : ℕ) (hv : v.Prime) (xl : x < v) (vz : v ≤ z) : False :=
      (jump xl hv vz).ne (hx.1.2.trans hz.1.2.symm)
    obtain ⟨q,hq,lo,hi⟩ := gaps x hx.1.1 hx.2
    have close : z ≤ x + (Nat.log 2 x)^2 / 2 + 2 := by
      by_contra! h
      exact sep q hq lo (by omega)
    rcases clusters x y z hx.1.1 hx.2 hy.1.1 hy.2 hz.1.1 hz.2 l r close with h|h|h
    · exact sep 29 (by norm_num) (by omega) (by omega)
    · exact sep 127 (by norm_num) (by omega) (by omega)
    · exact sep 2203 (by norm_num) (by omega) (by omega)
  obtain ⟨a,b,sub⟩ := cover
  have inc : S ⊆ {p,a,b} := by
    intro q hq
    by_cases pr : q.Prime
    · exact Or.inl (unique q hq pr)
    · exact Or.inr (sub ⟨hq,pr⟩)
  have fin : S.Finite := (show ({p,a,b} : Set ℕ).Finite by simp).subset inc
  have pos : 0 < S.ncard := (Set.ncard_pos fin).mpr ⟨p,hp.prime.isPrimePow,pc⟩
  have h₁ := Set.ncard_le_ncard inc
  have h₂ := Set.ncard_insert_le p ({a,b} : Set ℕ)
  have h₃ := Set.ncard_insert_le a ({b} : Set ℕ)
  rw [Set.ncard_singleton] at h₃
  change S.ncard ∈ ({1,2,3} : Finset ℕ)
  simp only [mem_insert,mem_singleton]
  omega

end
end OMA.R_oeis_a366833_R1
