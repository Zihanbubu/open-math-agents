import OMAReductions.R_OeisA256544_conjecture_R1
-- Credit: @Zihanbubu
/-!
Sun, OEIS A256544. In view of the single-residue obstruction in notes
#1662036 and #1662053, keep *all* residues on two adjacent central shells.
The first estimate involves only one-coordinate weights, the second
only pair interactions. Neither imposes a preferred residue triple.
-/
namespace OMA.R_OeisA256544_conjecture_R1_H2_R1
open Nat Finset

private theorem gap (m n x y z : ℕ) (hm : 0 < m)
    (hs : 2*(x+y+z)+2 = 2*m*n+3*m ∨ 2*(x+y+z)+4 = 2*m*n+3*m)
    (hne : n ≠ x/m + y/m + z/m) :
    let d := fun a : ℕ => 2 * (↑(a % m) : ℤ) + 1 - m
    (2*(m : ℤ)-1)^2 ≤ d x ^ 2 + d y ^ 2 + d z ^ 2 +
      2*(d x*d y + d y*d z + d z*d x) := by
  intro d
  have hx := Nat.mod_add_div x m
  have hy := Nat.mod_add_div y m
  have hz := Nat.mod_add_div z m
  have key : 2*(m : ℤ)-1 ≤ d x + d y + d z ∨ d x + d y + d z ≤ -(2*(m : ℤ)-1) := by
    dsimp [d]
    rcases lt_or_gt_of_ne hne with h|h
    · right
      have hh := Nat.mul_le_mul_left m (show n+1 ≤ x/m+y/m+z/m from h)
      simp only [Nat.mul_add, Nat.mul_one] at hh
      simp only [Nat.mul_assoc] at hs
      omega
    · left
      have hh := Nat.mul_le_mul_left m (show x/m+y/m+z/m+1 ≤ n from h)
      simp only [Nat.mul_add, Nat.mul_one] at hh
      simp only [Nat.mul_assoc] at hs
      omega
  rcases key with h|h
  · linarith only [pow_le_pow_left₀ (by omega : 0 ≤ 2*(m : ℤ)-1) h 2]
  · linarith only [pow_le_pow_left₀ (by omega : 0 ≤ 2*(m : ℤ)-1)
      (show 2*(m : ℤ)-1 ≤ -(d x+d y+d z) by omega) 2]

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
    (∀ p : ℕ, p.Prime → Odd p → ¬p^2 ∣ m) → ∀ n : ℕ, m^7 < 128*n →
    let R := range (2*m*n + 3*m + 1)
    let S := (R ×ˢ R ×ˢ R).filter fun t =>
      let w := 2*(triangular t.1 + triangular t.2.1 + triangular t.2.2)
      w + 2 = 2*m*n + 3*m ∨ w + 4 = 2*m*n + 3*m
    let D := fun x : ℕ => 2 * (↑(triangular x % m) : ℤ) + 1 - m
    let L : ℤ := if m = 2 then 3 else 2*(m : ℤ)^2
    (∑ t ∈ S, ((D t.1)^2 + (D t.2.1)^2 + (D t.2.2)^2)) ≤ S.card * L

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
    (∀ p : ℕ, p.Prime → Odd p → ¬p^2 ∣ m) → ∀ n : ℕ, m^7 < 128*n →
    let R := range (2*m*n + 3*m + 1)
    let S := (R ×ˢ R ×ˢ R).filter fun t =>
      let w := 2*(triangular t.1 + triangular t.2.1 + triangular t.2.2)
      w + 2 = 2*m*n + 3*m ∨ w + 4 = 2*m*n + 3*m
    let D := fun x : ℕ => 2 * (↑(triangular x % m) : ℤ) + 1 - m
    let L : ℤ := if m = 2 then 3 else 2*(m : ℤ)^2
    (∑ t ∈ S, 2*(D t.1*D t.2.1 + D t.2.1*D t.2.2 + D t.2.2*D t.1)) <
      S.card * ((2*(m : ℤ)-1)^2 - L)

theorem main : H1 → H2 → OMA.R_OeisA256544_conjecture_R1.H2 := by
  intro h1 h2 m hm he hp n hn
  let R := range (2*m*n + 3*m + 1)
  let S := (R ×ˢ R ×ˢ R).filter fun t =>
    let w := 2*(triangular t.1 + triangular t.2.1 + triangular t.2.2)
    w + 2 = 2*m*n + 3*m ∨ w + 4 = 2*m*n + 3*m
  let D := fun x : ℕ => 2 * (↑(triangular x % m) : ℤ) + 1 - m
  let L : ℤ := if m = 2 then 3 else 2*(m : ℤ)^2
  have ha : (∑ t ∈ S, ((D t.1)^2 + (D t.2.1)^2 + (D t.2.2)^2)) ≤ S.card * L :=
    h1 m hm he hp n hn
  have hb : (∑ t ∈ S, 2*(D t.1*D t.2.1 + D t.2.1*D t.2.2 + D t.2.2*D t.1)) <
      S.card * ((2*(m : ℤ)-1)^2 - L) := h2 m hm he hp n hn
  by_contra! bad
  have hh : (∑ _t ∈ S, (2*(m : ℤ)-1)^2) ≤
      ∑ t ∈ S, ((D t.1)^2 + (D t.2.1)^2 + (D t.2.2)^2 +
        2*(D t.1*D t.2.1 + D t.2.1*D t.2.2 + D t.2.2*D t.1)) := by
    apply sum_le_sum
    intro t ht
    exact gap m n (triangular t.1) (triangular t.2.1) (triangular t.2.2) hm (mem_filter.mp ht).2 (bad t.1 t.2.1 t.2.2)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at hh
  linarith only [ha,hb,hh]
end OMA.R_OeisA256544_conjecture_R1_H2_R1
