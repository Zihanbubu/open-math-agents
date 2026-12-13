import FormalConjectures.OEIS.«236998»

/-!
# Sifted near factors and a shifted pronic equation
Credit: @Zihanbubu

Count indices, not representations. On the interior interval the totient
product is divisible by four. A factor gap at most four thus gives either
a square or a shifted pronic equation on the thin 4 mod 8 stratum.
H1 asks for supply relative to a local sieve capped logarithmically.
H2 asks only for an upper bound on the shifted equation. Both are open.
-/
namespace OMA.R_OeisA236998_conjecture_2_R2
open Finset

open scoped Classical in
def H1 : Prop := ∀ n : ℕ, 20 < n →
  let I := (range n).filter fun k => 2 < k ∧ 2*k < n
  let a := fun k : ℕ => k.totient * (n-k).totient
  let qr := fun m : ℕ => ∃ x : ℕ, m%105 = (x*x)%105
  let S := I.filter fun k => qr (a k + 1) ∧
    ∃ d e : ℕ, a k + 1 = d*e ∧ d ≤ e ∧ e ≤ d + 4
  let T := I.filter fun k => a k % 8 = 4 ∧ qr (a k + 1) ∧ qr (a k + 5)
  min T.card (1 + Nat.log 2 n / 10) < S.card

open scoped Classical in
def H2 : Prop := ∀ n : ℕ, 20 < n →
  let I := (range n).filter fun k => 2 < k ∧ 2*k < n
  let a := fun k : ℕ => k.totient * (n-k).totient
  let qr := fun m : ℕ => ∃ x : ℕ, m%105 = (x*x)%105
  let B := I.filter fun k => a k % 8 = 4 ∧ qr (a k + 1) ∧
    ∃ u : ℕ, a k + 4 = 4*u*(u+1)
  B.card ≤ 1 + Nat.log 2 n / 10

lemma gap {a d e : ℕ} (h : 4 ∣ a) (he : a + 1 = d*e)
    (hl : d ≤ e) (hu : e ≤ d+4) (hn : ¬ IsSquare (a+1)) :
    a % 8 = 4 ∧ ∃ u : ℕ, a + 4 = 4*u*(u+1) := by
  have hmod : (d%4)*(e%4)%4 = 1 := by
    rw [← Nat.mul_mod, ← he]
    omega
  have hd : d%4 = 1 ∨ d%4 = 3 := by
    have h₀ : d%4 = 0 ∨ d%4 = 1 ∨ d%4 = 2 ∨ d%4 = 3 := by omega
    rcases h₀ with h₀|h₀|h₀|h₀ <;> rw [h₀] at hmod <;> omega
  have hdif : e = d + 4 := by
    have hne : d ≠ e := by
      rintro rfl
      exact hn ⟨d, he⟩
    rcases hd with h₀|h₀ <;> rw [h₀] at hmod <;> omega
  let u := d / 2 + 1
  have du : d + 1 = 2*u := by unfold u; omega
  have eq : a + 4 = 4*u*(u+1) := by
    rw [hdif] at he
    nlinarith [congrArg (fun x : ℕ => x*x) du]
  have hv : 2 ∣ u*(u+1) := by
    rcases Nat.even_or_odd u with h₀|h₀
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h₀) _
    · obtain ⟨v,hv⟩ := h₀
      exact dvd_mul_of_dvd_right (by omega : 2 ∣ u+1) _
  rw [mul_assoc] at eq
  exact ⟨by omega, u, by rw [mul_assoc]; exact eq⟩

theorem main : H1 → H2 → type_of% @OeisA236998.conjecture_2 := by
  classical
  intro h₁ h₂ n hn
  let I := (range n).filter fun k => 2 < k ∧ 2*k < n
  let a := fun k : ℕ => k.totient * (n-k).totient
  let qr := fun m : ℕ => ∃ x : ℕ, m%105 = (x*x)%105
  let S := I.filter fun k => qr (a k + 1) ∧
    ∃ d e : ℕ, a k + 1 = d*e ∧ d ≤ e ∧ e ≤ d + 4
  let T := I.filter fun k => a k % 8 = 4 ∧ qr (a k + 1) ∧ qr (a k + 5)
  let B := I.filter fun k => a k % 8 = 4 ∧ qr (a k + 1) ∧
    ∃ u : ℕ, a k + 4 = 4*u*(u+1)
  have lo : min T.card (1 + Nat.log 2 n / 10) < S.card := h₁ n hn
  have hi : B.card ≤ 1 + Nat.log 2 n / 10 := h₂ n hn
  have bt : B ⊆ T := by
    intro k hk
    obtain ⟨hk,h8,hq,u,hu⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hk,h8,hq,2*u+1,?_⟩
    exact congrArg (fun x : ℕ => x % 105) (show a k + 5 = (2*u+1)*(2*u+1) by nlinarith)
  by_contra h
  apply (not_le_of_gt lo)
  have sb : S ⊆ B := by
    intro k hk
    obtain ⟨hk,hq,d,e,he,hl,hu⟩ := mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := (mem_filter.mp hk).2
    have hd : 4 ∣ a k := by
      obtain ⟨x,hx⟩ := Nat.totient_even hk₁
      obtain ⟨y,hy⟩ := Nat.totient_even (show 2 < n-k by omega)
      refine ⟨x*y, ?_⟩
      unfold a
      rw [hx, hy]
      ring
    obtain ⟨h8,hp⟩ := gap hd he hl hu (fun hs => h ⟨k,by omega,hk₂,hs⟩)
    exact mem_filter.mpr ⟨hk,h8,hq,hp⟩
  exact (card_le_card sb).trans (le_min (card_le_card bt) hi)

end OMA.R_OeisA236998_conjecture_2_R2
