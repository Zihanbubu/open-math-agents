import FormalConjectures.OEIS.«262781»

/-!
# Shifted odd legs and the global proper-power budget
Compare the spherical mass over prime powers with an estimate independent
of any representation problem. Small bases are tested separately.
Related witness conversions: perturbedmuffin, board 538955 and 538971.
Credit: @Zihanbubu
-/
namespace OMA.R_OeisA262781_conjecture_1_R2
open Finset OeisA262781

open scoped Classical in
def H1 : Prop := ∀ n : ℕ, 6 < n →
  let leg := fun m : ℕ => ∃ x z : ℕ, x ≤ n ∧ 1 ≤ z ∧ z ≤ n ∧
    (2*m-1)^2 + (2*x)^2 + 4*Nat.totient (z^2) = 4*n+1
  (∃ p : ℕ, p.Prime ∧ p ≤ 7 ∧ leg p) ∨
  Nat.sqrt n * Nat.sqrt (Nat.sqrt n) / 2 <
    ∑ m ∈ (Icc 2 n).filter (fun m => 7 < m.minFac ∧
      (∃ i : ℕ, m = m.minFac^(i+1)) ∧ leg m), m.minFac^2

open scoped Classical in
def H2 : Prop := ∀ n : ℕ, 6 < n →
  (∑ m ∈ (Icc 2 n).filter (fun m => 7 < m.minFac ∧
    (∃ i : ℕ, m = m.minFac^(i+2)) ∧ m*(m-1) ≤ n), m.minFac^2)
    ≤ Nat.sqrt n * Nat.sqrt (Nat.sqrt n) / 2

lemma hit {x y z n : ℕ} (hx : x ≤ n) (hy : 1 ≤ y) (h : y ≤ z)
    (hz : z ≤ n) (hp : y.Prime ∨ z.Prime)
    (he : x^2 + Nat.totient (y^2) + Nat.totient (z^2) = n) :
    0 < a n := by
  unfold a
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,mem_range.mpr (by omega),?_⟩
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨y,mem_Ico.mpr (by omega),?_⟩
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,mem_Ico.mpr (by omega),?_⟩
  simp [hp,he]

lemma unpack {m x z n : ℕ} (hm : 2 ≤ m)
    (h : (2*m-1)^2 + (2*x)^2 + 4*Nat.totient (z^2) = 4*n+1) :
    x^2 + m*(m-1) + Nat.totient (z^2) = n := by
  have h₁ : 2*m-1 = m+(m-1) := by omega
  rw [h₁] at h
  nlinarith [show m-1+1 = m by omega,
    congrArg (fun k : ℕ => k^2) (show m-1+1 = m by omega),
    congrArg (fun k : ℕ => k*m) (show m-1+1 = m by omega)]

theorem main : H1 → H2 → type_of% @OeisA262781.conjecture_1 := by
  classical
  intro h₁ h₂ n hn
  let leg := fun m : ℕ => ∃ x z : ℕ, x ≤ n ∧ 1 ≤ z ∧ z ≤ n ∧
    (2*m-1)^2 + (2*x)^2 + 4*Nat.totient (z^2) = 4*n+1
  have win (p : ℕ) (hp : p.Prime) (w : leg p) : 0 < a n := by
    obtain ⟨x,z,hx,hz,hu,eq⟩ := w
    have e := unpack hp.two_le eq
    have pn : p ≤ n := by
      have := Nat.le_mul_of_pos_right p (show 0 < p-1 by have := hp.two_le; omega)
      omega
    have et : Nat.totient (p^2) = p*(p-1) := by
      simpa using Nat.totient_prime_pow_succ hp 1
    rw [← et] at e
    rcases le_total p z with h|h
    · exact hit hx hp.pos h hu (Or.inl hp) e
    · exact hit hx hz h pn (Or.inr hp) (by omega)
  rcases h₁ n hn with ⟨p,hp,_,w⟩|lo
  · exact win p hp w
  by_contra bad
  apply not_le_of_gt lo
  refine le_trans (sum_le_sum_of_subset ?_) (h₂ n hn)
  intro m hm
  obtain ⟨hi,hp,⟨i,eq⟩,w⟩ := mem_filter.mp hm
  have h2 := (mem_Icc.mp hi).1
  refine mem_filter.mpr ⟨hi,hp,?_,?_⟩
  · cases i with
    | zero =>
      rw [pow_one] at eq
      have hpr := Nat.minFac_prime (by omega : m ≠ 1)
      exact (bad (win m (by apply (show m.minFac.Prime → m.Prime from Eq.mp (congrArg Nat.Prime eq.symm)); exact hpr) w)).elim
    | succ i => exact ⟨i,eq⟩
  · obtain ⟨x,z,_,_,_,e⟩ := w
    have := unpack h2 e
    omega

end OMA.R_OeisA262781_conjecture_1_R2
