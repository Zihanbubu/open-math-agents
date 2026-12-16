import OMAReductions.R_OeisA234694_conjecture_1_R1_H2_R1
import Mathlib

/-! Re-index by j = n-k. Compare a prime-power count with an
exceptional set defined on the full interval of prime indices. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA234694_conjecture_1_R1_H2_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

private def P (j : ℕ) := Nat.nth Nat.Prime (j-1)
private def offset (n j : ℕ) := n-j+P j
private def residual (p : ℕ) := P p-p+1

private def broad (n : ℕ) :=
  (Ico 2 n).filter fun j => (offset n j).Prime ∧ IsPrimePow (residual (offset n j))

private def exceptional (n : ℕ) :=
  (Ioc n (P n)).filter fun p => p.Prime ∧
    ∃ a e : ℕ, a.Prime ∧ 2 ≤ e ∧ a^e = residual p

private theorem P_growth {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    j-i+P i ≤ P j := by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat (j-i) (i-1)
  rw [show j-i+(i-1) = j-1 by omega] at h
  exact h

private theorem P_odd {i : ℕ} (hi : 2 ≤ i) : P i % 2 = 1 := by
  have h := Nat.add_two_le_nth_prime (i-1)
  exact (Nat.prime_nth_prime (i-1)).eq_two_or_odd.resolve_left (by omega)

private theorem distinct {n i j : ℕ} (hi : i ∈ Ico 2 n) (hj : j ∈ Ico 2 n)
    (lt : i < j) : offset n i < offset n j := by
  obtain ⟨i2,in'⟩ := mem_Ico.mp hi
  obtain ⟨j2,jn⟩ := mem_Ico.mp hj
  have h := P_growth (i:=i) (j:=i+1) (by omega) (by omega)
  have h' := P_growth (i:=i+1) (j:=j) (by omega) (by omega)
  have x := P_odd i2
  have y := P_odd (i:=i+1) (by omega)
  unfold offset
  omega

private theorem injective (n : ℕ) : Set.InjOn (offset n) ↑(broad n) := by
  intro i hi j hj he
  have u := (mem_filter.mp hi).1
  have v := (mem_filter.mp hj).1
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((distinct u v lt).ne he)
  · exact eq
  · exact False.elim ((distinct v u gt).ne he.symm)

private theorem bounds {n j : ℕ} (hj : j ∈ Ico 2 n) : offset n j ∈ Ioc n (P n) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have h : j-1+2 ≤ P j := Nat.add_two_le_nth_prime (j-1)
  exact mem_Ioc.mpr ⟨by unfold offset; omega,P_growth (by omega) hi.le⟩

/-- A lower bound with a von Mangoldt support condition on the second value. -/
def H1 : Prop := ∀ n : ℕ, 60 < n → n % 2 = 1 →
    Nat.sqrt n < 7 * (broad n).card

/-- A one-variable upper bound independent of the offset parametrization. -/
def H2 : Prop := ∀ n : ℕ, 60 < n → n % 2 = 1 →
    7 * (exceptional n).card ≤ Nat.sqrt n

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 n hn odd
  have h := h1 n hn odd
  have e := h2 n hn odd
  have c := card_image_of_injOn (injective n)
  obtain ⟨p,hp,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show (exceptional n).card < ((broad n).image (offset n)).card by omega)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hp',hw⟩ := mem_filter.mp hj
  obtain ⟨a,k,ap,kp,ak⟩ := (isPrimePow_nat_iff _).mp hw
  have ke : k = 1 := by
    by_contra hk
    exact hout (mem_filter.mpr ⟨bounds hr,hp',a,k,ap,by omega,ak⟩)
  rw [ke,pow_one] at ak
  have prime : (residual (offset n j)).Prime := ak ▸ ap
  obtain ⟨lo,hi⟩ := mem_Ico.mp hr
  let f (t : ℕ) := if (t + P (n-t)).Prime ∧ (residual (t + P (n-t))).Prime then 1 else 0
  change 0 < ∑ t ∈ Ico 1 n, f t
  have hmem : n-j ∈ Ico 1 n := mem_Ico.mpr (by omega)
  apply lt_of_lt_of_le _ (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hmem)
  unfold f
  rw [show n-(n-j) = j by omega,if_pos (show (n-j+P j).Prime ∧
    (residual (n-j+P j)).Prime from ⟨hp',prime⟩)]
  exact Nat.zero_lt_one

end
end OMA.R_OeisA234694_conjecture_1_R1_H2_R1_H2_R1

