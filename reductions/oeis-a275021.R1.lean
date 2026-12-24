import OMAStatements.S_oeis_a275021
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a275021_R1
open Finset OMA.S_oeis_a275021
open scoped Classical
noncomputable section

def H1 : Prop := ∀ K : ℕ, ∃ k > K, 2^(2*k) < 4*k^2*((Ico (2^(2*k)) (2^(2*k+1))).filter fun n =>
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∧
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n+4 = p^e)).card

def H2 : Prop := ∃ C : ℕ, ∀ k ≥ 1, k^3*((Ico (2^(2*k)) (2^(2*k+1))).filter fun n =>
    n.Prime ∧ (n+4).Prime ∧ ((n-2).Prime ∨ (n+6).Prime)).card ≤ C*2^(2*k)

theorem tailBound {a b d x : ℕ} (ha : a ≤ b*d) (lt : x < 2^a)
    (hp : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ x = p^e) (np : ¬ x.Prime)
    (small : ∀ y e : ℕ, 2 ≤ e → e < d → x ≠ y^e) :
    x ∈ (range (2^b) ×ˢ range a).image (fun z : ℕ × ℕ => z.1 ^ z.2) := by
  obtain ⟨p,e,pr,pos,rfl⟩ := hp
  have one : e ≠ 1 := by
    rintro rfl
    exact np (by simpa using pr)
  have ge : d ≤ e := by
    by_contra! h
    exact small p e (by omega) h rfl
  have bp : p < 2^b := by
    by_contra! big
    have q := (Nat.pow_le_pow_left big d).trans (Nat.pow_le_pow_right pr.pos ge)
    rw [← pow_mul] at q
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide) ha).trans q)
  have be : e < a := by
    by_contra! big
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide) big).trans (Nat.pow_le_pow_left pr.two_le _))
  exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,rfl⟩

theorem growth (k : ℕ) (hk : 32 ≤ k) : 128*k^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    have l := Nat.mul_le_mul_right (n^2) hn
    have m := Nat.mul_le_mul_right n hn
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275021.main := by
  rintro many ⟨C,upper⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many (N+8*C+32)
  let I := (Ico (2^(2*k)) (2^(2*k+1))).filter fun n =>
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∧
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n+4 = p^e)
  let D := (Ico (2^(2*k)) (2^(2*k+1))).filter fun n =>
    n.Prime ∧ (n+4).Prime ∧ ((n-2).Prime ∨ (n+6).Prime)
  let E := (range (2^(k+1)) ×ˢ range (2*k+2)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have sub : I ⊆ E ∪ E.image (fun x => x-4) ∪ D := by
    intro n hn
    obtain ⟨hw,a,b⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : 2*k < n := lt_of_lt_of_le Nat.lt_two_pow_self lo
    have top : n+4 < 2^(2*k+2) := by
      rw [show 2*k+2=2*k+1+1 by omega,pow_succ]
      omega
    by_cases p : n.Prime
    · by_cases q : (n+4).Prime
      · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw,p,q,?_⟩))
        by_contra! h
        exact (show N < n by omega).not_ge (none n ⟨p,q,⟨by omega,h.1⟩,⟨by omega,h.2⟩⟩)
      · have h : n+4 ∈ E := tailBound (d:=2) (by omega) top b q (by intros; omega)
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨n+4,h,by simp⟩))))
    · have h : n ∈ E := tailBound (d:=2) (by omega) (by omega) a p (by intros; omega)
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
  have l := (card_le_card sub).trans (card_union_le _ _)
  have e : E.card ≤ 2^(k+1)*(2*k+2) := by
    unfold E
    apply le_trans card_image_le
    simp
  have m : I.card ≤ 2*(2^(k+1)*(2*k+2)) + D.card := by
    have u := card_union_le E (E.image (fun x => x-4))
    have y : (E.image (fun x => x-4)).card ≤ E.card := card_image_le
    omega
  have small : 8*k^2*(2*(2^(k+1)*(2*k+2))) ≤ 2^(2*k) := by
    rw [pow_succ (2:ℕ) k, mul_comm 2 k, pow_mul]
    have g := growth k (by omega)
    have h : 32*k^2*(2*k+2) ≤ 2^k := by
      linarith only [g,Nat.mul_le_mul_right (k^2) (by omega : 1 ≤ k)]
    linarith only [Nat.mul_le_mul_right (2^k) h]
  have rare : 8*k^2*D.card ≤ 2^(2*k) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    have r : k^3*D.card ≤ C*2^(2*k) := upper k (by omega)
    linarith only [r,Nat.mul_le_mul_right (2^(2*k)) (by omega : 8*C ≤ k)]
  change 2^(2*k) < 4*k^2*I.card at count
  linarith only [count,small,rare,Nat.mul_le_mul_left (8*k^2) m]

end
end OMA.R_oeis_a275021_R1
