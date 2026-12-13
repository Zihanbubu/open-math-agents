import FormalConjectures.OEIS.«236566»

/-!
# Restricted Lemoine convolution with a mod-three main term
Credit: @Zihanbubu
H1 only concerns ordinary primes. H2 is the signed nonzero frequency
estimate for the sparse admissible index set. Neither is assumed proved.
-/
namespace OMA.R_OeisA236566_conjecture_2_R2
open Finset

def H1 : Prop := ∀ n : ℕ, 30 < n →
  let M := 2*n+1
  let Q := (Icc 2 M).filter Nat.Prime
  let b := Q.card - 1
  let L : ℕ := b/2 - (3 + 2*b / (Nat.log 2 n)^2)
  let W : ℕ → ℕ := fun r : ℕ => if r = 0 then 1 else L
  let S := fun r : ℕ => Q.filter fun q => q%3 = r
  ∀ r < 3, W r ≤ (S r).card

def H2 : Prop := ∀ n : ℕ, 30 < n →
  let M := 2*n+1
  let Q := (Icc 2 M).filter Nat.Prime
  let b := Q.card - 1
  let L : ℕ := b/2 - (3 + 2*b / (Nat.log 2 n)^2)
  let W : ℕ → ℕ := fun r : ℕ => if r = 0 then 1 else L
  let S := fun r : ℕ => Q.filter fun q => q%3 = r
  let P := (Icc 2 n).filter fun p => p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime
  let r := fun p : ℕ => (M-2*p)%3
  let ζ := Complex.exp (2*Real.pi*Complex.I / M)
  let F := fun p q t : ℕ => (((ζ^(2*p+q))^t)).re
  0 < ∑ p ∈ P, ((W (r p) : ℝ) + ∑ t ∈ Ico 1 M, ∑ q ∈ S (r p), F p q t)

lemma cancel (M d : ℕ) (h : 0 < d) (hl : d < M) :
    (∑ t ∈ Ico 1 M, (((Complex.exp (2*Real.pi*Complex.I / M))^d)^t).re) = -1 := by
  let ζ := Complex.exp (2*Real.pi*Complex.I / M)
  have hr : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (by omega)
  have hz : (ζ^d)^M = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]
  have ha : (∑ t ∈ range M, ((ζ^d)^t).re) = 0 := by
    rw [← Complex.re_sum, geom_sum_eq (hr.pow_ne_one_of_pos_of_lt h.ne' hl), hz,
      sub_self, zero_div, Complex.zero_re]
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ M by omega)] at ha
  simp only [sum_range_one, pow_zero, Complex.one_re] at ha
  change (∑ t ∈ Ico 1 M, ((ζ^d)^t).re) = -1
  linarith

theorem main : H1 → H2 → type_of% @OeisA236566.conjecture_2 := by
  intro h₁ h₂ n hn
  let M := 2*n+1
  let Q := (Icc 2 M).filter Nat.Prime
  let b := Q.card - 1
  let L : ℕ := b/2 - (3 + 2*b / (Nat.log 2 n)^2)
  let W : ℕ → ℕ := fun r : ℕ => if r = 0 then 1 else L
  let S := fun r : ℕ => Q.filter fun q => q%3 = r
  let P := (Icc 2 n).filter fun p => p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime
  let r := fun p : ℕ => (M-2*p)%3
  let ζ := Complex.exp (2*Real.pi*Complex.I / M)
  let F := fun p q t : ℕ => (((ζ^(2*p+q))^t)).re
  have hm : ∀ a < 3, W a ≤ (S a).card := h₁ n hn
  have pos : 0 < ∑ p ∈ P, ((W (r p) : ℝ) + ∑ t ∈ Ico 1 M, ∑ q ∈ S (r p), F p q t) := h₂ n hn
  by_contra h
  apply (not_le.mpr pos)
  apply sum_nonpos
  intro p hp
  obtain ⟨hi,hp',ht⟩ := mem_filter.mp hp
  obtain ⟨pa,pb⟩ := mem_Icc.mp hi
  have eq : (∑ t ∈ Ico 1 M, ∑ q ∈ S (r p), F p q t) = ∑ _q ∈ S (r p), (-1 : ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    obtain ⟨hq',he⟩ := mem_filter.mp hq
    obtain ⟨hqi,hqp⟩ := mem_filter.mp hq'
    obtain ⟨qa,qb⟩ := mem_Icc.mp hqi
    have ne : M ≠ 2*p+q := fun e => h ⟨p,q,hp',hqp,ht,e⟩
    dsimp only [F]
    by_cases hw : 2*p+q < M
    · exact cancel M _ (by omega) hw
    · have hr : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M (by unfold M; omega)
      have heq : ζ^(2*p+q) = ζ^(2*p+q-M) := by
        calc
          _ = ζ^(2*p+q-M+M) := by rw [Nat.sub_add_cancel (by omega : M ≤ 2*p+q)]
          _ = _ := by rw [pow_add, hr.pow_eq_one, mul_one]
      simp only [heq]
      exact cancel M _ (by omega) (by unfold M at *; omega)
  rw [eq, sum_const, nsmul_eq_mul, mul_neg_one]
  have hw : (W (r p) : ℝ) ≤ ((S (r p)).card : ℝ) := by exact_mod_cast hm (r p) (Nat.mod_lt _ (by decide))
  linarith

end OMA.R_OeisA236566_conjecture_2_R2
