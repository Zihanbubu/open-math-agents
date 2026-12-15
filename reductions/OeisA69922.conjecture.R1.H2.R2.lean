import OMAReductions.R_OeisA69922_conjecture_R1

-- Credit: @Zihanbubu
/-! A rational Riemann prime counting increment. Keep the high powers inside
the analytic sum, charging one harmonic tail rather than correcting every event. -/
namespace OMA.R_OeisA69922_conjecture_R1_H2_R2
open OeisA69922 Finset
open scoped Classical

theorem separated (n k p q : ℕ) (hn : 9 < n) (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hx : n^n < p^k) (lt : p < q) : n^n + n^2 < q^k := by
  have hsq : (n^2)^2 ≤ (p^(k-1))^2 := by
    rw [← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 2*2 ≤ n)).trans
      (hx.le.trans (Nat.pow_le_pow_right hp (by omega)))
  have hle : n^2 ≤ p^(k-1) := by
    by_contra! small
    exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left small (by decide))
  have he : p^k = p^(k-1)*p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have he' : q^k = q^(k-1)*q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    _ < p^k + p^(k-1) := Nat.add_lt_add_of_lt_of_le hx hle
    _ = p^(k-1)*(p+1) := by rw [he,mul_add,mul_one]
    _ ≤ q^(k-1)*q := Nat.mul_le_mul (Nat.pow_le_pow_left lt.le _) lt
    _ = _ := he'.symm

theorem sparse (n k : ℕ) (hn : 9 < n) (hk : 2 ≤ k) :
    ((Ioc (n^n) (n^n+n^2)).filter fun v => ∃ p : ℕ, p.Prime ∧ v = p^k).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,p,hp,rfl⟩ := mem_filter.mp hx
  obtain ⟨hy,q,hq,rfl⟩ := mem_filter.mp hy
  obtain ⟨a,b⟩ := mem_Ioc.mp hx
  obtain ⟨c,d⟩ := mem_Ioc.mp hy
  rcases lt_trichotomy p q with l|l|l
  · exact (not_lt_of_ge d (separated n k p q hn hk hp.pos a l)).elim
  · rw [l]
  · exact (not_lt_of_ge b (separated n k q p hn hk hq.pos c l)).elim

def H1 : Prop :=
  ∀ n : ℕ, 9 < n →
    let K := max 64 (n^n + n^2).log2
    let C := fun k : ℕ => ((Ioc (n^n) (n^n+n^2)).filter fun v =>
      ∃ p : ℕ, p.Prime ∧ v = p^k).card
    (1:ℚ)/2 + (∑ k ∈ Icc 65 K, (1:ℚ)/k) <
      ∑ k ∈ Icc 1 K, (C k : ℚ)/k

def H2 : Prop :=
  ∀ n : ℕ, 9 < n →
    (∑ k ∈ Icc 2 64, ((Ioc (n^n) (n^n+n^2)).filter fun v =>
      ∃ p : ℕ, p.Prime ∧ v = p^k).card) ≤ 1

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1.H2 := by
  intro hj hl n hn
  let K := max 64 (n^n+n^2).log2
  let C := fun k : ℕ => ((Ioc (n^n) (n^n+n^2)).filter fun v =>
    ∃ p : ℕ, p.Prime ∧ v = p^k).card
  have hK : 64 ≤ K := le_max_left _ _
  by_contra he
  have hz : C 1 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,p,hp,e⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_Ioc.mp hx
    apply he
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨a.le,b⟩,by simpa [e] using hp⟩⟩
  have low : (∑ k ∈ Icc 2 64, (C k : ℚ)/k) ≤ 1/2 := by
    have bound : (∑ k ∈ Icc 2 64, C k) ≤ 1 := hl n hn
    calc
      _ ≤ ∑ k ∈ Icc 2 64, (C k : ℚ)/2 := by
        apply sum_le_sum
        intro k hk
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (by exact_mod_cast (mem_Icc.mp hk).1)
      _ ≤ _ := by rw [← sum_div,← Nat.cast_sum]; gcongr; exact_mod_cast bound
  have hi : (∑ k ∈ Icc 65 K, (C k : ℚ)/k) ≤ ∑ k ∈ Icc 65 K, (1:ℚ)/k := by
    apply sum_le_sum
    intro k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast sparse n k hn (by have := mem_Icc.mp hk; omega)
  have split : Icc 1 K = insert 1 (Icc 2 64 ∪ Icc 65 K) := by
    ext k
    simp only [mem_Icc, mem_insert, mem_union]
    omega
  have hs : (1:ℕ) ∉ Icc 2 64 ∪ Icc 65 K := by simp
  have hd : Disjoint (Icc (2:ℕ) 64) (Icc 65 K) := by
    rw [disjoint_left]
    simp only [mem_Icc]
    omega
  apply (not_le_of_gt (hj n hn))
  change (∑ k ∈ Icc 1 K, (C k : ℚ)/k) ≤ _
  rw [split,sum_insert hs,sum_union hd,hz,Nat.cast_zero,zero_div,zero_add]
  exact add_le_add low hi

end OMA.R_OeisA69922_conjecture_R1_H2_R2
