import OMAReductions.R_OeisA228623_conjecture_R1
-- Credit: @Zihanbubu
/-!
Sun, OEIS A228623. Parity was noted in #535753 and developed in #584918.
Use reversal as a second commuting symmetry. Each test takes only the first
half of one parity, for both free coordinates and equations. Signs are
separated over the integers: no division and no exceptional characteristic.
-/
namespace OMA.R_OeisA228623_conjecture_R1_H2_R2

open Matrix

private theorem sector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ho : Odd n)
    (hp : ∀ i j : Fin n, i.val % 2 ≠ j.val % 2 → M i j = 0)
    (hr : ∀ i j, M i.rev j.rev = M i j)
    (b : ℕ)
    (hs : ∀ x : Fin n → ℤ, (∀ i, i.val % 2 ≠ b → x i = 0) →
      (∀ i, x i.rev = x i) →
      (∀ i : Fin n, i.val % 2 = b → 2 * i.val < n → (M *ᵥ x) i = 0) → x = 0)
    (ha : ∀ x : Fin n → ℤ, (∀ i, i.val % 2 ≠ b → x i = 0) →
      (∀ i, x i.rev = -x i) →
      (∀ i : Fin n, i.val % 2 = b → 2 * i.val < n → (M *ᵥ x) i = 0) → x = 0)
    (x : Fin n → ℤ) (hx : M *ᵥ x = 0) (i : Fin n) (hi : i.val % 2 = b) :
    x i = 0 := by
  let y : Fin n → ℤ := fun j => if j.val % 2 = b then x j else 0
  let z : Fin n → ℤ := fun j => y j.rev
  have par (j : Fin n) : j.rev.val % 2 = j.val % 2 := by
    obtain ⟨a, h⟩ := ho
    rw [Fin.val_rev]
    omega
  have supp (j : Fin n) (h : j.val % 2 ≠ b) : y j = 0 ∧ z j = 0 := by
    simp only [z, y, par, if_neg h, and_self]
  have ky (j : Fin n) (hj : j.val % 2 = b) : (M *ᵥ y) j = 0 := by
    refine Eq.trans ?_ (congrFun hx j)
    change (∑ k, M j k * y k) = ∑ k, M j k * x k
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val % 2 = b
    · simp [y, hk]
    · rw [hp j k (by omega), zero_mul, zero_mul]
  have kz (j : Fin n) (hj : j.val % 2 = b) : (M *ᵥ z) j = 0 := by
    refine Eq.trans ?_ (ky j.rev ((par j).trans hj))
    change (∑ k, M j k * z k) = ∑ k, M j.rev k * y k
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.revPerm (n := n)) (fun k => M j.rev k * y k))
    change (∑ k, M j k * z k) = ∑ k : Fin n, M j.rev k.rev * y k.rev
    simp only [hr, z]
  have e := hs (y + z) (fun j h => by simp [(supp j h).1, (supp j h).2])
    (fun j => by simp [z, add_comm]) (fun j hj _ => by rw [mulVec_add, Pi.add_apply, ky j hj, kz j hj, add_zero])
  have f := ha (y - z) (fun j h => by simp [(supp j h).1, (supp j h).2])
    (fun j => by simp [z]) (fun j hj _ => by rw [mulVec_sub, Pi.sub_apply, ky j hj, kz j hj, sub_zero])
  have e' : y i + z i = 0 := congrFun e i
  have f' : y i - z i = 0 := congrFun f i
  have : y i = 0 := by omega
  simpa [y, hi] using this

def H1 : Prop :=
  ∀ n : ℕ, 700 < n → Odd n →
    ∀ x : Fin n → ℤ, (∀ i, i.val % 2 ≠ 0 → x i = 0) →
    (∀ i, x i.rev = x i) →
    (∀ i : Fin n, i.val % 2 = 0 → 2 * i.val < n →
      ∑ j : Fin n, (if (n+i.val-j.val).Prime ∧ (n+j.val-i.val).Prime then (1 : ℤ) else 0) * x j = 0) →
    x = 0

def H2 : Prop :=
  ∀ n : ℕ, 700 < n → Odd n →
    ∀ x : Fin n → ℤ, (∀ i, i.val % 2 ≠ 0 → x i = 0) →
    (∀ i, x i.rev = -x i) →
    (∀ i : Fin n, i.val % 2 = 0 → 2 * i.val < n →
      ∑ j : Fin n, (if (n+i.val-j.val).Prime ∧ (n+j.val-i.val).Prime then (1 : ℤ) else 0) * x j = 0) →
    x = 0

def H3 : Prop :=
  ∀ n : ℕ, 700 < n → Odd n →
    ∀ x : Fin n → ℤ, (∀ i, i.val % 2 ≠ 1 → x i = 0) →
    (∀ i, x i.rev = x i) →
    (∀ i : Fin n, i.val % 2 = 1 → 2 * i.val < n →
      ∑ j : Fin n, (if (n+i.val-j.val).Prime ∧ (n+j.val-i.val).Prime then (1 : ℤ) else 0) * x j = 0) →
    x = 0

def H4 : Prop :=
  ∀ n : ℕ, 700 < n → Odd n →
    ∀ x : Fin n → ℤ, (∀ i, i.val % 2 ≠ 1 → x i = 0) →
    (∀ i, x i.rev = -x i) →
    (∀ i : Fin n, i.val % 2 = 1 → 2 * i.val < n →
      ∑ j : Fin n, (if (n+i.val-j.val).Prime ∧ (n+j.val-i.val).Prime then (1 : ℤ) else 0) * x j = 0) →
    x = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA228623_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 n hn ho
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if (n+i.val-j.val).Prime ∧ (n+j.val-i.val).Prime then 1 else 0
  have hp (i j : Fin n) (h : i.val % 2 ≠ j.val % 2) : M i j = 0 := by
    dsimp [M]
    split_ifs with hpr
    · obtain ⟨a, ha⟩ := ho
      have h₁ := hpr.1.eq_two_or_odd
      have h₂ := hpr.2.eq_two_or_odd
      omega
    · rfl
  have hr (i j : Fin n) : M i.rev j.rev = M i j := by
    have e : n+i.rev.val-j.rev.val = n+j.val-i.val := by simp only [Fin.val_rev]; omega
    have f : n+j.rev.val-i.rev.val = n+i.val-j.val := by simp only [Fin.val_rev]; omega
    simp only [M, e, f, and_comm]
  intro he
  obtain ⟨x, hx, hk⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr he
  apply hx
  funext i
  by_cases h : i.val % 2 = 0
  · exact sector M ho hp hr 0 (h1 n hn ho) (h2 n hn ho) x hk i h
  · exact sector M ho hp hr 1 (h3 n hn ho) (h4 n hn ho) x hk i (by omega)
end OMA.R_OeisA228623_conjecture_R1_H2_R2
