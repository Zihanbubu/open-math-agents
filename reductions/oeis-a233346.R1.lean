import OMAStatements.S_oeis_a233346
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a233346_R1
open Finset OMA.S_oeis_a233346
open scoped Classical
noncomputable section

private theorem growth (n M : ℕ) (hn : 2*(M+1) < n) : M < q n ∧ M < p n := by
  let f := fun j => (j ::ₘ (n-j) ::ₘ 0 : Multiset ℕ)
  let D := Nat.Partition.distincts n
  have b : (Icc 1 (M+1)).card ≤ (D.image Nat.Partition.parts).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨l,u⟩ := mem_Icc.mp hj
      have d : j ≠ n-j := by omega
      let c : Nat.Partition n := ⟨f j,by
        intro i hi
        simp [f] at hi
        omega,by simp [f]; omega⟩
      exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,by
        change (f j).Nodup
        simp [f,d]⟩, rfl⟩
    · intro i hi j hj eq
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      obtain ⟨c,d⟩ := mem_Icc.mp hj
      have ij : i ∈ f j := eq ▸ (show i ∈ f i by simp [f])
      simp [f] at ij
      omega
  have a : M < D.card := by
    have := b.trans card_image_le
    rw [Nat.card_Icc] at this
    omega
  exact ⟨a,a.trans_le (card_le_univ D)⟩

private theorem three (x : ℕ) (hx : 1 < x) (no : ¬ x.Prime) : 3 ≤ x.divisors.card := by
  have p := Nat.minFac_prime (by omega : x ≠ 1)
  have le := p.two_le
  have lt := (Nat.not_prime_iff_minFac_lt hx).mp no
  have sub : ({1,x.minFac,x} : Finset ℕ) ⊆ x.divisors := by
    intro t ht
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact one_dvd _
    · exact Nat.minFac_dvd _
    · exact dvd_refl _
  have c := card_le_card sub
  simpa [ne_of_lt lt,show 1 ≠ x.minFac by omega,show 1 ≠ x by omega] using c

def H1 : Prop := ∀ L : ℕ, ∃ n : ℕ, L < n ∧
  let F := fun k => p k ^ 2 + q (n-k) ^ 2
  let S := (Ioo 0 n).filter fun k => F k ^ 2 < (F k).minFac ^ 5
  S.Nonempty

def H2 : Prop := ∃ L : ℕ, ∀ n : ℕ, L < n →
  let F := fun k => p k ^ 2 + q (n-k) ^ 2
  let S := (Ioo 0 n).filter fun k => F k ^ 2 < (F k).minFac ^ 5
  10 * (∑ k ∈ S, (F k).divisors.card) ≤ 29 * S.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233346.main := by
  intro rich mean
  obtain ⟨L,mean⟩ := mean
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨n,hn,ne⟩ := rich (L+4*(M+2))
  let F := fun k => p k ^ 2 + q (n-k) ^ 2
  let S := (Ioo 0 n).filter fun k => F k ^ 2 < (F k).minFac ^ 5
  have bound (k : ℕ) : M+1 < F k := by
    dsimp [F]
    by_cases c : 2*(M+2) < k
    · have := (growth k (M+1) c).2
      nlinarith
    · have := (growth (n-k) (M+1) (by omega)).1
      nlinarith
  have ex : ∃ k ∈ S, (F k).Prime := by
    by_contra! no
    have lower : 3 * S.card ≤ ∑ k ∈ S, (F k).divisors.card := by
      calc
        _ = ∑ _k ∈ S, 3 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun k hk => three (F k) (by have := bound k; omega) (no k hk)
    have upper : 10 * (∑ k ∈ S, (F k).divisors.card) ≤ 29 * S.card := mean n (by omega)
    have pos : 0 < S.card := card_pos.mpr ne
    omega
  obtain ⟨k,hk,prime⟩ := ex
  obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp hk).1
  exact ⟨F k,⟨prime,k,n-k,lo,by omega,rfl⟩,by have := bound k; omega⟩

end
end OMA.R_oeis_a233346_R1
