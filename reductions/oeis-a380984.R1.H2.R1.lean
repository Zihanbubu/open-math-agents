import OMAReductions.R_oeis_a380984_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a380984_R1_H2_R1
open Finset OMA.S_oeis_a380984
open scoped Classical
noncomputable section

private lemma small (a d : ℕ) (hd : d ≤ 6) (r : a^d%4 = 3)
    (s : a^d%9 = 4 ∨ a^d%9 = 7) (v : a^d%25 = 17) : d = 1 := by
  have noSq (x : ℕ) : x^2%4 ≠ 3 := by
    have f : ∀ i : Fin 4, i.val^2%4 ≠ 3 := by decide
    rw [Nat.pow_mod]
    exact f ⟨x%4,Nat.mod_lt _ (by decide)⟩
  interval_cases d
  · norm_num at r
  · rfl
  · exact (noSq a r).elim
  · have f : ∀ i : Fin 9, i.val^3%9 ≠ 4 ∧ i.val^3%9 ≠ 7 := by decide
    have e := f ⟨a%9,Nat.mod_lt _ (by decide)⟩
    change (a%9)^3%9 ≠ 4 ∧ (a%9)^3%9 ≠ 7 at e
    rw [Nat.pow_mod] at s
    tauto
  · exact (noSq (a^2) (by rw [← pow_mul]; exact r)).elim
  · have f : ∀ i : Fin 25, i.val^5%25 ≠ 17 := by decide
    rw [Nat.pow_mod] at v
    exact (f ⟨a%25,Nat.mod_lt _ (by decide)⟩ v).elim
  · exact (noSq (a^3) (by rw [← pow_mul]; exact r)).elim

/-- A large order along the decimal sequence. -/
def H1 : Prop := ∀ B : ℕ, ∃ k > B, k%3 ≠ 0 ∧
  let N : ℕ := (2*10^k+1)/3
  N < 2 * orderOf (2 : ZMod N)

/-- Boundedness of the decimal exponent in a family of exponential equations. -/
def H2 : Prop := ∃ T : ℕ, ∀ k > T, ∀ a d : ℕ, 7 ≤ d → 3*a^d ≠ 2*10^k+1

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_oeis_a380984_R1.H2 := by
  rintro hi ⟨T,powers⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k,hk,h3,h⟩ := hi (T+B+2)
  let N : ℕ := (2*10^k+1)/3
  refine ⟨k,⟨by omega,?_⟩,by omega⟩
  change N.Prime
  change N < 2 * orderOf (2 : ZMod N) at h
  have hm : 10^k%27 = 10 ∨ 10^k%27 = 19 := by
    have g : (10^3)^(k/3)%27 = 1 := by
      simpa [Nat.ModEq] using (show 10^3 ≡ 1 [MOD 27] by decide).pow (k/3)
    rw [show (10:ℕ)^k = (10^3)^(k/3)*10^(k%3) by rw [← pow_mul,← pow_add];congr 1;omega,
        Nat.mul_mod,g]
    rcases (show k%3=1 ∨ k%3=2 by omega) with u|u <;> norm_num [u]
  have hs : 100 ∣ 10^k := pow_dvd_pow 10 (show 2 ≤ k by omega)
  have he : 3*N = 2*10^k+1 := by unfold N;omega
  have r : N%4 = 3 := by clear hm h;omega
  have s : N%9 = 4 ∨ N%9 = 7 := by
    clear hs r h h3
    rcases hm with g|g
    · right;omega
    · left;omega
  have v : N%25 = 17 := by clear hm h s r;omega
  have ho : Odd N := Nat.odd_iff.mpr (by omega)
  have : NeZero N := ⟨by intro z;rw [z] at r;contradiction⟩
  let u := ZMod.unitOfCoprime 2 ho.coprime_two_left
  have val : (u:ZMod N) = 2 := by simp [u]
  rw [← val,orderOf_units] at h
  have eq : orderOf u = Nat.card (ZMod N)ˣ := by
    clear hs hm he s v h3 hk r
    have ub : Nat.card (ZMod N)ˣ ≤ N := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
      exact Nat.totient_le _
    obtain ⟨d,hd⟩ := orderOf_dvd_natCard u
    have pos : 0 < Nat.card (ZMod N)ˣ := Nat.card_pos
    have lt : d < 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left (orderOf u) hn
      omega
    have dn : d ≠ 0 := by
      intro z
      rw [z,mul_zero] at hd
      exact pos.ne' hd
    rw [show d = 1 by omega,mul_one] at hd
    exact hd.symm
  obtain ⟨a,d,pa,_,e⟩ := (ZMod.isCyclic_units_iff_of_odd ho).mp (isCyclic_of_orderOf_eq_card u eq)
  have dd : d ≤ 6 := by
    by_contra! hd
    exact powers k (by omega) a d hd (by rw [← e];exact he)
  rw [e] at r s v
  rw [e,small a d dd r s v,pow_one]
  exact pa

end
end OMA.R_oeis_a380984_R1_H2_R1

