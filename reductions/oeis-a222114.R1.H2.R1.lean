import OMAReductions.R_oeis_a222114_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a222114_R1_H2_R1
open Finset OMA.S_oeis_a222114
open scoped Classical
noncomputable section

open OMA.R_oeis_a222114_R1

/- One critical prefix per composite modulus: stop as soon as every
   competing prime in [pr s, m] is covered by a shifted pair sum.
   Neither input tests separation or minimality of a modulus. -/
def H1 : Prop :=
  ∀ m t e : ℕ, m = 2^(e+1) → ¬ m.Prime →
    IsLeast {s : ℕ | 3 ≤ s ∧ ∀ q : ℕ, q.Prime → pr s ≤ q → q ≤ m →
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ s ∧ pr i + pr j - 1 = q} t →
    t * Nat.gcd m 12 ≤ m → m < 4 * pr t →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ t ∧
      (2^e ∣ pr j - pr i ∨ 2^e ∣ pr i + pr j - 1)

def H2 : Prop :=
  ∀ m t : ℕ, 1 < m → ¬ m.Prime → (¬ ∃ e : ℕ, m = 2^(e+1)) →
    IsLeast {s : ℕ | 3 ≤ s ∧ ∀ q : ℕ, q.Prime → pr s ≤ q → q ≤ m →
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ s ∧ pr i + pr j - 1 = q} t →
    t * Nat.gcd m 12 ≤ m → m < 4 * pr t →
    ∃ i j u v : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ t ∧
      Nat.gcd m 6 * (u*v) = m ∧ u ∣ pr j - pr i ∧ v ∣ pr i + pr j - 1

-- All residues are multiples of gcd(m,12), even before using primality.
lemma capacity {m n : ℕ} (h : m ∈ S n) : n * Nat.gcd m 12 ≤ m := by
  let d := Nat.gcd m 12
  have dpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by decide : 0 < 12)
  have dm : d ∣ m := Nat.gcd_dvd_left _ _
  let f := fun i => 6 * pr i * (pr i - 1) % m
  have div (i : ℕ) : d ∣ f i := by
    apply (Nat.dvd_mod_iff dm).mpr
    apply dvd_trans (Nat.gcd_dvd_right m 12)
    rcases Nat.even_or_odd (pr i) with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact ⟨a * (pr i - 1),by rw [ha]; ring⟩
    · have e : pr i - 1 = 2*a := by omega
      exact ⟨pr i * a,by rw [e]; ring⟩
  have card : #(Icc 1 n) ≤ #(range (m/d)) := by
    apply card_le_card_of_injOn (fun i => f i / d)
    · intro i _
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul dpos).mpr
      rw [Nat.div_mul_cancel dm]
      exact Nat.mod_lt _ (lt_trans Nat.zero_lt_one h.1)
    · intro i hi j hj eq
      apply h.2 (show i ∈ Set.Icc 1 n from mem_Icc.mp hi)
        (show j ∈ Set.Icc 1 n from mem_Icc.mp hj)
      exact (Nat.div_mul_cancel (div i)).symm.trans
        ((congrArg (fun a => a*d) eq).trans (Nat.div_mul_cancel (div j)))
  apply (Nat.le_div_iff_mul_le dpos).mp
  simpa using card

lemma cover {m n : ℕ} (hn : 3 ≤ n) (hm : IsLeast (S n) m) (hc : ¬ m.Prime)
    (q : ℕ) (hq : q.Prime) (lo : pr n ≤ q) (hi : q ≤ m) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ pr i + pr j - 1 = q := by
  by_contra fail
  have mem : q ∈ S n := by
    apply mem_S_of_good hn hq lo
    intro i j h1 h2 h3 hd
    have pa := (pr_prime i).two_le
    have pb := (pr_prime j).two_le
    have aa := pr_lt h1 h2
    have bb := pr_mono h3
    exact fail ⟨i,j,h1,h2,h3,Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)⟩
  exact hc ((le_antisymm hi (hm.2 mem)) ▸ hq)

lemma clash {m n i j : ℕ} (hm : m ∈ S n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (div : m ∣ 6 * (pr j - pr i) * (pr i + pr j - 1)) : False := by
  apply (ne_of_lt hij)
  apply hm.2 (show i ∈ Set.Icc 1 n from ⟨hi,by omega⟩)
    (show j ∈ Set.Icc 1 n from ⟨by omega,hj⟩)
  obtain ⟨w,hw⟩ := div
  change 6 * pr i * (pr i - 1) % m = 6 * pr j * (pr j - 1) % m
  rw [key_identity _ _ (by have := (pr_prime i).two_le; omega)
    (pr_mono hij.le), hw, Nat.add_mul_mod_self_left]

theorem main : H1 → H2 → OMA.R_oeis_a222114_R1.H2 := by
  intro h1 h2 n m hn hm
  by_contra hc
  let C := {s : ℕ | 3 ≤ s ∧ ∀ q : ℕ, q.Prime → pr s ≤ q → q ≤ m →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ s ∧ pr i + pr j - 1 = q}
  have hC : n ∈ C := ⟨hn,cover hn hm hc⟩
  let t := sInf C
  have ht : IsLeast C t := ⟨Nat.sInf_mem ⟨n,hC⟩,fun _ h => Nat.sInf_le h⟩
  have tn : t ≤ n := ht.2 hC
  have low := (Nat.mul_le_mul_right (Nat.gcd m 12) tn).trans (capacity hm.1)
  have high : m < 4 * pr t := by
    have ht5 := five_le_pr ht.1.1
    obtain ⟨q,hq,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul (2*pr t) (by omega)
    by_contra! bad
    obtain ⟨i,j,a,b,c,e⟩ := ht.1.2 q hq (by omega) (by omega)
    have := pr_mono c
    have := pr_mono b.le
    omega
  by_cases dy : ∃ e : ℕ, m = 2^(e+1)
  · obtain ⟨e,he⟩ := dy
    obtain ⟨i,j,hi,hij,hj,h⟩ := h1 m t e he hc ht low high
    apply clash hm.1 hi hij (hj.trans tn)
    rw [he,pow_succ]
    rcases h with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact ⟨3*k*(pr i+pr j-1),by rw [hk]; ring⟩
    · exact ⟨3*(pr j-pr i)*k,by rw [hk]; ring⟩
  · obtain ⟨i,j,u,v,hi,hij,hj,eq,du,dv⟩ := h2 m t hm.1.1 hc dy ht low high
    apply clash hm.1 hi hij (hj.trans tn)
    rw [← eq, mul_assoc 6]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.mul_dvd_mul du dv)

end
end OMA.R_oeis_a222114_R1_H2_R1
