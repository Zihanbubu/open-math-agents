import OMAReductions.R_oeis_a110076_R1
import Mathlib

/-! Continuing @Blueteeth0711's inverse sigma reduction.
A sparse sequence of balanced shifted-prime products suffices: the
cofactor is constructed recursively and is smaller than either new prime.
The seed interval below is certified by explicit squarefree witnesses. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a110076_R1_H2_R1
open Finset
open scoped Classical
noncomputable section

open OMA.S_oeis_a110076 ArithmeticFunction

private def testPrime (p : ℕ) :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all fun d => decide (2 ≤ d → ¬d ∣ p)

private lemma testPrime_ok {p : ℕ} (h : testPrime p = true) : p.Prime := by
  simp only [testPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hb => h.2 d (by omega) hd⟩

private def sound : List ℕ → Bool
  | [] => true
  | p :: l => (testPrime p && decide (p.Coprime l.prod)) && sound l

private def shifted (l : List ℕ) := (l.map (fun p => p+1)).prod

private lemma onPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i:=1) hp

private lemma certify (l : List ℕ) (h : sound l = true) :
    sigma 1 l.prod = shifted l ∧ 0 < l.prod ∧ l.prod ≤ shifted l := by
  induction l with
  | nil => simp [shifted, isMultiplicative_sigma.map_one]
  | cons p l ih =>
    simp only [sound, Bool.and_eq_true, decide_eq_true_eq] at h
    have hprime := testPrime_ok h.1.1
    obtain ⟨hs,hp,hl⟩ := ih h.2
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime h.1.2, onPrime hprime, hs]
    exact ⟨rfl, Nat.mul_pos hprime.pos hp, Nat.mul_le_mul (Nat.le_succ p) hl⟩

private def seed : ℕ → List ℕ
  | 4 => [19,499]
  | 5 => [199,499]
  | 6 => [3,199,1249]
  | 7 => [3,1249,1999]
  | 8 => [7,19,499,1249]
  | 9 => [7,199,499,1249]
  | 10 => [79,199,499,1249]
  | 11 => [79,499,1249,1999]
  | 12 => [3,199,499,1249,1999]
  | 13 => [3,199,1249,1999,4999]
  | 14 => [7,19,199,499,1249,4999]
  | 15 => [7,19,499,1249,1999,4999]
  | 16 => [7,199,499,1249,1999,4999]
  | _ => []

private def Block (t : ℕ) : Prop :=
  t = 12 ∨ (13 ≤ t ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    (p+1)*(q+1) = 10^t ∧ 10^t < p^3)

private def Realized (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ 10^n ∧ sigma 1 m = 10^n

private lemma baseCase (n : ℕ) (hl : 4 ≤ n) (hu : n ≤ 16) : Realized n := by
  have hs : sound (seed n) = true ∧ shifted (seed n) = 10^n := by
    interval_cases n <;> decide +kernel
  obtain ⟨he,hp,hb⟩ := certify _ hs.1
  exact ⟨_,hp,hb.trans_eq hs.2,he.trans hs.2⟩

private lemma extend (r t : ℕ) (hr : Realized r) (ht : Block t)
    (ht' : 13 ≤ t) (hb : 3*r ≤ t) : Realized (r+t) := by
  obtain ⟨m,hm,hm',he⟩ := hr
  obtain ⟨_,p,q,hp,hq,hlt,hpq,hsize⟩ := ht.resolve_left (by omega)
  have hmp : m < p := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left (h.trans hm') 3
    rw [← pow_mul, Nat.mul_comm r 3] at h₁
    exact hsize.not_ge (h₁.trans (Nat.pow_le_pow_right (by decide) hb))
  have hcop : ∀ x y : ℕ, x.Prime → 0 < y → y < x → x.Coprime y := by
    intro x y hx hy hxy
    exact hx.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hy h).not_gt hxy)
  have hpm := hcop p m hp hm hmp
  have hqm := hcop q m hq hm (hmp.trans hlt)
  have hqp := hcop q p hq hp.pos hlt
  refine ⟨m*(p*q), Nat.mul_pos hm (Nat.mul_pos hp.pos hq.pos), ?_, ?_⟩
  · rw [pow_add, ← hpq]
    exact Nat.mul_le_mul hm' (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  · rw [isMultiplicative_sigma.map_mul_of_coprime (hpm.symm.mul_right hqm.symm),
      isMultiplicative_sigma.map_mul_of_coprime hqp.symm, he, onPrime hp, onPrime hq,
      hpq, pow_add]

/-- There are arbitrarily large balanced blocks. -/
def H1 : Prop := ∀ B : ℕ, ∃ v : ℕ, B < v ∧ Block v

/-- A backwards gap estimate within the block set, with lower anchor 12.
It imposes no existence requirement beyond that anchor. -/
def H2 : Prop := ∀ v : ℕ, 12 < v → Block v →
  ∃ t : ℕ, t < v ∧ Block t ∧ 3*(v+3) ≤ 4*t

theorem main : H1 → H2 → OMA.R_oeis_a110076_R1.H2 := by
  intro h₁ h₂ n hn
  have all : ∀ k : ℕ, 4 ≤ k → Realized k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hu : k ≤ 16
      · exact baseCase k hk hu
      have ex := h₁ (k-4)
      let v := Nat.find ex
      have hv : k-4 < v ∧ Block v := Nat.find_spec ex
      obtain ⟨t,ht,hb,hg⟩ := h₂ v (by omega) hv.2
      have ht' : t ≤ k-4 := le_of_not_gt fun e => (Nat.find_min ex ht) ⟨e,hb⟩
      have ha := extend (k-t) t (ih _ (by omega) (by omega)) hb (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega : t ≤ k)] at ha
  obtain ⟨m,hm,hb,he⟩ := all n (by omega)
  exact hm.trans_le (Nat.le_findGreatest (P:=fun x => sigma 1 x = 10^n) hb he)

end
end OMA.R_oeis_a110076_R1_H2_R1

