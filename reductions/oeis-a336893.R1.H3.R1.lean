import OMAReductions.R_oeis_a336893_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a336893_R1_H3_R1
open Finset OMA.S_oeis_a336893
open scoped Classical
noncomputable section

private theorem grow {i j k : ℕ} (h : i ≤ j) (mem : k ∈ L i) : k ∈ L j := by
  induction j, h using Nat.le_induction with
  | base => exact mem
  | succ j _ ih => rw [L]; exact List.mem_append_left _ ih

private theorem greedy
    (late : ∀ m : ℕ, 0 < m → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
      Nat.Coprime (digSum (L n ++ [m])) (cat (L n ++ [m]))) :
    Set.SurjOn a (Set.Ici 1) (Set.Ici 1) := by
  have prefill (r : ℕ) : ∃ i : ℕ, ∀ k : ℕ, 0 < k → k ≤ r → k ∈ L i := by
    induction r with
    | zero => exact ⟨0,fun k h le => by omega⟩
    | succ r ih =>
      obtain ⟨i,small⟩ := ih
      obtain ⟨n,le,ok⟩ := late (r+1) (by omega) i
      have fill : r+1 ∈ L (n+1) := by
        by_cases seen : r+1 ∈ L n
        · exact grow (by omega : n ≤ n+1) seen
        let T := {k : ℕ | 0 < k ∧ k ∉ L n ∧
          Nat.Coprime (digSum (L n ++ [k])) (cat (L n ++ [k]))}
        have mt : r+1 ∈ T := ⟨by omega,seen,ok⟩
        have mn := Nat.sInf_mem (show T.Nonempty from ⟨_,mt⟩)
        have eq : next (L n) = r+1 := by
          change sInf T = _
          refine le_antisymm (Nat.sInf_le mt) (le_of_not_gt ?_)
          exact fun t => mn.2.1 (grow le (small _ mn.1 (by omega)))
        rw [L,eq]
        simp
      refine ⟨n+1,fun k pos up => ?_⟩
      rcases up.eq_or_lt with e|l
      · exact e.symm ▸ fill
      · exact grow (by omega : i ≤ n+1) (small k pos (by omega))
  intro k hk
  obtain ⟨i,occ⟩ := prefill k
  have mem := occ k (show 0 < k from hk) le_rfl
  clear occ
  induction i with
  | zero => simp [L] at mem
  | succ i ih =>
    rw [L,List.mem_append,List.mem_singleton] at mem
    rcases mem with old|e
    · exact ih old
    · refine ⟨i+1,Set.mem_Ici.mpr (by omega),?_⟩
      simpa [a] using e.symm

def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ M : ℕ, ∃ N : ℕ, M < N ∧
  let g := fun n => Nat.gcd (digSum (L n ++ [m])) (cat (L n ++ [m]))
  N < 16 * ((Ico M N).filter fun n => ∀ p : ℕ, p.Prime → p ≤ 7 → ¬ p ∣ g n).card

def H2 : Prop := ∀ m : ℕ, 0 < m → ∃ J : ℕ, ∀ N : ℕ, J < N →
  let g := fun n => Nat.gcd (digSum (L n ++ [m])) (cat (L n ++ [m]))
  16 * (∑ n ∈ range N, ((g n).primeFactors.filter fun p => 7 < p).card) ≤ N

theorem main : H1 → H2 → OMA.R_oeis_a336893_R1.H3 := by
  intro localOk rest
  apply greedy
  intro m hm M
  obtain ⟨J,upper⟩ := rest m hm
  obtain ⟨N,b,lower⟩ := localOk m hm (M+J)
  specialize upper N (by omega)
  let g := fun n => Nat.gcd (digSum (L n ++ [m])) (cat (L n ++ [m]))
  let S := (Ico (M+J) N).filter fun n => ∀ p : ℕ, p.Prime → p ≤ 7 → ¬ p ∣ g n
  let w := fun n => ((g n).primeFactors.filter fun p => 7 < p).card
  change N < 16*S.card at lower
  change 16 * (∑ n ∈ range N, w n) ≤ N at upper
  by_contra miss
  have pay (n : ℕ) (a : n ∈ S) : 1 ≤ w n := by
    obtain ⟨bounds,pass⟩ := mem_filter.mp a
    have le := (mem_Ico.mp bounds).1
    have nz : g n ≠ 0 := fun e => pass 2 Nat.prime_two (by decide) (by rw [e]; exact dvd_zero _)
    have ne : g n ≠ 1 := fun e => miss ⟨n,by omega,e⟩
    have p := Nat.minFac_prime ne
    have d := Nat.minFac_dvd (g n)
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨p,d,nz⟩,
      lt_of_not_ge fun u => pass _ p u d⟩⟩
  have sub : S ⊆ range N := fun n a => mem_range.mpr (mem_Ico.mp (mem_filter.mp a).1).2
  have count : S.card ≤ ∑ n ∈ range N, w n := by
    calc
      _ = ∑ _n ∈ S, 1 := by simp
      _ ≤ ∑ n ∈ S, w n := sum_le_sum pay
      _ ≤ _ := sum_le_sum_of_subset sub
  omega

end
end OMA.R_oeis_a336893_R1_H3_R1
