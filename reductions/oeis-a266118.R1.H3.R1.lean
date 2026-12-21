import OMAReductions.R_oeis_a266118_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a266118_R1_H3_R1
open Finset OMA.S_oeis_a266118
open scoped Classical
noncomputable section

/-- Hit a single small multiple of a factorial at unbounded levels.
The multiplier may vary, and no prescribed level is required. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k d i : ℕ, B ≤ k ∧ 0 < d ∧ d^2 ≤ k ∧ 1 ≤ i ∧ a i = k.factorial*d

/-- Static mixed radix computation. This concerns all small multipliers,
independently of whether any such value ever appears in the sequence. -/
def H2 : Prop :=
  ∀ k u : ℕ, 0 < u → u ≤ k →
    fdig (k.factorial*u) = List.replicate (k-1) 0 ++ [u]

lemma stabilize (L : ℕ → List ℕ) (mono : ∀ i j, i ≤ j → L i ⊆ L j) (B : ℕ) :
    ∃ N, ∀ x ≤ B, ∀ k, x ∈ L k → x ∈ L N := by
  induction B with
  | zero =>
    by_cases e : ∃ n, 0 ∈ L n
    · obtain ⟨n,hn⟩ := e
      exact ⟨n,fun x hx k _ => by simpa [show x = 0 by omega] using hn⟩
    refine ⟨0,fun x hx k hk => ?_⟩
    have : x = 0 := by omega
    subst x
    exact (e ⟨k,hk⟩).elim
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases e : ∃ n, B+1 ∈ L n
    · obtain ⟨n,hn⟩ := e
      refine ⟨max n N,fun x hx k hk => ?_⟩
      rcases hx.eq_or_lt with he|hlt
      · subst x
        exact mono _ _ (le_max_left n N) hn
      · exact mono _ _ (le_max_right n N) (hN x (by omega) k hk)
    refine ⟨N,fun x hx k hk => hN x ?_ k hk⟩
    by_contra! gt
    have : x = B+1 := by omega
    subst x
    exact e ⟨k,hk⟩

lemma grows (i j : ℕ) (h : i ≤ j) : terms i ⊆ terms j := by
  induction j,h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ j _ ih =>
    rw [terms]
    exact fun _ ht => List.mem_cons_of_mem _ (ih ht)

lemma readout {m n : ℕ} (h : m ∈ terms n) : ∃ i ≥ 1, a i = m := by
  induction n with
  | zero =>
    simp [terms] at h
    subst m
    exact ⟨1,le_rfl,rfl⟩
  | succ n ih =>
    rw [terms] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨n+2,by omega,rfl⟩
    exact ih h

lemma suitable (digits : H2) {k d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdk : d^2 ≤ k) (hmk : m^2 ≤ k) : Good (k.factorial*d*m) := by
  have bound : d*m ≤ k := by
    rcases le_total d m with h|h
    · exact (Nat.mul_le_mul_right m h).trans (by simpa [pow_two] using hmk)
    · exact (Nat.mul_le_mul_left d h).trans (by simpa [pow_two] using hdk)
  intro t ht
  rw [mul_assoc,digits k (d*m) (by positivity) bound,List.count_append]
  have hzero : (List.replicate (k-1) 0).count t = 0 := by
    rw [List.count_eq_zero_of_not_mem]
    simp [ht]
  rw [hzero,zero_add]
  simpa using (List.count_le_length (a := t) (l := [d*m]))

theorem main : H1 → H2 → OMA.R_oeis_a266118_R1.H3 := by
  intro hits digits m hm
  change 1 ≤ m at hm
  obtain ⟨N,hN⟩ := stabilize terms grows m
  let U := (range (N+1)).sup fun n => (terms n).headD 0
  obtain ⟨k,d,i,hk,hd,hdk,hi,eq⟩ := hits (U + m^2 + 1)
  let n := i-1
  have read : (terms n).headD 0 = k.factorial*d := eq
  have late : N ≤ n := by
    by_contra! h
    have le : (terms n).headD 0 ≤ U :=
      le_sup (f := fun j => (terms j).headD 0) (mem_range.mpr (by omega : n < N+1))
    rw [read] at le
    have hfac := Nat.self_le_factorial k
    have := Nat.le_mul_of_pos_right k.factorial hd
    omega
  by_cases mem : m ∈ terms n
  · exact readout mem
  let S := {x : ℕ | 0 < x ∧ x ∉ terms n ∧ Good ((terms n).headD 0 * x)}
  have elig : m ∈ S := by
    refine ⟨hm,mem,?_⟩
    rw [read]
    exact suitable digits hd hm hdk (by omega)
  have newval : sInf S ∈ terms (n+1) := by
    rw [terms]
    exact List.mem_cons_self
  have sel : sInf S ∈ S := Nat.sInf_mem ⟨_,elig⟩
  exact (sel.2.1 (grows N n late (hN _ (Nat.sInf_le elig) _ newval))).elim

end
end OMA.R_oeis_a266118_R1_H3_R1
