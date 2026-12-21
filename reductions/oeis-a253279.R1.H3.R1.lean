import OMAReductions.R_oeis_a253279_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a253279_R1_H3_R1
open OMA.S_oeis_a253279
open scoped Classical
noncomputable section

/-- Geometry only. At each of the first three corners of a ring,
the only earlier lattice neighbor is the preceding position. -/
def H1 : Prop :=
  ∀ r j : ℕ, 2 ≤ r → 1 ≤ j → j ≤ 3 →
    let c := (2*r-1)^2 + 2*r*j
    ∀ q : ℕ, 1 ≤ q → q < c → Adj (pos q) (pos c) → q+1 = c

/-- Arithmetic only. At arbitrarily late precorner indices the value
is a multiple of the given prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ r j : ℕ, 2 ≤ r ∧ 1 ≤ j ∧ j ≤ 3 ∧
    let c := (2*r-1)^2 + 2*r*j
    B ≤ c ∧ p ∣ a (c-1)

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

lemma longer (i j : ℕ) (h : i ≤ j) : build i ⊆ build j := by
  induction j,h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ j _ ih =>
    rw [build]
    exact fun _ ht => List.mem_append.mpr (Or.inl (ih ht))

lemma len (n : ℕ) : (build n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build,List.length_append,ih]; simp

lemma persist {n k i : ℕ} (h : n ≤ k) (hi : i < n+2) :
    (build k).getD i 0 = (build n).getD i 0 := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have lt : i < (build k).length := by rw [len]; omega
    rw [build,← ih]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]

lemma at_pos (n : ℕ) : a (n+3) = OMA.S_oeis_a253279.next (build n) := by
  unfold a
  rw [persist (show n+1 ≤ n+3 by omega) (by omega),build]
  have eq : n+3-1 = (build n).length := by rw [len]; omega
  rw [eq]
  simp [List.getD_eq_getElem?_getD]

lemma field_mem {m n : ℕ} (h : m ∈ build n) : ∃ k ≥ 1, a k = m := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  rw [len] at hi
  refine ⟨i+1,by omega,?_⟩
  change (build (i+1)).getD i 0 = m
  rw [← persist (le_max_left (i+1) n) (by omega),persist (le_max_right (i+1) n) hi]
  exact (List.getD_eq_getElem _ _ (by rw [len]; omega)).trans he

lemma preset_hits (m : ℕ) (hm : 1 ≤ m) (h : m ≤ 5) : ∃ k ≥ 1, a k = m := by
  interval_cases m
  · exact field_mem (n := 0) (by simp [build])
  · exact field_mem (n := 0) (by simp [build])
  · exact ⟨1+3,by decide,(at_pos 1).trans (by simp [OMA.S_oeis_a253279.next,len,preset])⟩
  · exact ⟨3+3,by decide,(at_pos 3).trans (by simp [OMA.S_oeis_a253279.next,len,preset])⟩
  · exact ⟨5+3,by decide,(at_pos 5).trans (by simp [OMA.S_oeis_a253279.next,len,preset])⟩

theorem main : H1 → H2 → OMA.R_oeis_a253279_R1.H3 := by
  intro geometry recur m hm
  change 1 ≤ m at hm
  by_cases low : m ≤ 5
  · exact preset_hits m hm low
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨N,hN⟩ := stabilize build longer m
  obtain ⟨r,j,hr,hj,hj',hc,hd⟩ := recur p hp (N+10)
  let c := (2*r-1)^2 + 2*r*j
  change N+10 ≤ c at hc
  change p ∣ a (c-1) at hd
  let k := c-3
  have le : N ≤ k := by unfold k; omega
  have eq : (build k).length + 1 = c := by rw [len]; unfold k; omega
  by_cases used : m ∈ build k
  · exact field_mem used
  let S := {z : ℕ | 0 < z ∧ z ∉ build k ∧ z ≠ 3 ∧ z ≠ 4 ∧ z ≠ 5 ∧
    ∀ q : ℕ, 1 ≤ q → q ≠ c → Adj (pos q) (pos c) →
      val (build k) q ≠ 0 → 1 < Nat.gcd z (val (build k) q)}
  have legal : m ∈ S := by
    refine ⟨by omega,used,by omega,by omega,by omega,?_⟩
    intro q hq ne ad hv
    have lt : q < c := by
      by_contra! h
      have qt : ¬q ≤ (build k).length := by omega
      exact hv (by simp [val,qt,preset,show q ≠ 0 by omega,show q ≠ 4 by omega,
        show q ≠ 6 by omega,show q ≠ 8 by omega])
    have prev : q+1 = c := geometry r j hr hj hj' q hq lt ad
    have read : val (build k) q = a (c-1) := by
      have qeq : q = c-1 := by omega
      rw [val, if_neg (by omega),if_pos (by omega),qeq,a]
      exact (persist (show k ≤ c-1 by unfold k; omega) (by unfold k; omega)).symm
    have dvd : p ∣ val (build k) q := by rwa [read]
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd div dvd))
  have sel : sInf S ∈ S := Nat.sInf_mem ⟨_,legal⟩
  have stepval : OMA.S_oeis_a253279.next (build k) = sInf S := by
    have z : preset c = 0 := by
      simp [preset,show c ≠ 4 by omega,show c ≠ 6 by omega,show c ≠ 8 by omega]
    rw [OMA.S_oeis_a253279.next,eq,if_neg (by simp [z])]
  have now : sInf S ∈ build (k+1) := by rw [build,stepval]; simp
  exact (sel.2.1 (longer N k le (hN _ (Nat.sInf_le legal) _ now))).elim

end
end OMA.R_oeis_a253279_R1_H3_R1
