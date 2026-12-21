import OMAReductions.R_oeis_a358444_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a358444_R1_H3_R1
open Finset OMA.S_oeis_a358444
open scoped Classical
noncomputable section

/-- In the anisotropic case ask for returns to the origin modulo p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (¬ ∃ r : ℕ, p ∣ r^2+1) → ∀ N : ℕ,
    ∃ n ≥ N, ∃ x y t, build n = x :: y :: t ∧ p ∣ x ∧ p ∣ y

/-- In the split case ask for returns to one of the isotropic lines.
The choice of root may vary with the return. This also includes p = 2. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ r : ℕ, p ∣ r^2+1) → ∀ N : ℕ,
    ∃ n ≥ N, ∃ x y t, build n = x :: y :: t ∧
      ∃ r : ℕ, p ∣ r^2+1 ∧ p ∣ x+r*y

lemma linear {p r x y : ℕ} (hr : p ∣ r^2+1) (hl : p ∣ x+r*y) :
    p ∣ y^2+x^2 := by
  have h : p ∣ (y^2+x^2) + (x+r*y)*(r*y) := by
    rw [show (y^2+x^2) + (x+r*y)*(r*y) = (x+r*y)*x + (r^2+1)*y^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hl _) (dvd_mul_of_dvd_left hr _)
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hl (r*y))).mpr h

lemma returning (u : H1) (v : H2) (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, ∃ x y t, build n = x :: y :: t ∧ p ∣ y^2+x^2 := by
  by_cases h : ∃ r : ℕ, p ∣ r^2+1
  · obtain ⟨n,hn,x,y,t,e,r,hr,hl⟩ := v p hp h N
    exact ⟨n,hn,x,y,t,e,linear hr hl⟩
  obtain ⟨n,hn,x,y,t,e,hx,hy⟩ := u p hp h N
  exact ⟨n,hn,x,y,t,e,dvd_add (dvd_pow hy (by decide)) (dvd_pow hx (by decide))⟩

lemma extend (n : ℕ) : ∃ z, build (n+1) = z :: build n := by
  have shape : ∀ k, ∃ x y t, build k = x :: y :: t := by
    intro k
    induction k with
    | zero => exact ⟨2,1,[],rfl⟩
    | succ k ih =>
      obtain ⟨x,y,t,e⟩ := ih
      rw [build,e]
      exact ⟨_,_,_,rfl⟩
  obtain ⟨x,y,t,e⟩ := shape n
  rw [build,e]
  exact ⟨_,rfl⟩

lemma stays {j k : ℕ} (h : j ≤ k) : build j ⊆ build k := by
  induction k, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ k _ ih =>
    obtain ⟨z,ez⟩ := extend k
    rw [ez]
    exact fun _ ht => List.mem_cons_of_mem z (ih ht)

lemma cover (u : H1) (v : H2) (m : ℕ) (hm : 1 ≤ m) :
    ∃ N, ∀ j : ℕ, 1 ≤ j → j ≤ m → j ∈ build N := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨0,fun j hj hj' => ?_⟩
    have : j = 1 := by omega
    simp [this,build]
  | succ m hm ih =>
    obtain ⟨N,all⟩ := ih
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m+1 ≠ 1 by omega)
    obtain ⟨n,hn,x,y,t,e,hret⟩ := returning u v p hp N
    have prev : ∀ j : ℕ, 1 ≤ j → j ≤ m → j ∈ build n :=
      fun j hj hj' => stays hn (all j hj hj')
    refine ⟨n+1,fun j hj hj' => ?_⟩
    by_cases low : j ≤ m
    · exact stays (Nat.le_succ n) (prev j hj low)
    have eq : j = m+1 := by omega
    subst j
    by_cases used : m+1 ∈ build n
    · exact stays (Nat.le_succ n) used
    let S := {z : ℕ | 0 < z ∧ z ∉ x::y::t ∧ 1 < Nat.gcd z (y^2+x^2)}
    have hg := Nat.dvd_gcd hd hret
    have mem : m+1 ∈ S := ⟨by omega,by rwa [← e],
      lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hg)⟩
    have sel : sInf S ∈ S := Nat.sInf_mem ⟨_,mem⟩
    have bound : sInf S ≤ m+1 := Nat.sInf_le mem
    have exactval : sInf S = m+1 := by
      by_contra hne
      have hpos := sel.1
      apply sel.2.1
      rw [← e]
      exact prev _ hpos (by omega)
    rw [build,e]
    change m+1 ∈ sInf S :: x :: y :: t
    rw [exactval]
    simp

lemma rev_len : ∀ j, (build j).reverse.length = j+2 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a,ea⟩ := extend j
    rw [ea,List.reverse_cons,List.length_append,ih]
    simp [add_assoc]

lemma read_later {n k i : ℕ} (h : n ≤ k) (hi : i < (build n).reverse.length) :
    (build k).reverse.getD i 0 = (build n).reverse.getD i 0 := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    obtain ⟨z,ez⟩ := extend k
    have lt : i < (build k).reverse.length := by rw [rev_len] at hi ⊢; omega
    rw [ez,List.reverse_cons,← ih]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]

theorem main : H1 → H2 → OMA.R_oeis_a358444_R1.H3 := by
  intro u v m hm
  obtain ⟨n,hn⟩ := cover u v m hm
  have mem : m ∈ (build n).reverse := List.mem_reverse.mpr (hn m hm le_rfl)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  refine ⟨i+1,Set.mem_Ici.mpr (by omega),?_⟩
  change (build (i+1)).reverse.getD i 0 = m
  have lt : i < (build (i+1)).reverse.length := by rw [rev_len]; omega
  rw [← read_later (le_max_left (i+1) n) lt, read_later (le_max_right (i+1) n) hi,
    List.getD_eq_getElem _ 0 hi, he]

end
end OMA.R_oeis_a358444_R1_H3_R1
