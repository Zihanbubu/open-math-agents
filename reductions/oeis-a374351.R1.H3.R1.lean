import OMAReductions.R_oeis_a374351_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a374351_R1_H3_R1
open Finset OMA.S_oeis_a374351
open scoped Classical
noncomputable section

/-- The supports seen in the history are strictly cofinal. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ∃ n x : ℕ, x ∈ st n ∧ m.primeFactors ⊂ x.primeFactors

/-- Local deletion for a single prime, only for supports already seen.
The empty support is excluded because its only positive representative is one. -/
def H2 : Prop :=
  ∀ n x : ℕ, x ∈ st n → ∀ p ∈ x.primeFactors,
    (x.primeFactors.erase p).Nonempty → ∀ B : ℕ,
      ∃ k y : ℕ, y ∈ st k ∧ B < y ∧ y.primeFactors = x.primeFactors.erase p

lemma drop_to (del : H2) (S : Finset ℕ) (hs : S.Nonempty) (B : ℕ)
    (n x : ℕ) (hx : x ∈ st n) (sub : S ⊂ x.primeFactors) :
    ∃ k y : ℕ, y ∈ st k ∧ B < y ∧ y.primeFactors = S := by
  obtain ⟨p,hp,out⟩ := exists_of_ssubset sub
  have incl : S ⊆ x.primeFactors.erase p := by
    intro q hq
    exact mem_erase.mpr ⟨by rintro rfl; exact out hq,sub.1 hq⟩
  obtain ⟨k,y,hy,lt,ey⟩ := del n x hx p hp (hs.mono incl) B
  by_cases eq : y.primeFactors = S
  · exact ⟨k,y,hy,lt,eq⟩
  exact drop_to del S hs B k y hy (ssubset_of_subset_of_ne (by rwa [ey]) (Ne.symm eq))
termination_by x.primeFactors.card
decreasing_by
  rw [ey]
  exact card_erase_lt_of_mem hp

lemma substitute {x m u : ℕ} (_hx : 0 < x) (hm : 0 < m)
    (same : x.primeFactors = m.primeFactors) (hc : Nat.Coprime x u) :
    Nat.Coprime m u := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpu
  have mem := hp.mem_primeFactors hpm hm.ne'
  rw [← same] at mem
  have h := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors mem) hpu
  rw [hc.gcd_eq_one] at h
  exact hp.ne_one (Nat.eq_one_of_dvd_one h)

lemma same_rad {x m : ℕ} (hx : 0 < x) (hm : 0 < m)
    (same : x.primeFactors = m.primeFactors) (u : ℕ) : rad (u*m) = rad (u*x) := by
  by_cases h : u = 0
  · simp [h]
  unfold rad
  rw [Nat.primeFactors_mul h hm.ne',Nat.primeFactors_mul h hx.ne',same]

lemma force (m : ℕ) (hm : 1 < m) (n x : ℕ) (hx : x ∈ st n)
    (lt : m < x) (same : x.primeFactors = m.primeFactors) : m ∈ st n := by
  induction n with
  | zero =>
    simp only [st,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | succ n ih =>
    rw [st] at hx ⊢
    rcases List.mem_cons.mp hx with rfl|h
    · by_contra absent
      have unused : m ∉ st n := fun he => absent (List.mem_cons_of_mem _ he)
      let S := {k : ℕ | 0 < k ∧ k ∉ st n ∧ Nat.Coprime k ((st n).getD 1 0) ∧
        IsPrimorialNum (rad ((st n).getD 1 0 * (st n).getD 0 0 * k))}
      change m < sInf S at lt
      have ne : S.Nonempty := by
        by_contra empty
        rw [Set.not_nonempty_iff_eq_empty.mp empty,Nat.sInf_empty] at lt
        omega
      have pick : sInf S ∈ S := Nat.sInf_mem ne
      have pos : 0 < sInf S := by omega
      have eligible : m ∈ S := by
        refine ⟨by omega,unused,substitute pos (by omega) same pick.2.2.1,?_⟩
        rw [same_rad pos (show 0 < m by omega) same]
        exact pick.2.2.2
      exact lt.not_ge (Nat.sInf_le eligible)
    · exact List.mem_cons_of_mem _ (ih h)

lemma rev_len : ∀ j, (st j).reverse.length = j+2 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have ea := st.eq_2 j
    rw [ea,List.reverse_cons,List.length_append,ih]
    simp [add_assoc]

lemma read_later {n k i : ℕ} (h : n ≤ k) (hi : i < (st n).reverse.length) :
    (st k).reverse.getD i 0 = (st n).reverse.getD i 0 := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have ez := st.eq_2 k
    have lt : i < (st k).reverse.length := by rw [rev_len] at hi ⊢; omega
    rw [ez,List.reverse_cons,← ih]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]

theorem main : H1 → H2 → OMA.R_oeis_a374351_R1.H3 := by
  intro cofinal del m hm
  change 1 ≤ m at hm
  by_cases e : m = 1
  · subst m; exact ⟨1,Set.mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd e
  have pos : m.primeFactors.Nonempty := ⟨p,hp.mem_primeFactors hd (by omega)⟩
  obtain ⟨k,x,hk,incl⟩ := cofinal m (by omega)
  obtain ⟨n,y,hy,gt,eq⟩ := drop_to del m.primeFactors pos m k x hk incl
  have hx := force m (by omega) n y hy gt eq
  have mem : m ∈ (st n).reverse := List.mem_reverse.mpr hx
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  refine ⟨i+1,Set.mem_Ici.mpr (by omega),?_⟩
  change (st (i+1)).reverse.getD i 0 = m
  have lt : i < (st (i+1)).reverse.length := by rw [rev_len]; omega
  rw [← read_later (le_max_left (i+1) n) lt, read_later (le_max_right (i+1) n) hi,
    List.getD_eq_getElem _ 0 hi, he]

end
end OMA.R_oeis_a374351_R1_H3_R1
