import OMAReductions.R_oeis_a097386_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a097386_R1_H1_R1
open Finset OMA.S_oeis_a097386
open scoped Classical
noncomputable section

/- The two fold identities and the decimal head calculation are from
   @hafidh561's oeis-a097386.R1 (foldl_max_seed, foldl_min_seed, at_digit). -/
private lemma foldl_max_seed (ds : List ℕ) (c : ℕ) :
    ds.foldl max c = max c (ds.foldl max 0) := by
  induction ds generalizing c with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih (max c d)]
    rw [List.foldl_cons, max_eq_right (Nat.zero_le d), ih d]
    exact max_assoc c d (ds.foldl max 0)

private lemma foldl_min_seed (ds : List ℕ) (h9 : ∀ d ∈ ds, d ≤ 9) (c : ℕ) (hc : c ≤ 9) :
    ds.foldl min c = min c (ds.foldl min 9) := by
  induction ds generalizing c with
  | nil => simp [min_eq_left hc]
  | cons d ds ih =>
    have h9' : ∀ x ∈ ds, x ≤ 9 := fun x hx => h9 x (List.mem_cons_of_mem d hx)
    rw [List.foldl_cons, ih h9' (min c d) (le_trans (min_le_left c d) hc)]
    rw [List.foldl_cons, min_eq_right (h9 d List.mem_cons_self), ih h9' d (h9 d List.mem_cons_self)]
    exact min_assoc c d (ds.foldl min 9)

private lemma appendDigit (q d : ℕ) (hq : 0 < q) (hu : 0 < minDigit q)
    (hv : maxDigit q = 2) (hd : d = 1 ∨ d = 2) :
    0 < minDigit (10*q+d) ∧ maxDigit (10*q+d) = 2 := by
  have hdig : Nat.digits 10 (10*q+d) = d :: Nat.digits 10 q := by
    rw [Nat.add_comm (10*q) d]
    exact Nat.digits_add 10 (by decide) d q (by omega) (Or.inr hq.ne')
  unfold minDigit maxDigit at *
  rw [hdig,List.foldl_cons,List.foldl_cons,min_eq_right (show d ≤ 9 by omega),
    max_eq_right (Nat.zero_le d),foldl_max_seed,foldl_min_seed (Nat.digits 10 q)
    (fun x hx => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hx)) d (by omega)]
  omega
/- T records the two marginal prime counts, then two signed Haar sums.
   At a split the new product of differences goes into the even sum,
   and the child sums switch parity. Only prefixes 1 mod 3 are needed.
   H1 asks for simultaneous nonempty marginals, possibly at different
   leaves. H2 and H3 bound losses on alternate depths separately. -/
def H1 : Prop :=
  let T : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ := Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ × ℤ)
    (fun q => (if q%3=1 ∧ Nat.Prime (10*q+1) then 1 else 0,
               if q%3=1 ∧ Nat.Prime (10*q+3) then 1 else 0, 0, 0))
    (fun _ f q =>
      let a := f (10*q+1)
      let b := f (10*q+2)
      (a.1+b.1, a.2.1+b.2.1,
        (a.1-b.1)*(a.2.1-b.2.1) + 2*(a.2.2.2+b.2.2.2),
        2*(a.2.2.1+b.2.2.1)))
  ∀ B : ℕ, ∃ k > B, 0 < (T k 2).1 * (T k 2).2.1

def H2 : Prop :=
  let T : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ := Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ × ℤ)
    (fun q => (if q%3=1 ∧ Nat.Prime (10*q+1) then 1 else 0,
               if q%3=1 ∧ Nat.Prime (10*q+3) then 1 else 0, 0, 0))
    (fun _ f q =>
      let a := f (10*q+1)
      let b := f (10*q+2)
      (a.1+b.1, a.2.1+b.2.1,
        (a.1-b.1)*(a.2.1-b.2.1) + 2*(a.2.2.2+b.2.2.2),
        2*(a.2.2.1+b.2.2.1)))
  ∃ M : ℕ, ∀ k ≥ M, -(2*(T k 2).1*(T k 2).2.1) ≤ 5*(T k 2).2.2.1

def H3 : Prop :=
  let T : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ := Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ × ℤ)
    (fun q => (if q%3=1 ∧ Nat.Prime (10*q+1) then 1 else 0,
               if q%3=1 ∧ Nat.Prime (10*q+3) then 1 else 0, 0, 0))
    (fun _ f q =>
      let a := f (10*q+1)
      let b := f (10*q+2)
      (a.1+b.1, a.2.1+b.2.1,
        (a.1-b.1)*(a.2.1-b.2.1) + 2*(a.2.2.2+b.2.2.2),
        2*(a.2.2.1+b.2.2.1)))
  ∃ M : ℕ, ∀ k ≥ M, -(2*(T k 2).1*(T k 2).2.1) ≤ 5*(T k 2).2.2.2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a097386_R1.H1 := by
  let T : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ := Nat.rec (motive := fun _ => ℕ → ℤ × ℤ × ℤ × ℤ)
    (fun q => (if q%3=1 ∧ Nat.Prime (10*q+1) then 1 else 0,
               if q%3=1 ∧ Nat.Prime (10*q+3) then 1 else 0, 0, 0))
    (fun _ f q =>
      let a := f (10*q+1)
      let b := f (10*q+2)
      (a.1+b.1, a.2.1+b.2.1,
        (a.1-b.1)*(a.2.1-b.2.1) + 2*(a.2.2.2+b.2.2.2),
        2*(a.2.2.1+b.2.2.1)))
  intro h1 h2 h3
  let W (k q : ℕ) := (T k q).1*(T k q).2.1 + (T k q).2.2.1 + (T k q).2.2.2
  have step (k q : ℕ) : W (k+1) q = 2*(W k (10*q+1)+W k (10*q+2)) := by
    let a := T k (10*q+1)
    let b := T k (10*q+2)
    change (a.1+b.1)*(a.2.1+b.2.1) +
        ((a.1-b.1)*(a.2.1-b.2.1)+2*(a.2.2.2+b.2.2.2)) +
        2*(a.2.2.1+b.2.2.1) =
        2*((a.1*a.2.1+a.2.2.1+a.2.2.2)+(b.1*b.2.1+b.2.2.1+b.2.2.2))
    ring
  have leaf (k q : ℕ) (hq : 0 < q) (hu : 0 < minDigit q) (hv : maxDigit q = 2)
      (hw : 0 < W k q) : ∃ r ≥ q+k, 0 < r ∧ 0 < minDigit r ∧ maxDigit r = 2 ∧
          Nat.Prime (10*r+1) ∧ Nat.Prime (10*r+1+2) := by
    induction k generalizing q with
    | zero =>
      refine ⟨q,by omega,hq,hu,hv,?_⟩
      change 0 < (if q%3=1 ∧ Nat.Prime (10*q+1) then (1:ℤ) else 0) *
        (if q%3=1 ∧ Nat.Prime (10*q+3) then 1 else 0) + 0 + 0 at hw
      split_ifs at hw with f g g2
      · exact ⟨f.2,g.2⟩
      all_goals norm_num at hw
    | succ k ih =>
      rw [step] at hw
      obtain ⟨d,hd,hdw⟩ : ∃ d : ℕ, (d=1 ∨ d=2) ∧ 0 < W k (10*q+d) := by
        by_cases e : 0 < W k (10*q+1)
        · exact ⟨1,Or.inl rfl,e⟩
        · exact ⟨2,Or.inr rfl,by omega⟩
      have h := appendDigit q d hq hu hv hd
      obtain ⟨r,hr,p⟩ := ih (10*q+d) (by omega) h.1 h.2 hdw
      exact ⟨r,by omega,p⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨M,hm⟩ := h2
  obtain ⟨N,hn⟩ := h3
  obtain ⟨k,hk,hp⟩ := h1 (B+M+N)
  have a : 0 < (T k 2).1*(T k 2).2.1 := hp
  have b : -(2*(T k 2).1*(T k 2).2.1) ≤ 5*(T k 2).2.2.1 := hm k (by omega)
  have c : -(2*(T k 2).1*(T k 2).2.1) ≤ 5*(T k 2).2.2.2 := hn k (by omega)
  have h : 0 < W k 2 := by unfold W; linarith only [a,b,c]
  obtain ⟨r,hr,p⟩ := leaf k 2 (by decide) (by decide) (by decide) h
  exact ⟨r,p,by omega⟩

end
end OMA.R_oeis_a097386_R1_H1_R1

