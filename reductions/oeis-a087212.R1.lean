import OMAStatements.S_oeis_a087212
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a087212_R1
open Finset OMA.S_oeis_a087212
open scoped Classical
noncomputable section

/-- For a symmetric seed, completing the rows and then the columns
must either fail a column test or break symmetry. -/
def H1 : Prop :=
  ∀ n k : ℕ, 14 ≤ n → k = n/2+1 → ∀ h : k ≤ n,
    ∀ F : (Fin k → Fin 9) → Fin n → Fin 9,
    (∀ r, IsSquare (rowNumber n r) → F (fun i => r (Fin.castLE h i)) = r) →
    ∀ P : Fin k → Fin k → Fin 9, (∀ i j, P i j = P j i) →
    (∀ i, ∃ r, IsSquare (rowNumber n r) ∧ ∀ t, r (Fin.castLE h t) = P i t) →
    let V := fun j => F (fun i => F (P i) j)
    (∀ j, IsSquare (rowNumber n (V j))) → ∃ i j, V j i ≠ V i j

/-- For a nonsymmetric seed, testing the two orientations separately
must reveal a discrepancy when both pass the column tests. -/
def H2 : Prop :=
  ∀ n k : ℕ, 14 ≤ n → k = n/2+1 → ∀ h : k ≤ n,
    ∀ F : (Fin k → Fin 9) → Fin n → Fin 9,
    (∀ r, IsSquare (rowNumber n r) → F (fun i => r (Fin.castLE h i)) = r) →
    ∀ P : Fin k → Fin k → Fin 9, (∃ i j, P i j ≠ P j i) →
    (∀ i, ∃ r, IsSquare (rowNumber n r) ∧ ∀ t, r (Fin.castLE h t) = P i t) →
    let V := fun j => F (fun i => F (P i) j)
    let W := fun j => F (fun i => F (fun a => P a i) j)
    (∀ i, ∃ r, IsSquare (rowNumber n r) ∧ ∀ t, r (Fin.castLE h t) = P t i) →
    (∀ j, IsSquare (rowNumber n (V j))) →
    (∀ j, IsSquare (rowNumber n (W j))) → ∃ i j, V j i ≠ W i j

lemma readRow (n : ℕ) (r : Fin n → Fin 9) :
    rowNumber n r = (List.ofFn r).foldl (fun a d => a * 10 + digit d) 0 := by
  unfold rowNumber
  rw [show (fun i => digit (r i)) = digit ∘ r from rfl,← List.map_ofFn]
  rw [List.foldl_map]

lemma readInj (l r : List (Fin 9)) (hl : l.length = r.length)
    (x y : ℕ) (he : l.foldl (fun a d => a*10+digit d) x =
      r.foldl (fun a d => a*10+digit d) y) : x = y ∧ l = r := by
  induction l generalizing r x y with
  | nil =>
    cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at hl
    | cons b r =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      obtain ⟨head,tail⟩ := ih r hl (x*10+digit a) (y*10+digit b) he
      unfold digit at head
      have : a = b := by omega
      exact ⟨by omega,by rw [this,tail]⟩

lemma interval (l : List (Fin 9)) (x : ℕ) :
    let z := l.foldl (fun a d => a*10+digit d) x
    x*10^l.length ≤ z ∧ z < (x+1)*10^l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨lo,hi⟩ := ih (x*10+digit a)
    simp only [List.length_cons,List.foldl_cons,pow_succ]
    constructor
    · calc
        _ = (x*10)*10^l.length := by ring
        _ ≤ _ := le_trans (Nat.mul_le_mul_right _ (by omega)) lo
    · apply lt_of_lt_of_le hi
      rw [show (x+1)*(10^l.length*10) = ((x+1)*10)*10^l.length by ring]
      apply Nat.mul_le_mul_right
      unfold digit
      omega

lemma firstDigit (n : ℕ) (hn : 0 < n) (r : Fin n → Fin 9) :
    10^(n-1) ≤ rowNumber n r := by
  cases n with
  | zero => omega
  | succ n =>
    rw [readRow,List.ofFn_succ,List.foldl_cons,Nat.succ_sub_one]
    have bd := (interval (List.ofFn fun i : Fin n => r i.succ) (0*10+digit (r 0))).1
    rw [List.length_ofFn] at bd
    exact le_trans (Nat.le_mul_of_pos_left _ (by simp [digit])) bd

lemma squareSep {x y q : ℕ} (hx : IsSquare x) (hy : IsSquare y)
    (large : q^2 ≤ x) (lt : x < y) : x+q ≤ y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hl : q ≤ a := by nlinarith
  have step : a+1 ≤ b := by nlinarith
  nlinarith

lemma determined (n k : ℕ) (hn : 14 ≤ n) (hk : k = n/2+1) (h : k ≤ n)
    (r s : Fin n → Fin 9) (hr : IsSquare (rowNumber n r)) (hs : IsSquare (rowNumber n s))
    (same : ∀ i : Fin k, r (Fin.castLE h i) = s (Fin.castLE h i)) : r = s := by
  have common : (List.ofFn r).take k = (List.ofFn s).take k := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    have ik : i < k := by simp at hi; omega
    simpa using same ⟨i,ik⟩
  let z := ((List.ofFn r).take k).foldl (fun a d => a*10+digit d) 0
  let q := 10^(n-k)
  have row (t : Fin n → Fin 9) (ht : (List.ofFn r).take k = (List.ofFn t).take k) :
      z*q ≤ rowNumber n t ∧ rowNumber n t < (z+1)*q := by
    have dec : rowNumber n t =
        ((List.ofFn t).drop k).foldl (fun a d => a*10+digit d) z := by
      unfold z
      rw [ht,← List.foldl_append,List.take_append_drop,readRow]
    rw [dec]
    simpa only [q,List.length_drop,List.length_ofFn] using
      interval ((List.ofFn t).drop k) z
  have rr := row r rfl
  have ss := row s common
  have lower : q^2 ≤ 10^(n-1) := by
    unfold q
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : rowNumber n r = rowNumber n s := by
    rw [add_mul,one_mul] at rr ss
    rcases lt_trichotomy (rowNumber n r) (rowNumber n s) with lt|e|gt
    · have := squareSep hr hs (lower.trans (firstDigit n (by omega) r)) lt
      omega
    · exact e
    · have := squareSep hs hr (lower.trans (firstDigit n (by omega) s)) gt
      omega
  rw [readRow,readRow] at eq
  exact List.ofFn_injective (readInj _ _ (by simp) 0 0 eq).2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087212.main := by
  intro h1 h2 n hn
  unfold a
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  rintro ⟨g,rows,cols⟩
  let k := n/2+1
  have hk : k ≤ n := by unfold k; omega
  let e := Fin.castLE hk
  let A := fun (p : Fin k → Fin 9) (r : Fin n → Fin 9) =>
    IsSquare (rowNumber n r) ∧ ∀ i, r (e i) = p i
  let F := fun p => if h : ∃ r, A p r then Classical.choose h else fun _ : Fin n => (0 : Fin 9)
  have dec (r : Fin n → Fin 9) (hr : IsSquare (rowNumber n r)) :
      F (fun i => r (e i)) = r := by
    have hex : ∃ s, A (fun i => r (e i)) s := ⟨r,hr,fun _ => rfl⟩
    unfold F
    rw [dif_pos hex]
    exact determined n k hn rfl hk _ _ (Classical.choose_spec hex).1 hr (Classical.choose_spec hex).2
  let P := fun i j => g (e i) (e j)
  let V := fun j => F (fun i => F (P i) j)
  let W := fun j => F (fun i => F (fun a => P a i) j)
  have vc (j : Fin n) : V j = fun i => g i j := by
    have inner (i : Fin k) : F (P i) = g (e i) := dec _ (rows _)
    unfold V
    simp_rw [inner]
    exact dec _ (cols j)
  have wr (j : Fin n) : W j = g j := by
    have inner (i : Fin k) : F (fun a => P a i) = fun t => g t (e i) := dec _ (cols _)
    unfold W
    simp_rw [inner]
    exact dec _ (rows j)
  have goodV (j) : IsSquare (rowNumber n (V j)) := by rw [vc]; exact cols j
  have goodW (j) : IsSquare (rowNumber n (W j)) := by rw [wr]; exact rows j
  have seeds (i) : ∃ r, IsSquare (rowNumber n r) ∧ ∀ t, r (e t) = P i t :=
    ⟨g (e i),rows _,fun _ => rfl⟩
  have tseeds (i) : ∃ r, IsSquare (rowNumber n r) ∧ ∀ t, r (e t) = P t i :=
    ⟨fun t => g t (e i),cols _,fun _ => rfl⟩
  by_cases sym : ∀ i j, P i j = P j i
  · obtain ⟨i,j,ne⟩ := h1 n k hn rfl hk F dec P sym seeds goodV
    have eq : V = W := by
      have t : (fun i a => P a i) = P := funext fun i => funext fun j => sym j i
      change (fun j => F (fun i => F (P i) j)) =
        (fun j => F (fun i => F ((fun i a => P a i) i) j))
      rw [t]
    apply ne
    change V j i = V i j
    rw [vc,eq,wr]
  · push Not at sym
    obtain ⟨i,j,ne⟩ := h2 n k hn rfl hk F dec P sym seeds tseeds goodV goodW
    apply ne
    change V j i = W i j
    rw [vc,wr]

end
end OMA.R_oeis_a087212_R1
