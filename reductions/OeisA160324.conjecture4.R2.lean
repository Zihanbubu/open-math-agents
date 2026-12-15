import FormalConjectures.OEIS.«160324»

-- Credit: @Zihanbubu
/-!
Sun, OEIS A160324. Write L = m-2. Sample only every other closed
L-block. A gap longer than 3L then splits automatically. For the
remaining gaps we only need a ternary theorem when *all* binary
slices through both endpoints miss the open interval.
-/
namespace OMA.R_OeisA160324_conjecture4_R2
open OeisA160324

def H1 : Prop :=
  ∀ m : ℕ, 2 < m → ∀ q : ℕ, 0 < q →
    let L := m-2
    ∃ x y z : ℕ,
      let s := polygonalNumber (m+1) x + polygonalNumber (m+2) y + polygonalNumber (m+3) z
      2*L*q ≤ s ∧ s ≤ 2*L*q+L

def H2 : Prop :=
  ∀ m : ℕ, 2 < m → ∀ a b c d e f : ℕ,
    let L := m-2
    let T := fun x y z => polygonalNumber (m+1) x + polygonalNumber (m+2) y + polygonalNumber (m+3) z
    let s := T a b c
    let t := T d e f
    s+L < t → t ≤ s+3*L →
    (∀ x y z, x=a ∨ x=d ∨ y=b ∨ y=e ∨ z=c ∨ z=f → ¬ (s < T x y z ∧ T x y z < t)) →
    ∃ x y z, x ≠ a ∧ x ≠ d ∧ y ≠ b ∧ y ≠ e ∧ z ≠ c ∧ z ≠ f ∧
      s < T x y z ∧ T x y z < t

theorem main : H1 → H2 → type_of% @OeisA160324.conjecture4 := by
  intro grid splitGap m hm n
  let L := m-2
  have pos : 0 < L := by dsimp [L]; omega
  let T := fun x y z => polygonalNumber (m+1) x + polygonalNumber (m+2) y + polygonalNumber (m+3) z
  have sample : ∀ s : ℕ, ∃ x y z, s < T x y z ∧ T x y z ≤ s+3*L := by
    intro s
    obtain ⟨x,y,z,lo,hi⟩ := grid m hm (s/(2*L)+1) (Nat.succ_pos _)
    change 2*L*(s/(2*L)+1) ≤ T x y z at lo
    change T x y z ≤ 2*L*(s/(2*L)+1)+L at hi
    rw [Nat.mul_add,Nat.mul_one] at lo hi
    have decomp := Nat.div_add_mod s (2*L)
    have := Nat.mod_lt s (show 0 < 2*L by omega)
    exact ⟨x,y,z,by omega,by omega⟩
  let S := fun t => n < t ∧ ∃ x y z, T x y z = t
  have ex : ∃ t, S t := by
    obtain ⟨x,y,z,h,_⟩ := sample n
    exact ⟨_,h,x,y,z,rfl⟩
  classical
  let t := Nat.find ex
  obtain ⟨ht,d,e,f,eqt⟩ := Nat.find_spec ex
  change n < t at ht
  let A := fun r => ∃ x y z, T x y z + r = n
  have ea : ∃ r, A r := ⟨n,0,0,0,by simp [T,polygonalNumber]⟩
  let r := Nat.find ea
  obtain ⟨a,b,c,eqs⟩ := Nat.find_spec ea
  let s := T a b c
  change s+r=n at eqs
  change T d e f = t at eqt
  have gap : ∀ x y z, ¬ (s < T x y z ∧ T x y z < t) := by
    rintro x y z ⟨l,h⟩
    by_cases hn : n < T x y z
    · exact not_le_of_gt h (Nat.find_min' ex ⟨hn,x,y,z,rfl⟩)
    have hm' : r ≤ n-T x y z := Nat.find_min' ea ⟨x,y,z,by omega⟩
    omega
  refine ⟨a,b,c,r,?_,eqs.symm⟩
  by_contra! bad
  have lower : s+L < t := by dsimp [L]; omega
  have upper : t ≤ s+3*L := by
    obtain ⟨x,y,z,l,h⟩ := sample s
    exact le_trans (le_of_not_gt (fun u => gap x y z ⟨l,u⟩)) h
  rw [← eqt] at lower upper gap
  obtain ⟨x,y,z,_,_,_,_,_,_,l,h⟩ := splitGap m hm a b c d e f lower upper (fun i j k _ => gap i j k)
  exact gap x y z ⟨l,h⟩
end OMA.R_OeisA160324_conjecture4_R2
