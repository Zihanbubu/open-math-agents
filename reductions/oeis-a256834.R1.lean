import OMAStatements.S_oeis_a256834
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a256834_R1
open Finset OMA.S_oeis_a256834
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n : ℕ, 648 ≤ n → n%2233 = 13 → ∀ y e : ℕ,
    2 ≤ e → e < 11 → n^2+1296 ≠ y^e

def H2 : Prop := ∀ K : ℕ, ∃ k > K,
  2^(2*k+2)*(22*k+14) < ((Ico (2^(11*k)) (2^(11*k+1))).filter fun n =>
    n%2233 = 13 ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+1296 = p^e).card

theorem gaps : H1 := by
  intro n hn hr y e lo hi eq
  have sq : ∀ z : ℕ, n^2+1296 ≠ z^2 := by
    intro z hz
    by_cases h : z ≤ n
    · have := Nat.pow_le_pow_left h 2
      omega
    · have := Nat.pow_le_pow_left (by omega : n+1 ≤ z) 2
      nlinarith
  have cube : ∀ z : ℕ, n^2+1296 ≠ z^3 := by
    intro z h
    have m := congrArg (· % 7) h
    rw [Nat.add_mod, Nat.pow_mod n, Nat.pow_mod z, show n%7=6 by omega] at m
    have := Nat.mod_lt z (by decide : 0 < 7)
    interval_cases z%7 <;> norm_num at m
  have fifth : ∀ z : ℕ, n^2+1296 ≠ z^5 := by
    intro z h
    have m := congrArg (· % 11) h
    rw [Nat.add_mod, Nat.pow_mod n, Nat.pow_mod z, show n%11=2 by omega] at m
    have := Nat.mod_lt z (by decide : 0 < 11)
    interval_cases z%11 <;> norm_num at m
  have seventh : ∀ z : ℕ, n^2+1296 ≠ z^7 := by
    intro z h
    have m := congrArg (· % 29) h
    rw [Nat.add_mod, Nat.pow_mod n, Nat.pow_mod z, show n%29=13 by omega] at m
    have := Nat.mod_lt z (by decide : 0 < 29)
    interval_cases z%29 <;> norm_num at m
  interval_cases e
  · exact sq y eq
  · exact cube y eq
  · exact sq (y^2) (by rw [← pow_mul y]; exact eq)
  · exact fifth y eq
  · exact sq (y^3) (by rw [← pow_mul y]; exact eq)
  · exact seventh y eq
  · exact sq (y^4) (by rw [← pow_mul y]; exact eq)
  · exact cube (y^3) (by rw [← pow_mul y]; exact eq)
  · exact sq (y^5) (by rw [← pow_mul y]; exact eq)

theorem tailBound {a b d x : ℕ} (ha : a ≤ b*d) (lt : x < 2^a)
    (hp : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ x = p^e) (np : ¬ x.Prime)
    (small : ∀ y e : ℕ, 2 ≤ e → e < d → x ≠ y^e) :
    x ∈ (range (2^b) ×ˢ range a).image (fun z : ℕ × ℕ => z.1 ^ z.2) := by
  obtain ⟨p,e,pr,pos,rfl⟩ := hp
  have one : e ≠ 1 := by
    rintro rfl
    exact np (by simpa using pr)
  have ge : d ≤ e := by
    by_contra! h
    exact small p e (by omega) h rfl
  have bp : p < 2^b := by
    by_contra! big
    have q := (Nat.pow_le_pow_left big d).trans (Nat.pow_le_pow_right pr.pos ge)
    rw [← pow_mul] at q
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide) ha).trans q)
  have be : e < a := by
    by_contra! big
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide) big).trans (Nat.pow_le_pow_left pr.two_le _))
  exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256834.main := by
  intro excl many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many (N+648)
  let I := (Ico (2^(11*k)) (2^(11*k+1))).filter fun n =>
    n%2233 = 13 ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n^2+1296 = p^e
  let f (n : ℕ) := n^2+1296
  let E := (range (2^(2*k+2)) ×ˢ range (22*k+14)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have sub : I.image f ⊆ E := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,hr,hp⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : 11*k < n := lt_of_lt_of_le Nat.lt_two_pow_self lo
    have np : ¬ Nat.Prime (n^2+1296) := by
      intro p
      have := none _ ⟨p,n,rfl⟩
      nlinarith
    have top : n^2+1296 < 2^(22*k+14) := by
      rw [show 22*k+14=(11*k+1)*2+12 by omega, pow_add, pow_mul]
      have l := Nat.pow_le_pow_left hi.le 2
      have u : 0 < n^2 := pow_pos (by omega) _
      linarith
    exact tailBound (d:=11) (by omega) top hp np (excl n (by omega) hr)
  have sm : StrictMono f := fun _ _ h => Nat.add_lt_add_right (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) _
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ sm.injective, card_product,card_range,card_range] at le
  exact count.not_ge le

end
end OMA.R_oeis_a256834_R1
