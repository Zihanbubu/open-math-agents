import OMAStatements.S_oeis_a188269
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a188269_R1
open Finset OMA.S_oeis_a188269
open scoped Classical
noncomputable section

def H1 : Prop := ∀ n : ℕ, n % 2233 = 0 → ∀ y e : ℕ,
  2 ≤ e → e ≤ 10 → (n^4 + (n+1)^3 + (n+2)^2) ≠ y^e

def H2 : Prop := ∀ K : ℕ, ∃ k > K,
  2^(4*k+1) * (44*k+8) <
    ((Ico (2^(11*k)) (2^(11*k+1))).filter fun n =>
      n % 2233 = 0 ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ (n^4 + (n+1)^3 + (n+2)^2) = p^e).card

private theorem obstruction (q r n : ℕ) (hv : (n^4 + (n+1)^3 + (n+2)^2) % q = 5) (hq : 0 < q)
    (h : ∀ t : Fin q, t.val^r % q ≠ 5) {e : ℕ} (he : r ∣ e) (y : ℕ) :
    (n^4 + (n+1)^3 + (n+2)^2) ≠ y^e := by
  rintro eq
  obtain ⟨j,rfl⟩ := he
  rw [eq,mul_comm r j,pow_mul,Nat.pow_mod] at hv
  exact h ⟨_,Nat.mod_lt (y^j) hq⟩ hv

theorem exponents : H1 := by
  intro n hn y e he hu
  have res (q : ℕ) (hq : 5 < q) (h : n % q = 0) : (n^4 + (n+1)^3 + (n+2)^2) % q = 5 := by
    have ha : Nat.ModEq q n 0 := by simpa [Nat.ModEq] using h
    have hb := ((ha.pow 4).add ((ha.add_right 1).pow 3)).add ((ha.add_right 2).pow 2)
    change (n^4 + (n+1)^3 + (n+2)^2) % q = (5 : ℕ) % q at hb
    rwa [Nat.mod_eq_of_lt hq] at hb
  have v7 := res 7 (by decide) (by omega)
  have v11 := res 11 (by decide) (by omega)
  have v29 := res 29 (by decide) (by omega)
  rcases (show 2 ∣ e ∨ 3 ∣ e ∨ 5 ∣ e ∨ 7 ∣ e by interval_cases e <;> decide) with d|d|d|d
  · exact obstruction 7 2 n v7 (by decide) (by decide +kernel) d y
  · exact obstruction 7 3 n v7 (by decide) (by decide +kernel) d y
  · exact obstruction 11 5 n v11 (by decide) (by decide +kernel) d y
  · exact obstruction 29 7 n v29 (by decide) (by decide +kernel) d y

theorem box (hs : H1) {n p e k : ℕ} (hi : n < 2^(11*k+1))
    (res : n % 2233 = 0) (pr : p.Prime) (pos : 0 < e) (eq : (n^4 + (n+1)^3 + (n+2)^2) = p^e)
    (np : ¬ Nat.Prime ((n^4 + (n+1)^3 + (n+2)^2))) : p < 2^(4*k+1) ∧ e < 44*k+8 := by
  have h1 : e ≠ 1 := by
    intro he
    rw [he,pow_one] at eq
    exact np (eq.symm ▸ pr)
  have h11 : 11 ≤ e := by
    by_contra! h
    exact hs n res p e (by omega) (by omega) eq
  have top : p^e < 2^(44*k+8) := by
    have e2 : 2 ≤ (2:ℕ)^(11*k+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^(11*k) := by positivity
      omega
    have u : n+3 ≤ 2^(11*k+2) := by rw [pow_succ (2 : ℕ) (11*k+1)]; omega
    rw [← eq,show 44*k+8=(11*k+2)*4 by omega,pow_mul]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left u 4)
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  constructor
  · by_contra! big
    have pow := (Nat.pow_le_pow_left big 11).trans (Nat.pow_le_pow_right pr.pos h11)
    rw [← pow_mul] at pow
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 44*k+8 ≤ (4*k+1)*11)).trans pow)
  · by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by decide) big).trans (Nat.pow_le_pow_left pr.two_le _))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188269.main := by
  intro hs many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let F (n : ℕ) := (n^4 + (n+1)^3 + (n+2)^2)
  let I := (Ico (2^(11*k)) (2^(11*k+1))).filter fun n =>
    n % 2233 = 0 ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ F n = p^e
  let E := (range (2^(4*k+1)) ×ˢ range (44*k+8)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have sub : I.image F ⊆ E := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,res,p,e,pr,pos,eq⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : 11*k < n := lt_of_lt_of_le Nat.lt_two_pow_self lo
    have np : ¬ Nat.Prime (F n) := by
      intro h
      have q := none (F n) ⟨h,n,rfl⟩
      have : n ≤ n^4 := Nat.le_self_pow (by decide) _
      unfold F at q
      omega
    obtain ⟨bp,be⟩ := box hs hi res pr pos eq np
    exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr bp,mem_range.mpr be⟩,eq.symm⟩
  have sm : StrictMono F := by
    intro a b h
    unfold F
    gcongr
  have le := card_le_card sub
  rw [card_image_of_injective _ sm.injective] at le
  have size : E.card ≤ 2^(4*k+1) * (44*k+8) := by
    unfold E
    apply le_trans card_image_le
    simp
  exact count.not_ge (le.trans size)

end
end OMA.R_oeis_a188269_R1
