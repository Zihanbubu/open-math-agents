import OMAReductions.R_OeisA83753_conjecture_R1

-- Credit: @Zihanbubu
/-! Root reconstruction from short decimal tags. The first crossing is found
by integer powering and binary search in one residue class. No palindrome
predicate enters this search. The dense fifth powers retain a full check,
whereas for higher degrees we propose a shorter, outer-block obstruction. -/
namespace OMA.R_OeisA83753_conjecture_R1_H3_R2
open OeisA83753

theorem reconstruct (x e B T : ℕ) (hx : 1 < x) (he : 1 ≤ e)
    (hb : 10*x ≤ B*B) (hT : 0 < T) (ht : T*B ≤ 10*x^e) :
    sInf {y : ℕ | y%B = x%B ∧ x^e/T*T ≤ y^e} = x := by
  let S := {y : ℕ | y%B = x%B ∧ x^e/T*T ≤ y^e}
  have mem : x ∈ S := ⟨rfl, Nat.div_mul_le_self _ _⟩
  change sInf S = x
  refine le_antisymm (Nat.sInf_le mem) ?_
  let y := sInf S
  obtain ⟨hm, hy⟩ : y%B = x%B ∧ x^e/T*T ≤ y^e :=
    Nat.sInf_mem (show S.Nonempty from ⟨x, mem⟩)
  change x ≤ y
  by_contra! h
  have hB : 0 < B := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hb; omega)
  have gap : y+B ≤ x := by
    have hq : y/B < x/B := by
      by_contra! hn
      have := Nat.mul_le_mul_left B hn
      have := Nat.mod_add_div x B
      have := Nat.mod_add_div y B
      omega
    have := Nat.mul_le_mul_left B (show y/B+1 ≤ x/B from hq)
    rw [Nat.mul_add, Nat.mul_one] at this
    have := Nat.mod_add_div x B
    have := Nat.mod_add_div y B
    omega
  have exp (z : ℕ) : z^e = z*z^(e-1) := by
    rw [← pow_succ', Nat.sub_add_cancel he]
  have width : T ≤ B*x^(e-1) := by
    apply Nat.le_of_mul_le_mul_right _ hB
    calc
      T*B ≤ 10*x^e := ht
      _ = 10*x*x^(e-1) := by rw [exp x, mul_assoc]
      _ ≤ B*B*x^(e-1) := Nat.mul_le_mul_right _ hb
      _ = B*x^(e-1)*B := by ac_rfl
  have big : y^e + T ≤ x^e := by
    rw [exp x, exp y]
    calc
      _ ≤ y*x^(e-1) + B*x^(e-1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)) width
      _ = (y+B)*x^(e-1) := by rw [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ gap
  have hl := Nat.mod_lt (x^e) hT
  have hr := Nat.div_add_mod (x^e) T
  rw [Nat.mul_comm T] at hr
  omega

def H1 : Prop := ∀ L d a : ℕ, ∀ w : List ℕ, Even L → (a < 10^d ∧ w.length = d ∧ (∀ z ∈ w, z < 10) ∧
    Nat.ofDigits 10 w = (a)^5 % 10^d ∧ d ≤ L) →
  let x := sInf {y : ℕ | y%10^d = a ∧ Nat.ofDigits 10 w.reverse * 10^(L-d) ≤ y^5}
  (1 < x ∧ 11 ∣ x ∧ (Nat.digits 10 (x^5)).length = L ∧
    d = ((Nat.digits 10 x).length+2)/2) → (Nat.digits 10 (x^5)).take (L/2) ≠ (Nat.digits 10 (x^5)).reverse.take (L/2)

def H2 : Prop := ∀ e L d a : ℕ, ∀ w : List ℕ,
  ((e.Prime ∧ 7 ≤ e) ∨ e = 6 ∨ e = 8 ∨ e = 9) →
  Even L → (a < 10^d ∧ w.length = d ∧ (∀ z ∈ w, z < 10) ∧
    Nat.ofDigits 10 w = (a)^e % 10^d ∧ d ≤ L) →
  let x := sInf {y : ℕ | y%10^d = a ∧ Nat.ofDigits 10 w.reverse * 10^(L-d) ≤ y^e}
  (1 < x ∧ 11 ∣ x ∧ (Nat.digits 10 (x^e)).length = L ∧
    d = ((Nat.digits 10 x).length+2)/2) → (Nat.digits 10 (x^e)).take ((2*L+4)/5) ≠ (Nat.digits 10 (x^e)).reverse.take ((2*L+4)/5)

theorem main : H1 → H2 → OMA.R_OeisA83753_conjecture_R1.H3 := by
  intro h1 h2 x e hx h11 he hl pal
  let N := (Nat.digits 10 x).length
  let L := (Nat.digits 10 (x^e)).length
  let d := (N+2)/2
  let w := (Nat.digits 10 (x^e)).take d
  have ep : 1 ≤ e := by rcases he with hp | hc <;> omega
  have hn : 0 < N := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr (by simp; omega)
  have hnl : N ≤ L := by
    by_contra! hn'
    have ltx := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mp hn'
    have hh : x^e < 10^L := (Nat.digits_length_le_iff (by decide) _).mp le_rfl
    have hxx : x ≤ x^e := by simpa using Nat.pow_le_pow_right (show 0 < x by omega) ep
    omega
  have hd : d ≤ L := by unfold d; omega
  have hb : 10*x ≤ 10^d*10^d := by
    have h : x < 10^N := (Nat.digits_length_le_iff (by decide) _).mp le_rfl
    rw [← pow_add]
    exact (Nat.mul_le_mul_left 10 h.le).trans (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have ht : 10^(L-d)*10^d ≤ 10*x^e := by
    rw [← pow_add, Nat.sub_add_cancel hd, ← Nat.sub_add_cancel (show 1 ≤ L by omega), pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.lt_digits_length_iff (by decide) _).mp
      (show L-1 < L by omega))
  have tg : x%10^d < 10^d ∧ w.length = d ∧ (∀ z ∈ w, z < 10) ∧
    Nat.ofDigits 10 w = (x%10^d)^e % 10^d ∧ d ≤ L := by
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_, ?_, hd⟩
    · exact (List.length_take).trans (min_eq_left hd)
    · intro z hz
      exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hz)
    · rw [← Nat.pow_mod, Nat.self_mod_pow_eq_ofDigits_take d _ (by decide : 2 ≤ 10)]
  have rev : Nat.ofDigits 10 w.reverse = x^e / 10^(L-d) := by
    unfold w
    rw [List.reverse_take, Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10)]
    unfold IsDecimalPalindrome at pal
    rw [← pal]
  have hr : sInf {y : ℕ | y%10^d = x%10^d ∧ Nat.ofDigits 10 w.reverse * 10^(L-d) ≤ y^e} = x := by
    rw [rev]
    exact reconstruct x e _ _ hx ep hb (by positivity) ht
  have v : 1 < x ∧ 11 ∣ x ∧ (Nat.digits 10 (x^e)).length = L ∧
    d = ((Nat.digits 10 x).length+2)/2 := ⟨hx,h11,rfl,rfl⟩
  have fail (k : ℕ) : ¬ ((Nat.digits 10 (x^e)).take k ≠ (Nat.digits 10 (x^e)).reverse.take k) := fun h => h (congrArg (List.take k) pal)
  by_cases h5 : e = 5
  · subst e
    have h := h1 L d _ w hl tg
    rw [hr] at h
    exact fail _ (h v)
  have he' : ((e.Prime ∧ 7 ≤ e) ∨ e = 6 ∨ e = 8 ∨ e = 9) := by
    rcases he with hp | hc
    · by_cases h6 : e = 6
      · exact Or.inr (Or.inl h6)
      exact Or.inl ⟨hp.1, by omega⟩
    exact Or.inr hc
  have h := h2 e L d _ w he' hl tg
  rw [hr] at h
  exact fail _ (h v)

end OMA.R_OeisA83753_conjecture_R1_H3_R2
