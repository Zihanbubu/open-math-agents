import OMAStatements.S_oeis_a299110
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a299110_R1
open Finset OMA.S_oeis_a299110
open scoped Classical
noncomputable section

def H1 : Prop := ∀ m : ℕ, ∀ c : ℕ, c ∈ ({18677,18679,18691} : Finset ℕ) →
    ∀ y e : ℕ, 2 ≤ e → e < 5 → 27720*m+c ≠ y^e

def H2 : Prop := ∀ K : ℕ, ∃ k > K,
  2^(k+4)*(5*k+17) < ((Ico (2^(5*k)) (2^(5*k+1))).filter fun m =>
    ∀ c : ℕ, (c=18677 ∨ c=18679 ∨ c=18691) →
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ 27720*m+c=p^e).card

theorem gaps : H1 := by
  intro m c hc y e lo hi eq
  simp only [mem_insert,mem_singleton] at hc
  have sq : ∀ z : ℕ, 27720*m+c ≠ z^2 := by
    intro z h
    have a := congrArg (· % 8) h
    have r : (27720*m+c)%8 = 3 ∨ (27720*m+c)%8 = 5 ∨ (27720*m+c)%8 = 7 := by omega
    rw [Nat.pow_mod] at a
    have := Nat.mod_lt z (by decide : 0 < 8)
    interval_cases z%8 <;> norm_num at a <;> omega
  interval_cases e
  · exact sq y eq
  · have a := congrArg (· % 9) eq
    have r : (27720*m+c)%9 = 2 ∨ (27720*m+c)%9 = 4 ∨ (27720*m+c)%9 = 7 := by omega
    rw [Nat.pow_mod] at a
    have := Nat.mod_lt y (by decide : 0 < 9)
    interval_cases y%9 <;> norm_num at a <;> omega
  · exact sq (y^2) (by rw [← pow_mul y]; exact eq)

theorem wheel (m : ℕ) (all : ∀ c : ℕ, c ∈ ({18677,18679,18691} : Finset ℕ) →
    Nat.Prime (27720*m+c)) : hasGaps (27720*m+18691) := by
  refine ⟨by omega,?_⟩
  ext n
  simp only [mem_filter,mem_Icc,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨hl,hu⟩,pr⟩
    have avoid (q : ℕ) (g : q ≠ 1) (l : q < n) (h : n%q = 0) : False := by
      rcases (Nat.dvd_prime pr).mp (Nat.dvd_iff_mod_eq_zero.mpr h) with a|a <;> omega
    have low : 18677 ≤ n-27720*m := by omega
    have high : n-27720*m ≤ 18691 := by omega
    generalize hh : n-27720*m = z at low high
    have heq : n=27720*m+z := by omega
    interval_cases z
    · omega
    · exact (avoid 2 (by decide) (by omega) (by omega)).elim
    · omega
    · exact (avoid 2 (by decide) (by omega) (by omega)).elim
    · exact (avoid 3 (by decide) (by omega) (by omega)).elim
    · exact (avoid 2 (by decide) (by omega) (by omega)).elim
    · exact (avoid 7 (by decide) (by omega) (by omega)).elim
    · exact (avoid 2 (by decide) (by omega) (by omega)).elim
    · exact (avoid 5 (by decide) (by omega) (by omega)).elim
    · exact (avoid 2 (by decide) (by omega) (by omega)).elim
    · exact (avoid 3 (by decide) (by omega) (by omega)).elim
    · exact (avoid 2 (by decide) (by omega) (by omega)).elim
    · exact (avoid 11 (by decide) (by omega) (by omega)).elim
    · exact (avoid 2 (by decide) (by omega) (by omega)).elim
    · omega
  · intro h
    refine ⟨by omega,?_⟩
    have t : n-27720*m ∈ ({18677,18679,18691} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton]
      omega
    have p := all _ t
    rwa [show 27720*m+(n-27720*m) = n by omega] at p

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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a299110.main := by
  intro excl many
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hk,count⟩ := many N
  let I := (Ico (2^(5*k)) (2^(5*k+1))).filter fun m =>
    ∀ c : ℕ, (c=18677 ∨ c=18679 ∨ c=18691) →
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ 27720*m+c=p^e
  let E := (range (2^(k+4)) ×ˢ range (5*k+17)).image fun z : ℕ × ℕ => z.1 ^ z.2
  by_contra! none
  have pick (m : ℕ) (hm : m ∈ I) : ∃ c ∈ ({18677,18679,18691} : Finset ℕ), 27720*m+c ∈ E := by
    obtain ⟨hw,powers⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ico.mp hw
    have gt : 5*k < m := lt_of_lt_of_le Nat.lt_two_pow_self lo
    have bad : ¬ ∀ c : ℕ, c ∈ ({18677,18679,18691} : Finset ℕ) → Nat.Prime (27720*m+c) :=
      fun h => (show N < 27720*m+18691 by omega).not_ge (none _ (wheel m h))
    push Not at bad
    obtain ⟨c,hc,np⟩ := bad
    have top : 27720*m+c < 2^(5*k+17) := by
      rw [show 5*k+17 = 5*k+1+16 by omega,pow_add]
      simp only [mem_insert,mem_singleton] at hc
      omega
    exact ⟨c,hc,tailBound (d:=5) (by omega) top (powers c (by simpa only [mem_insert,mem_singleton] using hc)) np (excl m c hc)⟩
  choose! g hg using pick
  let f := fun m => 27720*m+g m
  have inj : Set.InjOn f I := by
    intro m hm n hn eq
    have a := (hg m hm).1
    have b := (hg n hn).1
    simp only [mem_insert,mem_singleton] at a b
    unfold f at eq
    omega
  have sub : I.image f ⊆ E := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact (hg m hm).2
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn inj,card_product,card_range,card_range] at le
  exact count.not_ge le

end
end OMA.R_oeis_a299110_R1
