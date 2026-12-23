import OMAStatements.S_oeis_a158013
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a158013_R1
open Finset OMA.S_oeis_a158013
open scoped Classical
noncomputable section

private theorem numerical (k : ℕ) (h : 32 ≤ k) :
    k^2*(33*(2*k+10)) ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have a : k+1 ≤ 5*k/4 := by omega
    have b : 2*(k+1)+10 ≤ 5*(2*k+10)/4 := by omega
    have d : (4*(k+1))^2*(4*(2*(k+1)+10)) ≤ (5*k)^2*(5*(2*k+10)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
    nlinarith [show 0 ≤ k^3 by positivity]

def H1 : Prop := ∀ k : ℕ, 32 ≤ k → ∀ c : ℕ, c ≤ 127 →
  let X := 2^(2*k)
  k^2 * ((Ico X (2*X)).filter fun t =>
    IsPrimePow (300*t+c) ∧ ¬(300*t+c).Prime).card ≤ X

theorem powers : H1 := by
  intro k hk c hc
  let X := 2^(2*k)
  let S := (Ico X (2*X)).filter fun t => IsPrimePow (300*t+c) ∧ ¬(300*t+c).Prime
  let T := range (33*2^k) ×ˢ range (2*k+10)
  have sub : (S.image fun t => 300*t+c) ⊆ T.image (fun a => a.1^a.2) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨b,pw,notp⟩ := mem_filter.mp ht
    obtain ⟨p,e,prime,he,eq⟩ := pw
    have pr := Nat.prime_iff.mpr prime
    have le : 2 ≤ e := by
      by_contra! a
      rw [show e=1 by omega,pow_one] at eq
      exact notp (eq ▸ pr)
    have tmax := (mem_Ico.mp b).2
    have pos : 0 < X := by unfold X; positivity
    have high : p^e < 1024*X := by omega
    refine mem_image.mpr ⟨(p,e),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,eq⟩
    · have a := (Nat.pow_le_pow_right pr.pos le).trans_lt high
      change p < 33*2^k
      have id : X = (2^k)^2 := by unfold X; rw [mul_comm 2 k,pow_mul]
      rw [id] at a
      by_contra! cp
      have u := Nat.pow_le_pow_left cp 2
      nlinarith only [u,a,sq_nonneg (2^k:ℕ)]
    · change e < 2*k+10
      have a := (Nat.pow_le_pow_left pr.two_le e).trans_lt high
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      rw [pow_add,mul_comm]
      exact a
  have b := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective (fun t : ℕ => 300*t+c) by
    intro x y h;dsimp at h;omega)] at b
  have d := b.trans card_image_le
  unfold T at d
  rw [card_product,card_range,card_range] at d
  calc
    k^2*S.card ≤ k^2*(33*2^k*(2*k+10)) := Nat.mul_le_mul_left _ d
    _ = k^2*(33*(2*k+10))*2^k := by ring
    _ ≤ 2^k*2^k := Nat.mul_le_mul_right _ (numerical k hk)
    _ = X := by unfold X;rw [two_mul,pow_add]

private theorem interior (t m : ℕ) (lo : 300*t+113 < m) (hi : m < 300*t+127)
    (p : m.Prime) : m=300*t+119 ∨ m=300*t+121 := by
  have d2 : ¬2 ∣ m := fun h => (Nat.not_prime_of_dvd_of_ne h (by decide) (by omega)) p
  have d3 : ¬3 ∣ m := fun h => (Nat.not_prime_of_dvd_of_ne h (by decide) (by omega)) p
  have d5 : ¬5 ∣ m := fun h => (Nat.not_prime_of_dvd_of_ne h (by decide) (by omega)) p
  let r := m-300*t
  have hr : 114 ≤ r := by omega
  have h' : r ≤ 126 := by omega
  have eq : m=300*t+r := by omega
  interval_cases r <;> omega

def H2 : Prop := ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
  let X := 2^(2*k)
  3*X < k^2*((Ico X (2*X)).filter fun t =>
    IsPrimePow (300*t+113) ∧ IsPrimePow (300*t+127)).card

def H3 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  let X := 2^(2*k)
  k^2*((Ico X (2*X)).filter fun t =>
    (300*t+113).Prime ∧ (300*t+127).Prime ∧
    ((300*t+119).Prime ∨ (300*t+121).Prime)).card ≤ X

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a158013.main := by
  rintro bound mass ⟨K,upper⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨k,le,l⟩ := mass (32+K+n)
  let X := 2^(2*k)
  let U := Ico X (2*X)
  let A := U.filter fun t => IsPrimePow (300*t+113) ∧ IsPrimePow (300*t+127)
  let B := fun c : ℕ => U.filter fun t => IsPrimePow (300*t+c) ∧ ¬(300*t+c).Prime
  let C := U.filter fun t => (300*t+113).Prime ∧ (300*t+127).Prime ∧
    ((300*t+119).Prime ∨ (300*t+121).Prime)
  have l' : 3*X < k^2*A.card := l
  have small (c : ℕ) (hc : c ≤ 127) : k^2*(B c).card ≤ X := bound k (by omega) c hc
  have uc : k^2*C.card ≤ X := upper k (by omega)
  by_contra miss
  have sub : A ⊆ B 113 ∪ B 127 ∪ C := by
    intro t ht
    obtain ⟨b,h1,h2⟩ := mem_filter.mp ht
    rw [mem_union,mem_union]
    by_cases p : (300*t+113).Prime
    · by_cases q : (300*t+127).Prime
      · right
        refine mem_filter.mpr ⟨b,p,q,?_⟩
        by_contra! bad
        have large : n < X := lt_of_le_of_lt (by omega : n ≤ 2*k) (Nat.lt_two_pow_self)
        have tx := (mem_Ico.mp b).1
        apply miss
        refine ⟨3*t+1,?_,by omega⟩
        simp only [Set.mem_ofPred_eq,show 100*(3*t+1)+13=300*t+113 by omega,
          show 100*(3*t+1)+27=300*t+127 by omega]
        refine ⟨p,q,fun m a b h => ?_⟩
        rcases interior t m a b h with rfl|rfl
        · exact bad.1 h
        · exact bad.2 h
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨b,h2,q⟩))
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨b,h1,p⟩))
  have b := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have w := Nat.mul_le_mul_left (k^2) b
  rw [mul_add,mul_add] at w
  have := small 113 (by decide)
  have := small 127 (by decide)
  omega

end
end OMA.R_oeis_a158013_R1
