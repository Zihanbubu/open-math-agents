import OMAStatements.S_oeis_a246488
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a246488_R1
open Finset OMA.S_oeis_a246488
open scoped Classical
noncomputable section

/-- On arbitrarily large scales many frames have two prime hits in their three slots. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N < k ∧
    let D := 10^k
    let frames := (Ico D (10^(2*k+1))).filter fun p =>
      (∃ d : ℕ, ∃ u : List ℕ, d ≠ 0 ∧ (d::u).length = k ∧
        (∀ z ∈ d::u, z < 10) ∧
        p = Nat.ofDigits 10 ((d::u) ++ (0 :: (d::u).reverse))) ∧
      2 ≤ (if p.Prime then 1 else 0) + (if (p+D).Prime then 1 else 0) +
          (if (p+2*D).Prime then 1 else 0)
    10^k ≤ 5 * (k^2 * frames.card)

/-- An eventual upper bound involving only the endpoints (gap twice the place value). -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N < k →
    let D := 10^k
    let ends := (Ico D (10^(2*k+1))).filter fun p =>
      (Nat.digits 10 p).length = 2*k+1 ∧ IsPalindrome p ∧
      (p / D) % 10 = 0 ∧ p.Prime ∧ (p+2*D).Prime
    10 * (k^2 * ends.card) ≤ 10^k

lemma slot {d k : ℕ} {u : List ℕ} (hd : d ≠ 0) (hk : (d::u).length = k)
    (hv : ∀ z ∈ d::u, z < 10) (c : ℕ) (hc : c < 10) :
    let p := Nat.ofDigits 10 ((d::u) ++ (0 :: (d::u).reverse)) + c * 10^k
    (Nat.digits 10 p).length = 2*k+1 ∧ IsPalindrome p ∧ (p / 10^k) % 10 = c := by
  let w := (d::u) ++ (c :: (d::u).reverse)
  have val : Nat.ofDigits 10 ((d::u) ++ (0 :: (d::u).reverse)) + c * 10^k =
      Nat.ofDigits 10 w := by
    unfold w
    rw [Nat.ofDigits_append,Nat.ofDigits_append,Nat.ofDigits_cons (hd := 0),
      Nat.ofDigits_cons (hd := c),hk]
    ring
  have ok : ∀ z ∈ w, z < 10 := by
    intro z hz
    unfold w at hz
    rw [List.mem_append] at hz
    simp only [List.mem_cons, List.mem_reverse] at hz
    simp only [List.mem_cons] at hv
    rcases hz with h|rfl|h
    · exact hv z h
    · exact hc
    · exact hv z h
  have dig : Nat.digits 10 (Nat.ofDigits 10 w) = w := by
    apply Nat.digits_ofDigits _ (by decide) _ ok
    intro h
    simpa [w] using hd
  dsimp only
  rw [val]
  refine ⟨?_,?_,?_⟩
  · rw [dig]
    simp only [w,List.length_append,List.length_cons,List.length_reverse] at *
    omega
  · unfold IsPalindrome
    rw [dig]
    simp [w]
  · rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) _ ok,← hk]
    have drop : w.drop (d::u).length = c :: (d::u).reverse := by
      unfold w
      rw [List.drop_left]
    rw [drop,Nat.ofDigits_mod_eq_head!]
    exact Nat.mod_eq_of_lt hc

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246488.main := by
  rintro many ⟨N,upper⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨k,hk,low⟩ := many (max N n)
  have high := upper k (by omega)
  let D := 10^k
  let T := 10^(2*k+1)
  let F := (Ico D T).filter fun p =>
    (∃ d : ℕ, ∃ u : List ℕ, d ≠ 0 ∧ (d::u).length = k ∧
      (∀ z ∈ d::u, z < 10) ∧
      p = Nat.ofDigits 10 ((d::u) ++ (0 :: (d::u).reverse))) ∧
    2 ≤ (if p.Prime then 1 else 0) + (if (p+D).Prime then 1 else 0) +
        (if (p+2*D).Prime then 1 else 0)
  let E := (Ico D T).filter fun p =>
    (Nat.digits 10 p).length = 2*k+1 ∧ IsPalindrome p ∧
    (p / D) % 10 = 0 ∧ p.Prime ∧ (p+2*D).Prime
  let L := (Ico D (T+D)).filter IsGridgemanLower
  change D ≤ 5 * (k^2 * F.card) at low
  change 10 * (k^2 * E.card) ≤ D at high
  have cover : F ⊆ E ∪ (L ∪ L.image (fun q => q-D)) := by
    intro p hp
    obtain ⟨hp',⟨d,u,hd,hu,hv,heq⟩,hits⟩ := mem_filter.mp hp
    obtain ⟨pl,pr⟩ := mem_Ico.mp hp'
    have z := slot hd hu hv 0 (by decide)
    have o := slot hd hu hv 1 (by decide)
    simp only [← heq,zero_mul,one_mul,add_zero] at z o
    rw [mem_union,mem_union]
    by_cases h : p.Prime ∧ (p+2*D).Prime
    · exact Or.inl (mem_filter.mpr ⟨hp',z.1,z.2.1,z.2.2,h⟩)
    right
    have middle : (p+D).Prime := by
      by_contra nb
      by_cases a : p.Prime
      · have b : ¬ (p+2*D).Prime := fun t => h ⟨a,t⟩
        simp [nb,b,a] at hits
      · simp [a,nb] at hits
        split at hits <;> omega
    by_cases a : p.Prime
    · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨pl,by omega⟩,
        k,z.1,z.2.1,z.2.2.trans_lt (by decide),a,middle⟩)
    have b : (p+2*D).Prime := by
      by_contra nb
      simp [a,middle,nb] at hits
    right
    refine mem_image.mpr ⟨p+D,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
      k,o.1,o.2.1,o.2.2.trans_lt (by decide),middle,?_⟩,by omega⟩
    change (p+D+D).Prime
    rwa [show p+D+D = p+2*D by omega]
  have size : F.card ≤ E.card + 2*L.card := by
    have h := (card_le_card cover).trans (card_union_le _ _)
    have j := card_union_le L (L.image (fun q => q-D))
    have m : (L.image (fun q => q-D)).card ≤ L.card := card_image_le
    omega
  have supply : D ≤ 20 * (k^2 * L.card) := by
    have h := Nat.mul_le_mul_left (k^2) size
    nlinarith only [low,high,h]
  have pos : 0 < D := pow_pos (by decide) _
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < L.card from by
    by_contra! h
    rw [show L.card = 0 by omega] at supply
    simp at supply
    omega)
  obtain ⟨rangeP,ok⟩ := mem_filter.mp hp
  have lt : k < D := Nat.lt_pow_self (by decide)
  exact ⟨p,ok,lt_of_lt_of_le (by omega) (mem_Ico.mp rangeP).1⟩

end
end OMA.R_oeis_a246488_R1
