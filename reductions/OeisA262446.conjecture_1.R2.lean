import FormalConjectures.OEIS.«262446»

/-!
# Separate single residue counts from a two-modulus interaction
Credit: @Zihanbubu
Use moduli n and n+1. The triangular cutoff rules out every nonzero
multiple of their product, with no prime asymptotics.
-/
namespace OMA.R_OeisA262446_conjecture_1_R2
open OeisA262446 Finset

def H1 : Prop :=
  ∀ n : ℕ, 3 < n →
    let P := ((Ico 1 n) ×ˢ (Ico 1 n)).filter fun z => z.1 < z.2
    let W := fun (q : ℕ) (z : ℕ × ℕ) =>
      if q ∣ Nat.dist (b n) (b z.1 + b z.2) then (q : ℤ) else 0
    5 * (P.card : ℤ) ≤ 4 * ∑ z ∈ P, (W n z + W (n+1) z)

def H2 : Prop :=
  ∀ n : ℕ, 3 < n →
    let P := ((Ico 1 n) ×ˢ (Ico 1 n)).filter fun z => z.1 < z.2
    let W := fun (q : ℕ) (z : ℕ × ℕ) =>
      if q ∣ Nat.dist (b n) (b z.1 + b z.2) then (q : ℤ) else 0
    (0 : ℤ) ≤ P.card + 5 * ∑ z ∈ P, (W n z - 1) * (W (n+1) z - 1)

lemma size (k : ℕ) : 2*b k ≤ k*(k+1)+4 := by
  have h : b k ≤ k*(k+1)/2+1+1 := Nat.count_le Nat.Prime
  omega

lemma restore {n k m : ℕ} (hn : 3 < n) (hk : k < n) (hm : m < n)
    (u : n ∣ Nat.dist (b n) (b k+b m))
    (v : n+1 ∣ Nat.dist (b n) (b k+b m)) : b n = b k + b m := by
  have cp : Nat.Coprime n (n+1) := by simp
  have h := cp.mul_dvd_of_dvd_of_dvd u v
  have a : b n < n*(n+1) := by nlinarith [size n]
  have bound : ∀ i < n, 2*b i + n ≤ n^2 + 4 := by
    intro i hi
    nlinarith [size i,show (i+1)*n ≤ n*n from Nat.mul_le_mul_right n hi,
      Nat.mul_le_mul_left n (show i+1 ≤ n by omega),
      Nat.mul_le_mul_left (i+1) (show i+1 ≤ n by omega)]
  have c : b k+b m < n*(n+1) := by nlinarith [bound k hk,bound m hm]
  by_contra ne
  have d : 0 < Nat.dist (b n) (b k+b m) := by unfold Nat.dist; omega
  have := Nat.le_of_dvd d h
  unfold Nat.dist at *
  omega

theorem main : H1 → H2 → type_of% @OeisA262446.conjecture_1 := by
  intro h₁ h₂ n hn
  let P := ((Ico 1 n) ×ˢ (Ico 1 n)).filter fun z => z.1 < z.2
  let W := fun (q : ℕ) (z : ℕ × ℕ) =>
    if q ∣ Nat.dist (b n) (b z.1 + b z.2) then (q : ℤ) else 0
  have lo : 5 * (P.card : ℤ) ≤ 4 * ∑ z ∈ P, (W n z + W (n+1) z) := h₁ n hn
  have bias : (0 : ℤ) ≤ P.card + 5 * ∑ z ∈ P, (W n z - 1) * (W (n+1) z - 1) := h₂ n hn
  have pos : 0 < P.card := card_pos.mpr ⟨(1,2),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,mem_Ico.mpr ⟨by decide,by omega⟩⟩,by decide⟩⟩
  obtain ⟨⟨k,m⟩,hkm,e⟩ : ∃ z ∈ P, b n = b z.1 + b z.2 := by
    by_contra! h
    have eq : (∑ z ∈ P, (W n z + W (n+1) z)) +
        (∑ z ∈ P, (W n z - 1)*(W (n+1) z - 1)) = (P.card : ℤ) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _z ∈ P, (1 : ℤ) := by
          apply sum_congr rfl
          intro z hz
          obtain ⟨a,c⟩ := mem_product.mp (mem_filter.mp hz).1
          unfold W
          split_ifs with u v
          · exact (h z hz (restore hn (mem_Ico.mp a).2 (mem_Ico.mp c).2 u v)).elim
          all_goals ring
        _ = _ := by simp
    omega
  obtain ⟨hh,l⟩ := mem_filter.mp hkm
  obtain ⟨hk,hm⟩ := mem_product.mp hh
  unfold OeisA262446.a
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨k,hk,card_pos.mpr ⟨m,mem_filter.mpr ⟨mem_Ico.mpr ⟨l,(mem_Ico.mp hm).2⟩,e⟩⟩⟩

end OMA.R_OeisA262446_conjecture_1_R2
