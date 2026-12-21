import OMAStatements.S_oeis_a396604
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a396604_R1
open Finset OMA.S_oeis_a396604
open scoped Classical
noncomputable section

-- The safe power of two extension idea was recorded by @vavo in note
-- 1704290. The quantitative obstruction here uses a whole cylinder for
-- each omission, with the trailing one accounting for the reserved cell.

/-- A local extension problem on a finite prefix. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 0 < n → a 0 = 1 →
    (∀ i : ℕ, 0 < i → i < n → IsLeast {v : ℕ | Eligible a i v} (a i)) →
    ∃ k : ℕ, Eligible a n (2^k)

/-- Arbitrarily small relative omission along dyadic cutoffs.
This is an aggregate bound and asks for no particular word to occur. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ K : ℕ, 1 ≤ K → ∃ L : ℕ, K ≤ L ∧
      K * ((range (2^L)).filter fun t => t ∉ Set.range a).card < 2^L

lemma offset_eq {a b : ℕ → ℕ} (n : ℕ) (h : ∀ j < n, a j = b j) :
    bitOffset a n = bitOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitOffset,bitOffset,ih (fun j hj => h j (by omega)),h n (by omega)]

lemma same_choices {a b : ℕ → ℕ} (n : ℕ) (h : ∀ j < n, a j = b j) :
    {v : ℕ | Eligible a n v} = {v : ℕ | Eligible b n v} := by
  have old (i : ℕ) : (∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ↔
      ∃ j : ℕ, j < n ∧ OneAt (bitOffset b j) (b j) i := by
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [h j hj,offset_eq j (a := a) (b := b) (fun k hk => h k (by omega))]
  have fresh (v : ℕ) : (∀ j < n, a j ≠ v) ↔ (∀ j < n, b j ≠ v) := by
    apply forall_congr'
    intro j
    exact forall_congr' (fun hj => by rw [h j hj])
  ext v
  simp only [Set.mem_ofPred_eq,Eligible,offset_eq n h,fresh,old]

lemma total (extend : H1) : ∃ a : ℕ → ℕ, a 0 = 1 ∧
    ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n) := by
  let F : (n : ℕ) → ((j : ℕ) → j < n → ℕ) → ℕ := fun n prev =>
    if n = 0 then 1 else sInf {v : ℕ | Eligible (fun j => if hj : j < n then prev j hj else 0) n v}
  let a : ℕ → ℕ := Nat.lt_wfRel.wf.fix F
  have eq (n : ℕ) : a n = F n (fun j _ => a j) := WellFounded.fix_eq _ _ n
  have base : a 0 = 1 := by rw [eq]; rfl
  refine ⟨a,base,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pos
    obtain ⟨k,hk⟩ := extend a n pos base (fun i hi il => ih i il hi)
    have choices := same_choices (a := fun j => if j < n then a j else 0) (b := a)
      n (fun j hj => by simp [hj])
    have val : a n = sInf {v : ℕ | Eligible a n v} := by
      rw [eq n]
      simp only [F,if_neg pos.ne',dite_eq_ite,choices]
    rw [val]
    exact ⟨Nat.sInf_mem ⟨2^k,hk⟩,fun _ h => Nat.sInf_le h⟩

lemma prefix_bits (m q x : ℕ) (hm : 0 < m)
    (low : (2*m+1)*2^q ≤ x) (high : x < (2*m+2)*2^q) :
    m < x ∧ ∀ s i : ℕ, OneAt s m i ∨ i = s + bitLength m → OneAt s x i := by
  have lt : m < x := by
    have := Nat.le_mul_of_pos_right (2*m+1) (Nat.two_pow_pos q)
    omega
  have lo : m*2^(q+1) ≤ x := by
    rw [pow_succ]
    linarith [Nat.two_pow_pos q]
  have hi : x < (m+1)*2^(q+1) := by rw [pow_succ]; linarith
  have div : x / 2^(q+1) = m := Nat.div_eq_of_lt_le lo hi
  have odd : x / 2^q = 2*m+1 := Nat.div_eq_of_lt_le low high
  have logs : x.log2 = m.log2+(q+1) := by
    rw [Nat.log2_eq_iff (by omega : x ≠ 0)]
    constructor
    · rw [pow_add]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le hm.ne')) lo
    · rw [show m.log2+(q+1)+1 = m.log2+1+(q+1) by omega,pow_add]
      exact hi.trans_le (Nat.mul_le_mul_right _ (Nat.lt_log2_self (n := m)))
  have len : bitLength x = bitLength m + (q+1) := by unfold bitLength; omega
  refine ⟨lt,fun s i h => ?_⟩
  rcases h with ⟨k,hk,he,bit⟩|he
  · refine ⟨k,by omega,he,?_⟩
    rw [show bitLength x - 1 - k = (bitLength m - 1 - k)+(q+1) by omega,
      ← Nat.testBit_div_two_pow,div]
    exact bit
  · refine ⟨bitLength m,by omega,he,?_⟩
    rw [show bitLength x-1-bitLength m = 0+q by omega,← Nat.testBit_div_two_pow,odd,
      Nat.testBit_zero]
    simp

lemma forbidden {a : ℕ → ℕ} (seed : a 0 = 1)
    (rule : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (m : ℕ) (hm : 0 < m) (miss : m ∉ Set.range a) (q x : ℕ)
    (low : (2*m+1)*2^q ≤ x) (high : x < (2*m+2)*2^q) : x ∉ Set.range a := by
  rintro ⟨n,rfl⟩
  obtain ⟨lt,sub⟩ := prefix_bits m q _ hm low high
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    omega
  have greedy := rule n hn
  apply lt.not_ge
  apply greedy.2
  have ok : Eligible a n (a n) := greedy.1
  refine ⟨hm,fun j _ h => miss ⟨j,h⟩,?_⟩
  intro i hi j hj
  apply ok.2.2 i _ j _
  · exact hi.imp_right (fun h => Or.inl (sub _ _ h))
  · exact hj.imp_right (fun h => Or.inl (sub _ _ h))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396604.main := by
  intro ext dense
  obtain ⟨a,seed,rule⟩ := total ext
  refine ⟨a,seed,rule,?_⟩
  intro m hm
  by_contra miss
  let d := m.log2 + 2
  have hd : d ≤ 2^d := (Nat.lt_two_pow_self (n := d)).le
  obtain ⟨L,hL,small⟩ := dense a seed rule (2^d) (Nat.two_pow_pos d)
  let q := L-d
  have split : 2^L = 2^d * 2^q := by rw [← pow_add]; congr 1; unfold q; omega
  have top : 2*m+2 ≤ 2^d := by
    have h := Nat.lt_log2_self (n := m)
    unfold d
    rw [show m.log2+2 = (m.log2+1)+1 by omega,pow_succ]
    omega
  have inc : Ico ((2*m+1)*2^q) ((2*m+2)*2^q) ⊆
      (range (2^L)).filter (fun t => t ∉ Set.range a) := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_le ((Nat.mul_le_mul_right _ top).trans_eq split.symm)),
      forbidden seed rule m hm miss q x lo hi⟩
  have card := card_le_card inc
  rw [Nat.card_Ico,show (2*m+2)*2^q = (2*m+1)*2^q + 2^q by ring,
    Nat.add_sub_cancel_left] at card
  exact small.not_ge (split.trans_le (Nat.mul_le_mul_left _ card))

end
end OMA.R_oeis_a396604_R1
