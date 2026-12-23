import OMAStatements.S_oeis_a329569
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a329569_R1
open Finset OMA.S_oeis_a329569
open scoped Classical
noncomputable section

-- A one-sided recurrence assertion. No compatibility with a future
-- neighbour is required here.
def H1 : Prop :=
  ∀ s, IsLexEarliest s → ∀ m B : ℕ, ∃ k > B,
    m % 30 = s k % 30 ∧
    ∀ i < k, k ≤ i+5 → ((s i + m).Prime ↔ (s i + s k).Prime)

-- A finite pattern transfer, independent of lexicographic order.
-- The modulus includes all primes up to the number of shifts.
def H2 : Prop :=
  ∀ (S : Finset ℕ) (u v : ℕ → ℕ) (x : ℕ), S.card ≤ 5 → 5 < x →
    Set.InjOn v ↑S → (∀ i ∈ S, v i % 30 = u i % 30) →
    ∀ B : ℕ, ∃ y > B, y % 30 = x % 30 ∧
      ∀ i ∈ S, ((v i + y).Prime ↔ (u i + x).Prime)

lemma solveRec (F : ∀ n : ℕ, (∀ i : ℕ, i < n → ℕ) → ℕ) :
    ∃ t : ℕ → ℕ, ∀ n, t n = F n (fun i _ => t i) := by
  exact ⟨Nat.lt_wfRel.wf.fix (C:=fun _ => ℕ) F,
    fun n => WellFounded.fix_eq (C:=fun _ => ℕ) Nat.lt_wfRel.wf F n⟩

lemma keep (s t : ℕ → ℕ) (h : ∀ i j : ℕ, i < j → j ≤ i+5 →
    ((t i + t j).Prime ↔ (s i + s j).Prime)) (n : ℕ) :
    primeSums t n = primeSums s n := by
  unfold primeSums
  congr 1
  apply filter_congr
  intro p hp
  obtain ⟨i,j⟩ := p
  simp only [mem_product,mem_range] at hp
  dsimp
  exact and_congr_right fun hij => h _ _ (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329569.main := by
  intro recurs lift s hs
  have inj := hs.1.1
  refine ⟨inj,?_⟩
  intro m
  by_contra miss
  have fin : (s ⁻¹' Set.Iic (m+5)).Finite :=
    (Set.finite_Iic _).preimage inj.injOn
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨k,hk,cong,hit⟩ := recurs s hs m B
  have big (j : ℕ) (hj : k ≤ j) : m+5 < s j := by
    by_contra! e
    have : j ≤ B := hB e
    omega
  obtain ⟨t,ht⟩ := solveRec (fun n f =>
    if n < k then s n else if n = k then m else
    sInf {y : ℕ | y % 30 = s n % 30 ∧
      ∀ i, ∀ hi : i < n, f i hi ≠ y ∧
        (n ≤ i+5 → ((f i hi + y).Prime ↔ (s i + s n).Prime))})
  have early (n) (hn : n < k) : t n = s n := by rw [ht n, if_pos hn]
  have atK : t k = m := by rw [ht k, if_neg (lt_irrefl _), if_pos rfl]
  have good (n : ℕ) : t n % 30 = s n % 30 ∧
      ∀ i < n, t i ≠ t n ∧ (n ≤ i+5 → ((t i + t n).Prime ↔ (s i + s n).Prime)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_trichotomy n k with hn|hn|hn
      · rw [early n hn]
        refine ⟨rfl,fun i hi => ?_⟩
        rw [early i (by omega)]
        exact ⟨inj.ne hi.ne,fun _ => Iff.rfl⟩
      · subst n
        rw [atK]
        refine ⟨cong,fun i hi => ?_⟩
        rw [early i hi]
        exact ⟨fun e => miss ⟨i,e⟩,hit i hi⟩
      · let S := Ico (n-5) n
        have it : Set.InjOn t ↑S := by
          intro i hi j hj e
          have li := (mem_Ico.mp hi).2
          have lj := (mem_Ico.mp hj).2
          rcases lt_trichotomy i j with l|l|l
          · exact False.elim (((ih j lj).2 i l).1 e)
          · exact l
          exact False.elim (((ih i li).2 j l).1 e.symm)
        have size : S.card ≤ 5 := by unfold S; rw [Nat.card_Ico]; omega
        obtain ⟨y,hy,modu,matchP⟩ := lift S s t (s n) size (by have := big n hn.le; omega)
          it (fun i h => (ih i (mem_Ico.mp h).2).1) ((range n).sup t)
        rw [ht n,if_neg (by omega),if_neg hn.ne']
        let D := {z : ℕ | z % 30 = s n % 30 ∧ ∀ i < n, t i ≠ z ∧
          (n ≤ i+5 → ((t i + z).Prime ↔ (s i + s n).Prime))}
        have goodY : y ∈ D := by
          refine ⟨modu,fun i hi => ⟨?_,fun d => matchP i (mem_Ico.mpr ⟨by omega,hi⟩)⟩⟩
          exact (lt_of_le_of_lt (le_sup (f:=t) (mem_range.mpr hi)) hy).ne
        exact Nat.sInf_mem (show D.Nonempty from ⟨y,goodY⟩)
  apply hs.2 t _ ⟨k,early,by rw [atK]; have := big k le_rfl; omega⟩
  refine ⟨?_,fun n => (keep s t (fun i j l => ((good j).2 i l).2) n).trans (hs.1.2 n)⟩
  intro i j he
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (((good j).2 i l).1 he)
  · exact l
  exact False.elim (((good i).2 j l).1 he.symm)

end
end OMA.R_oeis_a329569_R1
