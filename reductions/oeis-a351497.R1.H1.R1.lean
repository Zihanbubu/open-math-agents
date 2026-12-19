import OMAReductions.R_oeis_a351497_R1
import Mathlib

-- Credit: @Zihanbubu. Greedy construction below adapted from
-- @pat198707 in R1, using the invariant credited there to @aukaukauk.
namespace OMA.R_oeis_a351497_R1_H1_R1
open Finset OMA.S_oeis_a351497
open OMA.R_oeis_a351497_R1 (exists_greedy largest_congr second_congr largest_succ
  largest_mem le_largest second_succ nonempty_choice)
open scoped Classical
noncomputable section

/- Neither hypothesis mentions a target prime. The comparison in H2
   concerns only arithmetic tests on the current pair, not future terms. -/
def H1 : Prop := ∀ c, Valid c → LexLeast c → ∀ b N : ℕ, ∃ k ≥ N,
  Even (second c k) ∧ second c k + 2*b < largest c k

def H2 : Prop := ∀ c, Valid c → LexLeast c → ∀ b : ℕ, ∃ C : ℕ, ∀ n : ℕ,
  ((range n).filter fun k => Even (second c k) ∧ second c k + 2*b < largest c k).card ≤
    C * (1 + ((range n).filter fun k => Even (second c k) ∧ second c k + 2*b < largest c k ∧
      ∀ j ∈ Icc 1 b, Nat.Coprime (second c k + 2*j) (largest c k)).card)

-- The initial construction and lexicographic comparison are from
-- reductions/oeis-a351497.R1.lean. Extract the greedy bound for any
-- lexicographically least valid stream by uniqueness.
lemma greedy (v : ℕ → ℕ) (hv : Valid v) (hl : LexLeast v) :
    ∀ n, 3 ≤ n → ∀ y, 0 < y → (∀ j < n, v j ≠ y) →
    1 < Nat.gcd y (second v n) → Nat.Coprime y (largest v n) → v n ≤ y := by
  obtain ⟨c, hc⟩ := exists_greedy
  have c0 : c 0 = 1 := by rw [hc]; rfl
  have c1 : c 1 = 2 := by rw [hc]; rfl
  have c2 : c 2 = 3 := by rw [hc]; rfl
  have hcn : ∀ n, 3 ≤ n → c n = sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧
      1 < Nat.gcd y (second c n) ∧ Nat.Coprime y (largest c n)} := by
    intro n hn
    rw [hc n, if_neg (by omega)]
  have hspec : ∀ n, 3 ≤ n → 2 ≤ second c n → Nat.Coprime (second c n) (largest c n) →
      0 < c n ∧ (∀ j < n, c j ≠ c n) ∧ 1 < Nat.gcd (c n) (second c n) ∧
        Nat.Coprime (c n) (largest c n) := by
    intro n hn h2 hcop
    have hne := nonempty_choice c n h2 hcop
    rw [hcn n hn]
    exact Nat.sInf_mem hne
  have key : ∀ n, 3 ≤ n → 2 ≤ second c n ∧ Nat.Coprime (second c n) (largest c n) ∧
      (∀ j k, j < k → k < n → c j ≠ c k) ∧ ∀ j < n, 0 < c j := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have l0 : largest c 0 = 0 := by simp [largest]
      have l1 : largest c 1 = 1 := by rw [largest_succ, l0, c0]; rfl
      have l2 : largest c 2 = 2 := by rw [largest_succ, l1, c1]; rfl
      have l3 : largest c 3 = 3 := by rw [largest_succ, l2, c2]; rfl
      have s2 : second c 2 = 1 := by
        rw [second_succ c 1 (by omega) (by intro j hj; interval_cases j; rw [c0, c1]; omega),
          l1, c1]
        rfl
      have s3 : second c 3 = 2 := by
        rw [second_succ c 2 (by omega)
          (by intro j hj; interval_cases j <;> simp [c0, c1, c2]), l2, c2]
        rfl
      refine ⟨by rw [s3], by rw [s3, l3]; decide, ?_, ?_⟩
      · intro j k hjk hk
        interval_cases k <;> interval_cases j <;> simp [c0, c1, c2]
      · intro j hj
        interval_cases j <;> simp [c0, c1, c2]
    | succ n hn ih =>
      obtain ⟨hs2, hcop, hdist, hpos⟩ := ih
      obtain ⟨hp, hfresh, hg, hco⟩ := hspec n hn hs2 hcop
      have hL3 : 3 ≤ largest c n := by
        have := le_largest c (show 2 < n by omega)
        rw [c2] at this
        exact this
      have hcn2 : 2 ≤ c n := by
        have := Nat.gcd_le_left (second c n) hp
        omega
      rw [second_succ c n (by omega) hfresh, largest_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs with h
        · omega
        · exact le_max_of_le_left hs2
      · split_ifs with h
        · rw [max_eq_right h.le]
          exact hco.symm
        · rw [max_eq_left (show c n ≤ largest c n by omega)]
          rcases le_total (second c n) (c n) with h' | h'
          · rw [max_eq_right h']
            exact hco
          · rw [max_eq_left h']
            exact hcop
      · intro j k hjk hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact hdist j k hjk hk
        · subst hk
          exact hfresh j hjk
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hpos j hj
        · subst hj
          exact hp
  have hspec' : ∀ n, 3 ≤ n → 0 < c n ∧ (∀ j < n, c j ≠ c n) ∧
      1 < Nat.gcd (c n) (second c n) ∧ Nat.Coprime (c n) (largest c n) := by
    intro n hn
    obtain ⟨h2, hcop, -, -⟩ := key n hn
    exact hspec n hn h2 hcop
  have hpos : ∀ n, 0 < c n := by
    intro n
    exact (key (n + 3) (by omega)).2.2.2 n (by omega)
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (key (b + 3) (by omega)).2.2.1 a b h (by omega) hab
    · exact (key (a + 3) (by omega)).2.2.1 b a h (by omega) hab.symm
  have hValid : Valid c := by
    refine ⟨c0, c1, c2, hpos, hinj, fun k hk => ?_⟩
    obtain ⟨-, -, h3, h4⟩ := hspec' k hk
    exact ⟨h3, h4⟩
  have hLex : LexLeast c := by
    unfold LexLeast
    intro d hd hex
    obtain ⟨i, hagree, hlt⟩ := hex
    obtain ⟨d0, d1, d2, dpos, dinj, drule⟩ := hd
    by_cases hi : i < 3
    · interval_cases i
      · rw [d0, c0] at hlt; omega
      · rw [d1, c1] at hlt; omega
      · rw [d2, c2] at hlt; omega
    · have hmem : d i ∈ {y : ℕ | 0 < y ∧ (∀ j < i, c j ≠ y) ∧
          1 < Nat.gcd y (second c i) ∧ Nat.Coprime y (largest c i)} := by
        have hs : second d i = second c i := second_congr hagree
        have hl : largest d i = largest c i := largest_congr hagree
        obtain ⟨r1, r2⟩ := drule i (by omega)
        refine ⟨dpos i, fun j hj he => ?_, hs ▸ r1, hl ▸ r2⟩
        have := dinj ((hagree j hj).trans he)
        omega
      have := Nat.sInf_le hmem
      rw [← hcn i (by omega)] at this
      omega
  have eq : c = v := by
    funext i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      exact le_antisymm (le_of_not_gt (fun lt => hLex v hv ⟨i,fun j hj => (ih j hj).symm,lt⟩))
        (le_of_not_gt (fun lt => hl c hValid ⟨i,ih,lt⟩))
  subst v
  intro n hn y hy fresh share cop
  rw [hcn n hn]
  exact Nat.sInf_le ⟨hy,fresh,share,cop⟩

lemma advance {c : ℕ → ℕ} (hc : Valid c) (hl : LexLeast c) (s M k : ℕ)
    (hk : 3 ≤ k) (L : largest c k = M) (S : second c k = s) (ev : Even s)
    (wide : s+2 < M) (cop : Nat.Coprime (s+2) M) :
    ∃ n ≥ k, largest c n = M ∧ second c n = s+2 := by
  have inj := hc.2.2.2.2.1
  by_contra! miss
  have stuck : ∀ n ≥ k, largest c n = M ∧ second c n = s := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨L,S⟩
    | succ n hn ih =>
      obtain ⟨l,u⟩ := ih
      have fresh : ∀ j < n, c j ≠ s+2 := by
        intro j hj eq
        have h : c j ≤ second c n := by
          unfold second
          exact le_sup (f := id) (mem_erase.mpr ⟨by omega,mem_image_of_mem c (mem_range.mpr hj)⟩)
        omega
      have div : 2 ∣ s := even_iff_two_dvd.mp ev
      have d := Nat.dvd_gcd (dvd_add div (dvd_refl 2)) div
      have pos : 0 < Nat.gcd (s+2) s := Nat.gcd_pos_of_pos_left _ (by omega)
      have le := greedy c hc hl n (by omega) (s+2) (by omega) fresh
        (by rw [u]; exact Nat.le_of_dvd pos d) (by rw [l]; exact cop)
      have l' : largest c (n+1) = M := by rw [largest_succ,l,max_eq_left (by omega)]
      have u' : second c (n+1) = max s (c n) := by
        rw [second_succ c n (by omega) (fun j hj e => (ne_of_lt hj) (inj e)),
          if_neg (by omega),u]
      have no := miss (n+1) (by omega) l'
      have gap : c n ≠ s+1 := by
        intro eq
        have h := (hc.2.2.2.2.2 n (by omega)).1
        rw [u,eq] at h
        have co : Nat.Coprime (s+1) s := Nat.coprime_self_add_left.mpr (by simp)
        exact h.ne' co
      exact ⟨l',by omega⟩
  let t := M+k+2
  have sub : (range t).image c ⊆ range (M+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have h := le_largest c (mem_range.mp hj)
    rw [(stuck t (by dsimp [t]; omega)).1] at h
    exact mem_range.mpr (by omega)
  have bad := card_le_card sub
  rw [card_image_of_injective _ inj,card_range,card_range] at bad
  dsimp [t] at bad
  omega

lemma numerous (P : ℕ → Prop) [DecidablePred P] (many : ∀ N, ∃ k ≥ N, P k) :
    ∀ B, ∃ n, B ≤ ((range n).filter P).card := by
  intro B
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨k,hk,hp⟩ := many n
    have strict : (range n).filter P ⊂ (range (k+1)).filter P := by
      refine ⟨filter_subset_filter _ (range_mono (by omega)),?_⟩
      intro sub
      have mem := sub (mem_filter.mpr ⟨mem_range.mpr k.lt_succ_self,hp⟩)
      exact (not_lt_of_ge hk) (mem_range.mp (mem_filter.mp mem).1)
    exact ⟨k+1,lt_of_le_of_lt h (card_lt_card strict)⟩

lemma extract {t : Finset ℕ} {p : ℕ → Prop} {dc : DecidablePred p} {v : ℕ}
    (hv : v ∈ @Finset.filter ℕ p dc t) : p v := by
  let _ : DecidablePred p := dc
  exact (Finset.mem_filter.mp hv).2

theorem main : H1 → H2 → OMA.R_oeis_a351497_R1.H1 := by
  intro ha hb c hc hl p hp K
  obtain ⟨C,hC⟩ := hb c hc hl p
  obtain ⟨n,hn⟩ := numerous _ (ha c hc hl p) (C*(1+(K+3))+1)
  let W := (range n).filter fun k => Even (second c k) ∧ second c k + 2*p < largest c k ∧
      ∀ j ∈ Icc 1 p, Nat.Coprime (second c k + 2*j) (largest c k)
  have card : C*(1+(K+3))+1 ≤ C*(1+W.card) := hn.trans (hC n)
  have out : ¬ W ⊆ range (K+3) := by
    intro sub
    have h := card_le_card sub
    rw [card_range] at h
    exact (Nat.not_succ_le_self _) (card.trans (Nat.mul_le_mul_left C
      (Nat.add_le_add_left h 1)))
  obtain ⟨k,hk,hout⟩ := Finset.not_subset.mp out
  rw [mem_range] at hout
  obtain ⟨ev,gap,clear⟩ := extract hk
  have run : ∀ i ≤ p, ∃ j ≥ k, largest c j = largest c k ∧
      second c j = second c k + 2*i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨k,le_rfl,rfl,by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨j,hj,l,s⟩ := ih (by omega)
      have e : Even (second c k + 2*i) := ev.add (even_two_mul i)
      have co := clear (i+1) (mem_Icc.mpr ⟨by omega,hi⟩)
      rw [Nat.mul_succ,← add_assoc] at co
      obtain ⟨m,hm,a,b⟩ := advance hc hl _ _ j (by omega) l s e (by omega) co
      exact ⟨m,hj.trans hm,a,by omega⟩
  obtain ⟨w,hw⟩ := ev
  obtain ⟨j,hj,_,h⟩ := run (p-w%p) (by omega)
  refine ⟨j,by omega,2*(w/p+1),?_⟩
  have hmod := Nat.mod_add_div w p
  have lt := Nat.mod_lt w hp.pos
  rw [h,hw,show w + w + 2*(p-w%p) = 2*(p*(w/p+1)) by rw [Nat.mul_add p, mul_one]; omega]
  ring

end
end OMA.R_oeis_a351497_R1_H1_R1
