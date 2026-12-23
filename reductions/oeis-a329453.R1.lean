import OMAStatements.S_oeis_a329453
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a329453_R1
open Finset OMA.S_oeis_a329453
open scoped Classical
noncomputable section

/-- Only windows losing at least one prime pair require a prime-producing extension. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (n : ℕ), Set.InjOn f (Set.Icc n (n+4)) → primePairs f n = 2 →
    (∃ j : Fin 5, 0 < j.val ∧ Nat.Prime (f n + f (n+j.val))) →
    ∀ B : ℕ, ∃ x > B, primePairs (Function.update f (n+5) x) (n+1) = 2

/-- Recurrence of local one-window tests, with no requirement that m is fresh
or chosen, or that a continuation is specified. -/
def H2 : Prop :=
  ∀ m B : ℕ, ∃ n ≥ B, primePairs (Function.update a (n+5) m) (n+1) = 2

lemma same (f g : ℕ → ℕ) (k : ℕ) (h : ∀ i, k ≤ i → i ≤ k+4 → f i = g i) :
    primePairs f k = primePairs g k := by
  unfold primePairs
  congr 1
  apply filter_congr
  intro p _
  rw [h (k+p.1) (by omega) (by omega), h (k+p.2) (by omega) (by omega)]

lemma quiet (B : ℕ) : ∃ x > B, ∀ y ≤ B, ¬ Nat.Prime (y+x) := by
  let t := Nat.factorial (B+2)
  have ht : B+2 ≤ t := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega) le_rfl)
  refine ⟨t*(t+2), by nlinarith, ?_⟩
  intro y hy
  rcases Nat.eq_zero_or_pos y with hz|hp
  · subst y
    rw [zero_add]
    exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right t _) (by omega) (by nlinarith)
  by_cases ho : y=1
  · rw [ho,show 1+t*(t+2) = (t+1)*(t+1) by ring]
    exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right (t+1) _) (by omega) (by nlinarith)
  have hd : y ∣ t := Nat.dvd_factorial hp (by omega)
  exact Nat.not_prime_of_dvd_of_lt
    (dvd_add (dvd_refl y) (dvd_mul_of_dvd_left hd _)) (by omega) (by nlinarith)

lemma nextWindow (h : H1) (f : ℕ → ℕ) (n B : ℕ)
    (hi : Set.InjOn f (Set.Icc n (n+4))) (hp : primePairs f n = 2)
    (hb : ∀ j : Fin 5, f (n+j) ≤ B) :
    ∃ x > B, primePairs (Function.update f (n+5) x) (n+1) = 2 := by
  by_cases loses : ∃ j : Fin 5, 0 < j.val ∧ Nat.Prime (f n + f (n+j.val))
  · exact h f n hi hp loses B
  obtain ⟨x,hx,hq⟩ := quiet B
  refine ⟨x,hx,?_⟩
  rw [← hp]
  unfold primePairs
  let e := Equiv.addRight (1 : Fin 5)
  have rot (i : Fin 5) : (e i).val = (i.val+1)%5 := Fin.val_add i 1
  have atOld (i : Fin 5) (lt : i.val < 4) :
      Function.update f (n+5) x (n+1+i) = f (n+(e i).val) := by
    rw [Function.update_of_ne (by omega),rot]
    congr 1
    omega
  apply card_equiv (Equiv.prodCongr e e)
  rintro ⟨i,j⟩
  simp only [mem_filter,mem_univ,true_and,Equiv.prodCongr_apply,Prod.map,Fin.lt_def]
  constructor
  · rintro ⟨lt,pr⟩
    have hlt : i.val < 4 := by omega
    rw [atOld i hlt] at pr
    by_cases h4 : j.val < 4
    · rw [atOld j h4] at pr
      exact ⟨by rw [rot,rot]; omega,pr⟩
    · rw [show n+1+j.val=n+5 by omega,Function.update_self] at pr
      exact (hq _ (hb (e i)) pr).elim
  · rintro ⟨lt,pr⟩
    have h0 : (e i).val ≠ 0 := by
      intro z
      rw [z,Nat.add_zero] at pr
      exact loses ⟨e j, by omega,pr⟩
    have h4 : j.val < 4 := by rw [rot,rot] at lt; omega
    have hlt : i.val < j.val := by rw [rot] at h0; rw [rot,rot] at lt; omega
    rw [atOld i (by omega),atOld j h4]
    exact ⟨hlt,pr⟩

lemma extend (h : H1) (m : ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f (Set.Iio (m+5)))
    (hw : ∀ j ≤ m, primePairs f j = 2) :
    ∃ g, Good g ∧ ∀ i < m+5, g i = f i := by
  let S := {p : ℕ × (ℕ → ℕ) // Set.InjOn p.2 (Set.Iio (p.1+5)) ∧
      ∀ j ≤ p.1, primePairs p.2 j = 2}
  have step : ∀ p : S, ∃ q : S, q.val.1 = p.val.1+1 ∧
      ∀ i < p.val.1+5, q.val.2 i = p.val.2 i := by
    rintro ⟨⟨n,w⟩,hi,hp⟩
    let B := (range (n+5)).sup w
    have hb (i) (lt : i < n+5) : w i ≤ B := le_sup (f := w) (mem_range.mpr lt)
    obtain ⟨x,hx,he⟩ := nextWindow h w n B
      (hi.mono (by intro i h'; simp at h' ⊢; omega)) (hp n le_rfl)
      (fun i => hb _ (by omega))
    let u := Function.update w (n+5) x
    have hu (i) (lt : i < n+5) : u i = w i := Function.update_of_ne (by omega) _ _
    have hj : Set.InjOn u (Set.Iio (n+1+5)) := by
      intro i h₁ j h₂ eq
      simp only [Set.mem_Iio] at h₁ h₂
      have fresh (k) (lt : k < n+5) : u k < u (n+5) := by
        rw [hu _ lt]
        simpa [u] using (hb k lt).trans_lt hx
      by_cases i' : i < n+5
      · by_cases j' : j < n+5
        · rw [hu i i',hu j j'] at eq
          exact hi i' j' eq
        · rw [show j=n+5 by omega] at eq
          exact ((fresh i i').ne eq).elim
      · by_cases j' : j < n+5
        · rw [show i=n+5 by omega] at eq
          exact ((fresh j j').ne eq.symm).elim
        · omega
    have hj' : ∀ j ≤ n+1, primePairs u j = 2 := by
      intro j hjj
      rcases lt_or_eq_of_le hjj with hh|rfl
      · exact (same u w j (fun i _ lt => hu i (by omega))).trans (hp _ (by omega))
      · exact he
    exact ⟨⟨(n+1,u),hj,hj'⟩,rfl,hu⟩
  choose T hT ht using step
  let s := fun k : ℕ => (T^[k] (⟨(m,f),hf,hw⟩ : S))
  have ss (k : ℕ) : s (k+1) = T (s k) := Function.iterate_succ_apply' _ _ _
  have length (k : ℕ) : (s k).val.1 = m+k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ss,hT,ih]; omega
  have stable (k j i : ℕ) (le : k ≤ j) (lt : i < m+k+5) :
      (s j).val.2 i = (s k).val.2 i := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j hle ih => rw [ss,ht _ i (by rw [length]; omega),ih]
  let g := fun i => (s i).val.2 i
  have hg (k i) (lt : i < m+k+5) : g i = (s k).val.2 i := by
    rcases le_total k i with hki|hik
    · exact stable k i i hki lt
    · exact (stable i k i hik (by omega)).symm
  refine ⟨g,⟨?_,?_⟩,fun i lt => hg 0 i lt⟩
  · intro i j eq
    rw [hg (i+j) i (by omega),hg (i+j) j (by omega)] at eq
    exact (s (i+j)).property.1 (by rw [Set.mem_Iio,length]; omega)
      (by rw [Set.mem_Iio,length]; omega) eq
  · intro n
    rw [same g (s n).val.2 n (by intro i _ lt; exact hg _ i (by omega))]
    exact (s n).property.2 n (by rw [length]; omega)

lemma seed (h : H1) : ∃ f, Good f := by
  let w := fun i : ℕ => [0,1,2,8,14].getD i 0
  have hi : Set.InjOn w (Set.Iio 5) := by
    have inj : Function.Injective (fun i : Fin 5 => w i) := by
      rw [Function.Injective]
      decide
    intro i hi j hj eq
    exact congrArg Fin.val (inj (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) eq)
  have hw : primePairs w 0 = 2 := by decide
  obtain ⟨g,hg,_⟩ := extend h 0 w hi (by intro i hu; rw [show i=0 by omega]; exact hw)
  exact ⟨g,hg⟩

lemma len (k : ℕ) : (terms k).length = k := by
  induction k <;> simp [terms, *]

lemma entry (k i : ℕ) (lt : i < k) : (terms k).getD i 0 = a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hi : i < k
    · rw [terms,List.getD_append _ _ _ _ (by rw [len]; exact hi),ih hi]
    · rw [show i=k by omega]; rfl

lemma greedy (h : H1) (k : ℕ) :
    IsLeast {v | ∃ f, Good f ∧ (∀ i < k, f i = a i) ∧ f k = v} (a k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have existsPref : ∃ f, Good f ∧ ∀ i < k, f i = a i := by
      cases k with
      | zero =>
        obtain ⟨f,hf⟩ := seed h
        exact ⟨f,hf,by simp⟩
      | succ k =>
        obtain ⟨f,hf,he,hk⟩ := (ih k (by omega)).1
        exact ⟨f,hf,fun i hi => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
          · exact he i lt
          · exact hk⟩
    obtain ⟨f,hf,hp⟩ := existsPref
    let S := {v | ∃ g, Good g ∧ (∀ i < k, g i = a i) ∧ g k = v}
    have ex : S.Nonempty := ⟨f k,f,hf,hp,rfl⟩
    have eq : a k = sInf S := by
      have he : {v | ∃ g, Good g ∧ (∀ i < k, g i = (terms k).getD i 0) ∧ g k = v} = S := by
        ext v
        simp only [S,Set.mem_ofPred_eq]
        exact Iff.intro (by
          rintro ⟨g,hg,hh,hy⟩
          exact ⟨g,hg,fun i hi => (hh i hi).trans (entry k i hi),hy⟩)
          (by
          rintro ⟨g,hg,hh,hy⟩
          exact ⟨g,hg,fun i hi => (hh i hi).trans (entry k i hi).symm,hy⟩)
      unfold a
      rw [terms,he,List.getD_eq_getElem _ _ (by simp [len])]
      simp [List.getElem_append_right (by simp [len] : (terms k).length ≤ k),len]
    rw [eq]
    exact ⟨Nat.sInf_mem ex,fun _ hv => Nat.sInf_le hv⟩

lemma valid (h : H1) : Good a := by
  constructor
  · intro i j he
    obtain ⟨f,hf,hp,_⟩ := (greedy h (i+j+1)).1
    exact hf.1 ((hp i (by omega)).trans (he.trans (hp j (by omega)).symm))
  · intro n
    obtain ⟨f,hf,hp,_⟩ := (greedy h (n+5)).1
    exact (same f a n (by intro i _ hi; exact hp i (by omega))).symm.trans (hf.2 n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329453.main := by
  intro h t
  have ha := valid h
  refine ⟨ha.1,?_⟩
  intro m
  by_contra miss
  have hm (i) : a i ≠ m := fun e => miss ⟨i,e⟩
  obtain ⟨B,hB⟩ := ((Set.finite_Iic m).preimage ha.1.injOn).bddAbove
  obtain ⟨n,hn,ht⟩ := t m B
  let u := Function.update a (n+5) m
  have hu (i) (hi : i < n+5) : u i = a i := Function.update_of_ne (by omega) _ _
  have hx : u (n+5) = m := Function.update_self _ _ _
  have inj : Function.Injective u := by
    intro i j e
    by_cases hi : i=n+5
    · subst i
      by_contra ne
      rw [hx,show u j = a j from Function.update_of_ne (Ne.symm ne) _ _] at e
      exact hm _ e.symm
    · rw [show u i = a i from Function.update_of_ne hi _ _] at e
      by_cases hj : j=n+5
      · rw [hj,hx] at e
        exact (hm _ e).elim
      · rw [show u j = a j from Function.update_of_ne hj _ _] at e
        exact ha.1 e
  have hw : ∀ j ≤ n+1, primePairs u j = 2 := by
    intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · exact (same u a j (by intro i _ hi; exact hu _ (by omega))).trans (ha.2 _)
    · exact ht
  obtain ⟨f,hf,eq⟩ := extend h (n+1) u inj.injOn hw
  have le : a (n+5) ≤ m := (greedy h (n+5)).2
    (show m ∈ {v | ∃ g, Good g ∧ (∀ i < n+5, g i = a i) ∧ g (n+5) = v} from
      ⟨f,hf,fun i hi => (eq i (by omega)).trans (hu i hi),(eq _ (by omega)).trans hx⟩)
  have : n+5 ≤ B := hB (show n+5 ∈ a ⁻¹' Set.Iic m from le)
  omega

end
end OMA.R_oeis_a329453_R1
