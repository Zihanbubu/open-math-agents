import OMAStatements.S_oeis_a257474
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a257474_R1
open Finset OMA.S_oeis_a257474
open scoped Classical
noncomputable section

private theorem finiteP (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨u,v⟩ h
  change P n u v at h
  have e := h.2.1
  exact ⟨show u ≤ n by omega,show v ≤ n by omega⟩

private theorem abundant (n : ℕ)
    (many : 3 < ((range (n+1)).filter fun u =>
      (S u ∧ Even u ∧ ((u+1).Prime ∨ (u+2).Prime)) ∧ S (n-u)).card) :
    1 < a n := by
  by_contra! low
  let Q := {t : ℕ × ℕ | P n t.1 t.2}
  obtain ⟨r,hr⟩ := (Set.ncard_le_one_iff_subset_singleton (finiteP n)).mp low
  let U := (range (n+1)).filter fun u =>
      (S u ∧ Even u ∧ ((u+1).Prime ∨ (u+2).Prime)) ∧ S (n-u)
  have sub : U ⊆ {r.1,r.2,n/2} := by
    intro u hu
    obtain ⟨b,⟨su,eu,pu⟩,sv⟩ := mem_filter.mp hu
    have un := mem_range.mp b
    simp only [mem_insert,mem_singleton]
    rcases lt_trichotomy u (n-u) with lt|eq|gt
    · have e : (u,n-u) = r := hr (show (u,n-u) ∈ Q from
        ⟨lt,by change u + (n-u) = n; omega,su,sv,Or.inl eu, by
          change (u+1).Prime ∨ (u+2).Prime ∨ _
          exact pu.elim Or.inl (fun h => Or.inr (Or.inl h))⟩)
      exact Or.inl (congrArg Prod.fst e)
    · exact Or.inr (Or.inr (by omega))
    · have e : (n-u,u) = r := hr (show (n-u,u) ∈ Q from
        ⟨gt,by change n-u+u=n; omega,sv,su,Or.inr eu,Or.inr (Or.inr pu)⟩)
      exact Or.inr (Or.inl (congrArg Prod.snd e))
  have b : ({r.1,r.2,n/2} : Finset ℕ).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  exact many.not_ge ((card_le_card sub).trans b)

def H1 : Prop := ∀ n : ℕ, 0 < n → n < 100000 →
  ∃ u v, P n u v ∧ (n ∈ ({1,2,4,39,44,65,76,82,86,108,110,123,154,175,178,196,205,221,284,308,621,735,4655} : Finset ℕ) ∨
    ∃ w t, P n w t ∧ w ≠ u)

def H2 : Prop := ∀ n : ℕ, 100000 ≤ n →
  let E := (range (n+1)).filter fun u => S u ∧ Even u ∧ ((u+1).Prime ∨ (u+2).Prime)
  64*(n+1) ≤ E.card * ((range (n+1)).filter S).card

def H3 : Prop := ∀ n : ℕ, 100000 ≤ n →
  let E := (range (n+1)).filter fun u => S u ∧ Even u ∧ ((u+1).Prime ∨ (u+2).Prime)
  let c : ℤ := ((range (n+1)).filter S).card
  (-19)*(E.card : ℤ)*c ≤ 20 * ∑ u ∈ E, ((if S (n-u) then (n:ℤ)+1 else 0) - c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257474.main := by
  intro tab mass corr n pos
  by_cases big : 100000 ≤ n
  · let E := (range (n+1)).filter fun u => S u ∧ Even u ∧ ((u+1).Prime ∨ (u+2).Prime)
    let F := E.filter fun u => S (n-u)
    let c : ℤ := ((range (n+1)).filter S).card
    have m : 64*((n:ℤ)+1) ≤ (E.card:ℤ)*c := by
      unfold c
      exact_mod_cast (show 64*(n+1) ≤ E.card * ((range (n+1)).filter S).card from mass n big)
    have b := corr n big
    change -19*(E.card : ℤ)*c ≤ 20 * ∑ u ∈ E, ((if S (n-u) then (n:ℤ)+1 else 0) - c) at b
    rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
    have h : 3 < F.card := by
      by_contra! le
      have l : (F.card:ℤ) ≤ 3 := by exact_mod_cast le
      change -19*(E.card:ℤ)*c ≤ 20*((F.card:ℤ)*((n:ℤ)+1) - E.card*c) at b
      nlinarith [mul_le_mul_of_nonneg_right l (by positivity : (0:ℤ) ≤ n+1)]
    unfold F E at h
    rw [filter_filter] at h
    have t := abundant n h
    exact ⟨fun _ => by omega,fun _ => by omega⟩
  obtain ⟨u,v,ok,alt⟩ := tab n pos (by omega)
  refine ⟨fun _ => (Set.ncard_pos (finiteP n)).mpr ⟨(u,v),ok⟩,fun one => ?_⟩
  rcases alt with a|⟨w,t,p,ne⟩
  · exact a
  have eq : (w,t) = (u,v) := (Set.ncard_le_one_iff (finiteP n)).mp one.le p ok
  exact (ne (congrArg Prod.fst eq)).elim

end
end OMA.R_oeis_a257474_R1
