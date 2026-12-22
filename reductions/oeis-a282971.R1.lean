import OMAStatements.S_oeis_a282971
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a282971_R1
open Finset OMA.S_oeis_a282971
open scoped Classical
noncomputable section

-- The necessary binary obstruction was noted on the board in #439789
-- and #544679. The translate by 13 below also proves sufficiency.
def H1 : Prop :=
  ∀ n : ℕ, 16 < n → n % 4 = 2 →
    ∃ p q : ℕ, p.Prime ∧ p % 4 = 1 ∧ q.Prime ∧ q % 4 = 1 ∧
      (n = p+q ∨ n = p+q+4)

def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ x y : ℕ, p = x^2 + y^2

lemma fermat : H2 := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  exact ⟨x,y,e.symm⟩

lemma oddResidue (p : ℕ) (hp : IsSumTwoSqPrime p) (hne : p ≠ 2) : p % 4 = 1 := by
  obtain ⟨prime,x,y,h⟩ := hp
  have sq (t : ℕ) : t^2 % 4 = 0 ∨ t^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : t%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases t%4 <;> decide
  have := prime.eq_two_or_odd.resolve_left hne
  have he : p%4 = (x^2%4+y^2%4)%4 := by rw [h,Nat.add_mod]
  have sx := sq x
  have sy := sq y
  omega

lemma necessary (n : ℕ) (hn : 16 < n) (rm : n%4 = 2)
    (r : ℕ) (b : Fin r → ℕ) (hr : r ≤ 4)
    (hb : ∀ i, IsSumTwoSqPrime (b i)) (sum : ∑ i, b i = n) :
    ∃ p q : ℕ, p.Prime ∧ p % 4 = 1 ∧ q.Prime ∧ q % 4 = 1 ∧
      (n = p+q ∨ n = p+q+4) := by
  let T := univ.filter (fun i => b i = 2)
  let U := univ.filter (fun i => b i ≠ 2)
  have size : T.card + U.card = r := by
    simpa using @Finset.card_filter_add_card_filter_not (Fin r) univ (fun i => b i = 2) _ _
  have parts : ∑ i ∈ T, b i + ∑ i ∈ U, b i = n :=
    (sum_filter_add_sum_filter_not univ (fun i => b i = 2) b).trans sum
  have hT : ∑ i ∈ T, b i = T.card * 2 := by
    calc
      _ = ∑ _i ∈ T, (2 : ℕ) := sum_congr rfl fun _ h => (mem_filter.mp h).2
      _ = _ := by simp
  rw [hT] at parts
  have odd (i) (h : i ∈ U) : b i % 4 = 1 :=
    oddResidue _ (hb i) (mem_filter.mp h).2
  have hU : (∑ i ∈ U, b i) % 4 = U.card % 4 := by
    rw [sum_nat_mod]
    have he : (∑ i ∈ U, b i % 4) = ∑ _i ∈ U, (1:ℕ) :=
      sum_congr rfl odd
    rw [he]; simp
  have nz : U.card ≠ 0 := by
    intro h
    have := card_eq_zero.mp h
    rw [this,sum_empty] at parts
    omega
  have mod : (T.card*2%4 + U.card%4)%4 = 2 := by
    rw [← hU,← Nat.add_mod,parts,rm]
  have two : U.card = 2 := by omega
  obtain ⟨i,j,ne,ij⟩ := card_eq_two.mp two
  have ui : i ∈ U := by rw [ij]; simp
  have uj : j ∈ U := by rw [ij]; simp
  rw [ij,sum_pair ne] at parts
  exact ⟨b i,b j,(hb i).1,odd i ui,(hb j).1,odd j uj,by omega⟩

lemma binary (h : H1) (g : H2) (n : ℕ) (hn : 10 ≤ n) (rm : n%4 = 2) :
    ∃ p q : ℕ, IsSumTwoSqPrime p ∧ IsSumTwoSqPrime q ∧
      (n = p+q ∨ n = p+q+4) := by
  by_cases hi : 16 < n
  · obtain ⟨p,q,hp,mp,hq,mq,h⟩ := h n hi rm
    exact ⟨p,q,⟨hp,g p hp mp⟩,⟨hq,g q hq mq⟩,h⟩
  have five : IsSumTwoSqPrime 5 := ⟨by decide,1,2,rfl⟩
  exact ⟨5,5,five,five,by omega⟩

lemma three (h : H1) (g : H2) (n : ℕ) (hn : 15 ≤ n) (rm : n%4 = 3) :
    ∃ r : ℕ, ∃ b : Fin r → ℕ, r ≤ 3 ∧ (∀ i, IsSumTwoSqPrime (b i)) ∧ ∑ i, b i = n := by
  have five : IsSumTwoSqPrime 5 := ⟨by decide,1,2,rfl⟩
  have sev : IsSumTwoSqPrime 17 := ⟨by decide,1,4,rfl⟩
  by_cases small : n < 23
  · rcases (show n = 15 ∨ n = 19 by omega) with rfl | rfl
    · exact ⟨3,fun _ => 5,by decide,fun _ => five,by decide⟩
    have two : IsSumTwoSqPrime 2 := ⟨by decide,1,1,rfl⟩
    exact ⟨2,![2,17],by decide,by intro i; fin_cases i <;> assumption,by decide⟩
  obtain ⟨p,q,hp,hq,eq⟩ := binary h g (n-13) (by omega) (by omega)
  have pick : ∃ t, IsSumTwoSqPrime t ∧ n = p+q+t := by
    rcases eq with e|e
    · exact ⟨13,⟨by decide,2,3,rfl⟩,by omega⟩
    · exact ⟨17,sev,by omega⟩
  obtain ⟨t,ht,et⟩ := pick
  exact ⟨3,![p,q,t],by decide,by intro i; fin_cases i <;> assumption,
    by rw [Fin.sum_univ_three]; exact et.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282971.main := by
  intro h g n hn
  have two : IsSumTwoSqPrime 2 := ⟨by decide,1,1,rfl⟩
  by_cases r2 : n%4 = 2
  · obtain ⟨p,q,hp,hq,e|e⟩ := binary h g n (by omega) r2
    · exact ⟨2,![p,q],by decide,by intro i; fin_cases i <;> assumption,
        by rw [Fin.sum_univ_two]; exact e.symm⟩
    · refine ⟨4,![p,q,2,2],le_rfl,by intro i; fin_cases i <;> assumption,?_⟩
      rw [Fin.sum_univ_four]
      change p+q+2+2 = n
      omega
  by_cases r3 : n%4 = 3
  · obtain ⟨r,b,hr,hb,s⟩ := three h g n (by omega) r3
    exact ⟨r,b,by omega,hb,s⟩
  have extra : ∃ d, IsSumTwoSqPrime d ∧ 15 ≤ n-d ∧ (n-d)%4 = 3 := by
    by_cases zero : n%4 = 0
    · exact ⟨5,⟨by decide,1,2,rfl⟩,by omega,by omega⟩
    · exact ⟨2,two,by omega,by omega⟩
  obtain ⟨d,hd,size,mod⟩ := extra
  obtain ⟨r,b,hr,hb,s⟩ := three h g (n-d) size mod
  refine ⟨r+1,Fin.cons d b,by omega,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hd
    | succ j => simpa using hb j
  rw [Fin.sum_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,s]
  omega

end
end OMA.R_oeis_a282971_R1
