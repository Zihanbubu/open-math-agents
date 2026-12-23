import OMAStatements.S_oeis_a202998
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a202998_R1
open Finset OMA.S_oeis_a202998
open scoped Classical
noncomputable section

private theorem bound {n m : ℕ} (lt : n < m) (pr : m.Prime) (ne : m ≠ 2) :
    nextOddPrime n ≤ m := by
  unfold nextOddPrime
  exact Nat.find_min' _ ⟨lt,pr,ne⟩

def H1 : Prop := ∀ n ∈ Icc 1 32, ∃ m ∈ Icc (n+1) 37, m.Prime ∧ m ≠ 2 ∧
  ∀ k ∈ Icc 2 ((m^2-1)/n), ∃ p ∈ Icc ((k-1)*n) (k*n), p.Prime

private theorem row (n m : ℕ) (w : List ℕ)
    (ok : n < m ∧ m ≤ 37 ∧ m.Prime ∧ m ≠ 2 ∧ (m^2-1)/n < w.length+2 ∧
      ∀ a ∈ w.zipIdx 2, (a.2-1)*n ≤ a.1 ∧ a.1 ≤ a.2*n ∧ a.1.Prime) :
    ∃ m ∈ Icc (n+1) 37, m.Prime ∧ m ≠ 2 ∧
      ∀ k ∈ Icc 2 ((m^2-1)/n), ∃ p ∈ Icc ((k-1)*n) (k*n), p.Prime := by
  obtain ⟨h,top,pr,ne,l,tab⟩ := ok
  refine ⟨m,mem_Icc.mpr ⟨h,top⟩,pr,ne,fun k b => ?_⟩
  obtain ⟨a,z⟩ := mem_Icc.mp b
  have bound : k-2 < w.length := by omega
  have mem : (w[k-2],k) ∈ w.zipIdx 2 :=
    List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨a,List.getElem?_eq_getElem bound⟩
  obtain ⟨lo,hi,p⟩ := tab _ mem
  exact ⟨_,mem_Icc.mpr ⟨lo,hi⟩,p⟩

set_option maxHeartbeats 3000000 in
theorem finiteCover : H1 := by
  intro n h
  obtain ⟨l,r⟩ := mem_Icc.mp h
  interval_cases n
  · exact row 1 3 [2,2,3,5,5,7,7] (by decide +kernel)
  · exact row 2 3 [2,5,7] (by decide +kernel)
  · exact row 3 5 [3,7,11,13,17,19,23] (by decide +kernel)
  · exact row 4 5 [5,11,13,17,23] (by decide +kernel)
  · exact row 5 7 [5,11,17,23,29,31,37,41] (by decide +kernel)
  · exact row 6 7 [7,13,19,29,31,37,43] (by decide +kernel)
  · exact row 7 11 [7,17,23,29,37,43,53,59,67,71,79,89,97,101,107,113] (by decide +kernel)
  · exact row 8 11 [11,17,29,37,41,53,59,67,73,83,89,97,107,113] (by decide +kernel)
  · exact row 9 11 [11,19,29,37,47,59,67,73,83,97,101,109] (by decide +kernel)
  · exact row 10 11 [11,23,31,41,53,61,71,83,97,101,113] (by decide +kernel)
  · exact row 11 13 [11,23,37,47,59,67,79,89,101,113,127,137,149,157] (by decide +kernel)
  · exact row 12 13 [13,29,37,53,61,73,89,97,109,127,137,149,157] (by decide +kernel)
  · exact row 13 17 [13,29,41,53,67,79,97,107,127,131,149,157,173,191,197,211,223,239,251,263,277] (by decide +kernel)
  · exact row 14 17 [17,29,43,59,71,89,101,113,127,149,157,173,191,197,211,227,239,257,269] (by decide +kernel)
  · exact row 15 17 [17,31,47,61,79,97,107,127,137,151,167,181,197,211,227,241,257,271] (by decide +kernel)
  · exact row 16 17 [17,37,53,67,83,97,113,131,149,163,179,193,211,227,241,257,277] (by decide +kernel)
  · exact row 17 19 [17,37,53,71,89,103,127,137,157,173,191,211,223,239,257,277,293,307,331,347] (by decide +kernel)
  · exact row 18 19 [19,37,59,73,97,109,127,149,163,181,199,223,239,257,271,293,307,331,347] (by decide +kernel)
  · exact row 19 23 [19,41,59,79,97,127,137,157,173,191,211,229,251,269,293,307,331,347,367,383,401,419,439,457,479,499] (by decide +kernel)
  · exact row 20 23 [23,41,61,83,101,127,149,163,181,211,223,241,263,281,307,331,347,367,383,401,421,443,461,487,503] (by decide +kernel)
  · exact row 21 23 [23,43,67,89,107,127,149,173,191,211,233,257,277,307,317,337,359,379,401,421,443,463,487,509] (by decide +kernel)
  · exact row 22 23 [23,47,67,89,113,137,157,179,199,223,251,269,293,311,331,353,379,397,419,443,463,487,509] (by decide +kernel)
  · exact row 23 29 [23,47,71,97,127,139,163,191,211,233,257,277,307,331,347,373,397,419,439,461,487,509,541,557,577,599,631,647,673,691,719,739,761,787,809] (by decide +kernel)
  · exact row 24 29 [29,53,73,97,127,149,173,193,223,241,269,293,313,337,367,389,409,433,457,487,509,541,557,577,601,631,653,673,701,727,751,769,797,821] (by decide +kernel)
  · exact row 25 29 [29,53,79,101,127,151,179,211,227,251,277,307,331,353,379,401,431,457,479,503,541,557,577,601,631,653,677,701,727,751,787,809] (by decide +kernel)
  · exact row 26 29 [29,53,79,107,131,157,191,211,239,263,293,313,347,367,397,419,443,479,499,521,547,577,599,631,653,677,709,733,757,787,809] (by decide +kernel)
  · exact row 27 29 [29,59,83,109,137,163,191,223,251,271,307,331,353,379,409,433,461,487,521,541,569,599,631,653,677,709,733,757,787,811] (by decide +kernel)
  · exact row 28 29 [29,59,89,113,149,173,197,227,257,281,311,337,367,397,421,449,479,509,541,563,593,617,647,673,701,733,757,787,821] (by decide +kernel)
  · exact row 29 31 [29,59,89,127,149,179,211,233,263,293,331,349,379,409,439,467,499,523,557,587,613,641,673,701,727,757,787,821,853,877,907,929] (by decide +kernel)
  · exact row 30 31 [31,61,97,127,151,181,211,241,271,307,331,367,397,421,457,487,521,541,571,601,631,661,691,727,751,787,811,853,877,907,937] (by decide +kernel)
  · exact row 31 37 [31,67,97,127,157,191,223,251,281,311,347,373,409,439,467,499,541,563,593,631,653,683,719,751,787,809,839,877,907,937,967,997,1031,1061,1087,1117,1151,1181,1213,1249,1277,1303,1361] (by decide +kernel)
  · exact row 32 37 [37,67,97,131,163,193,227,257,293,331,353,389,419,449,487,521,547,577,613,641,673,709,739,769,809,839,877,907,929,967,997,1031,1061,1091,1123,1153,1187,1217,1249,1283,1319] (by decide +kernel)

def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 35 ≤ q-p →
  (∀ r : ℕ, p < r → r.Prime → q ≤ r) →
  (∀ r : ℕ, r < p → r.Prime → ∃ u : ℕ, u.Prime ∧ r < u ∧ u-r < q-p) →
  4*(q-p-2)^2 ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a202998.main := by
  intro cover records n hn k hk small
  by_cases lo : n ≤ 32
  · obtain ⟨m,r,hp,ne,tab⟩ := cover n (mem_Icc.mpr ⟨hn,lo⟩)
    have ub := small.trans_le (Nat.pow_le_pow_left (bound (mem_Icc.mp r).1 hp ne) _)
    have ok : k ≤ (m^2-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
    obtain ⟨p,b,p'⟩ := tab k (mem_Icc.mpr ⟨hk,ok⟩)
    exact ⟨p,p',mem_Icc.mp b⟩
  obtain ⟨z,pz,lz,hz⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have top : k*n < 4*n^2 := by
    have h := (bound lz pz (by omega)).trans hz
    exact (small.trans_le (Nat.pow_le_pow_left h 2)).trans_eq (by ring)
  let a := (k-1)*n
  have e : k*n = a+n := by
    unfold a
    rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0 < k))]
  have b : 2 < a := by
    have := Nat.le_mul_of_pos_left n (show 0 < k-1 by omega)
    omega
  by_contra! empty
  let S := (range a).filter Nat.Prime
  have h : S.Nonempty := ⟨2,mem_filter.mpr ⟨mem_range.mpr b,Nat.prime_two⟩⟩
  let t := S.max' h
  obtain ⟨ta,pt⟩ := mem_filter.mp (max'_mem S h)
  have ta' : t < a := mem_range.mp ta
  let D := {r : ℕ | r.Prime ∧ ∀ u : ℕ, r < u → u.Prime → n+2 ≤ u-r}
  have td : t ∈ D := by
    refine ⟨pt,fun u hu pu => ?_⟩
    have au : a ≤ u := le_of_not_gt fun g =>
      hu.not_ge (le_max' S u (mem_filter.mpr ⟨mem_range.mpr g,pu⟩))
    have gt : k*n < u := empty u pu au
    omega
  let p := sInf D
  have mp : p ∈ D := Nat.sInf_mem ⟨t,td⟩
  have pe : p ≤ t := Nat.sInf_le td
  let Q := {q : ℕ | p < q ∧ q.Prime}
  have non : Q.Nonempty := by
    obtain ⟨q,g,h⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,g,h⟩
  let q := sInf Q
  have mq : q ∈ Q := Nat.sInf_mem non
  have gap := mp.2 q mq.1 mq.2
  have recd : 4*(q-p-2)^2 ≤ p := records p q mp.1 mq.2 (by omega)
    (fun r lt h => Nat.sInf_le (show r ∈ Q from ⟨lt,h⟩)) (by
      intro r rp pr
      by_contra! bad
      have rd : r ∈ D := ⟨pr,fun u hu pu => gap.trans (bad u pu hu)⟩
      exact rp.not_ge (Nat.sInf_le rd))
  have h1 := Nat.pow_le_pow_left (show n ≤ q-p-2 by omega) 2
  omega

end
end OMA.R_oeis_a202998_R1
