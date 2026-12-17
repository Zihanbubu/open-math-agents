import OMAReductions.R_oeis_a031934_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a031934_R1_H1_R1
open Finset OMA.S_oeis_a031934
open scoped Classical
noncomputable section

/- Sieve 30030m+1 and 30030m+17 simultaneously. At prime i the
   predicted loss in each channel is |A i|/i. Weight the error by
   the reciprocal of the product of local densities through i. -/
private lemma interior (m : ℕ) (hm : 0 < m) (q : ℕ)
    (hl : 30030*m+1 < q) (hu : q < 30030*m+1+16) : ¬ q.Prime := by
  let d := q-30030*m
  have table : ∀ j : Fin 17, 2 ≤ j.val →
      ∃ k : Fin 17, 2 ≤ k.val ∧ k.val ∣ 30030 ∧ k.val ∣ j.val := by decide
  obtain ⟨k,hk,hf,hg⟩ := table ⟨d,by unfold d;omega⟩ (by change 2 ≤ d;unfold d;omega)
  have hd : k.val ∣ q := by
    have hh : k.val ∣ d := hg
    rw [show q=30030*m+d by unfold d;omega]
    exact dvd_add (dvd_mul_of_dvd_left hf m) hh
  intro hp
  rcases hp.eq_one_or_self_of_dvd k.val hd with h|h <;> omega

private lemma endpoint (m t a : ℕ) (ht : 30031 < t) (hm : m ∈ Ioc t (2*t))
    (ha : a=1 ∨ a=17)
    (clean : ∀ i < 2*t+1, 17 ≤ i → i.Prime → ¬ i ∣ 30030*m+a) :
    (30030*m+a).Prime := by
  rw [mem_Ioc] at hm
  let n := 30030*m+a
  change n.Prime
  by_contra e
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by unfold n;omega)
  have hd : p ∣ n := Nat.minFac_dvd _
  have hs : p^2 ≤ n := Nat.minFac_sq_le_self (by unfold n;omega) e
  have hu : p < 2*t+1 := by
    by_contra! h
    have hh : (2*t)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) _
    unfold n at hs
    nlinarith [hm.2, show a ≤ 17 by omega]
  have hl : 17 ≤ p := by
    by_contra! h
    unfold n at hd
    interval_cases p <;> first | exact absurd hp (by decide) | omega
  exact clean p hu hl hp hd

def H1 : Prop :=
  let Q : ℕ → ℚ := Nat.rec (motive := fun _ => ℚ) 1 fun i z =>
    if 17 ≤ i ∧ i.Prime then z*i/(i-2:ℚ) else z
  ∃ M : ℕ, ∀ t ≥ M,
  let A : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) (Ioc t (2*t)) fun i s =>
    if 17 ≤ i ∧ i.Prime then
      (s.filter fun m => ¬ i ∣ 30030*m+1).filter fun m => ¬ i ∣ 30030*m+17
    else s
  let L (i : ℕ) := if 17 ≤ i ∧ i.Prime then
    Q (i+1) * ((((A i).filter fun m => i ∣ 30030*m+1).card:ℚ)
      - ((A i).card:ℚ)/i)
    else 0
  (∑ i ∈ range (2*t+1), L i) ≤ (t:ℚ)/3

def H2 : Prop :=
  let Q : ℕ → ℚ := Nat.rec (motive := fun _ => ℚ) 1 fun i z =>
    if 17 ≤ i ∧ i.Prime then z*i/(i-2:ℚ) else z
  ∃ M : ℕ, ∀ t ≥ M,
  let A : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) (Ioc t (2*t)) fun i s =>
    if 17 ≤ i ∧ i.Prime then
      (s.filter fun m => ¬ i ∣ 30030*m+1).filter fun m => ¬ i ∣ 30030*m+17
    else s
  let R (i : ℕ) := if 17 ≤ i ∧ i.Prime then
    Q (i+1) * (((((A i).filter fun m => ¬ i ∣ 30030*m+1).filter fun m => i ∣ 30030*m+17).card:ℚ)
      - ((A i).card:ℚ)/i)
    else 0
  (∑ i ∈ range (2*t+1), R i) ≤ (t:ℚ)/3

theorem main : H1 → H2 → OMA.R_oeis_a031934_R1.H1 := by
  let Q : ℕ → ℚ := Nat.rec (motive := fun _ => ℚ) 1 fun i z =>
    if 17 ≤ i ∧ i.Prime then z*i/(i-2:ℚ) else z
  rintro ⟨M,hm⟩ ⟨N,hn⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,htM,htN,htB,ht⟩ : ∃ t : ℕ, M ≤ t ∧ N ≤ t ∧ B < t ∧ 30031 < t :=
    ⟨B+M+N+30032,by omega⟩
  let A : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) (Ioc t (2*t)) fun i s =>
    if 17 ≤ i ∧ i.Prime then
      (s.filter fun m => ¬ i ∣ 30030*m+1).filter fun m => ¬ i ∣ 30030*m+17
    else s
  let L (i : ℕ) := if 17 ≤ i ∧ i.Prime then
    Q (i+1) * ((((A i).filter fun m => i ∣ 30030*m+1).card:ℚ)
      - ((A i).card:ℚ)/i)
    else 0
  let R (i : ℕ) := if 17 ≤ i ∧ i.Prime then
    Q (i+1) * (((((A i).filter fun m => ¬ i ∣ 30030*m+1).filter fun m => i ∣ 30030*m+17).card:ℚ)
      - ((A i).card:ℚ)/i)
    else 0
  let W (i : ℕ) := Q i * ((A i).card:ℚ)
  have step (i : ℕ) : L i + R i = W i - W (i+1) := by
    unfold L R W
    have hq : Q (i+1) = if 17 ≤ i ∧ i.Prime then Q i*i/(i-2:ℚ) else Q i := rfl
    have ha : A (i+1) = if 17 ≤ i ∧ i.Prime then
        ((A i).filter fun m => ¬ i ∣ 30030*m+1).filter fun m => ¬ i ∣ 30030*m+17
        else A i := rfl
    by_cases h : 17 ≤ i ∧ i.Prime
    · let S := (A i).filter fun m => ¬ i ∣ 30030*m+1
      have c1 := card_filter_add_card_filter_not (s := A i) (fun m => i ∣ 30030*m+1)
      have c2 := card_filter_add_card_filter_not (s := S) (fun m => i ∣ 30030*m+17)
      have hc : (((A i).filter fun m => i ∣ 30030*m+1).card:ℚ) +
          ((S.filter fun m => i ∣ 30030*m+17).card:ℚ) + ((A (i+1)).card:ℚ) = (A i).card := by
        rw [ha,if_pos h]
        exact_mod_cast (by dsimp [S] at *;omega : ((A i).filter fun m => i ∣ 30030*m+1).card +
          (S.filter fun m => i ∣ 30030*m+17).card +
          (S.filter fun m => ¬ i ∣ 30030*m+17).card = (A i).card)
      have hi : (17:ℚ) ≤ i := by exact_mod_cast h.1
      have hz : (i:ℚ) ≠ 0 := by linarith
      have hz' : (i:ℚ)-2 ≠ 0 := by linarith
      simp only [if_pos h,hq]
      unfold S at hc
      field_simp
      linear_combination Q i * i * hc
    · simp only [if_neg h,hq,ha,add_zero,sub_self]
  have sum : (∑ i ∈ range (2*t+1), L i) + (∑ i ∈ range (2*t+1), R i) =
      W 0 - W (2*t+1) := by
    rw [← sum_add_distrib]
    simp_rw [step]
    exact sum_range_sub' W _
  have h0 : W 0 = (t:ℚ) := by
    change (1:ℚ) * ((Ioc t (2*t)).card:ℚ) = _
    rw [Nat.card_Ioc,show 2*t-t=t by omega,one_mul]
  have hL : (∑ i ∈ range (2*t+1), L i) ≤ (t:ℚ)/3 := hm t htM
  have hR : (∑ i ∈ range (2*t+1), R i) ≤ (t:ℚ)/3 := hn t htN
  have hp : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
  have hw : 0 < W (2*t+1) := by linarith only [sum,h0,hL,hR,hp]
  have hA : (A (2*t+1)).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    simp [W,he] at hw
  obtain ⟨m,hmem⟩ := hA
  have inv (j : ℕ) (hj : m ∈ A j) : m ∈ Ioc t (2*t) ∧
      ∀ i < j, 17 ≤ i → i.Prime → ¬ i ∣ 30030*m+1 ∧ ¬ i ∣ 30030*m+17 := by
    induction j with
    | zero => exact ⟨hj,by simp⟩
    | succ j ih =>
      change m ∈ (if 17 ≤ j ∧ j.Prime then
        ((A j).filter fun m => ¬ j ∣ 30030*m+1).filter fun m => ¬ j ∣ 30030*m+17
        else A j) at hj
      split_ifs at hj with h
      · obtain ⟨h',hr⟩ := mem_filter.mp hj
        obtain ⟨ha,hl⟩ := mem_filter.mp h'
        refine ⟨(ih ha).1,?_⟩
        intro i hi e p
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|u
        · exact ⟨hl,hr⟩
        · exact (ih ha).2 i u e p
      · refine ⟨(ih hj).1,?_⟩
        intro i hi e p
        have hij : i ≠ j := by
          intro hij
          exact h ⟨hij ▸ e,hij ▸ p⟩
        exact (ih hj).2 i (by omega) e p
  obtain ⟨ha,hb⟩ := inv (2*t+1) hmem
  have low := (mem_Ioc.mp ha).1
  refine ⟨30030*m+1,⟨endpoint m t 1 ht ha (Or.inl rfl) (fun i u e p => (hb i u e p).1),
    ?_,interior m (by omega)⟩,by omega⟩
  exact endpoint m t 17 ht ha (Or.inr rfl) (fun i u e p => (hb i u e p).2)

end
end OMA.R_oeis_a031934_R1_H1_R1

