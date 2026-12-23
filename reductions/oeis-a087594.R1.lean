import OMAStatements.S_oeis_a087594
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a087594_R1
open Finset OMA.S_oeis_a087594
open scoped Classical
noncomputable section

def H1 : Prop :=
  let f := fun n => Nat.ofDigits 10 (7 :: List.replicate (n+1) 9)
  ∀ B : ℕ, ∃ N : ℕ, B < ((range N).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ f n → f n < p^3).card

def H2 : Prop :=
  let f := fun n => Nat.ofDigits 10 (7 :: List.replicate (n+1) 9)
  ∃ C : ℕ, ∀ N : ℕ,
    let S := (range N).filter fun n => ∀ p : ℕ, p.Prime → p ∣ f n → f n < p^3
    4 * (S.filter fun n => Even (f n).primeFactorsList.length).card ≤ 3*S.card + C

lemma sifted (x : ℕ) (hx : 1 < x) (rough : ∀ p : ℕ, p.Prime → p ∣ x → x < p^3)
    (odd : ¬ Even x.primeFactorsList.length) : x.Prime := by
  have prod := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
  have small (p) (hp : p ∈ x.primeFactorsList) : x < p^3 := by
    obtain ⟨pp,dv⟩ := (Nat.mem_primeFactorsList (by omega : x ≠ 0)).mp hp
    exact rough p pp dv
  match e : x.primeFactorsList with
  | [] => simp [e] at odd
  | [p] =>
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := x) (by simp [e])
    simp [e] at prod
    exact prod ▸ hp
  | [p,q] => rw [e] at odd; exact (odd (by change Even (2 : ℕ); decide)).elim
  | p :: q :: r :: rest =>
    let m := min p (min q r)
    have hm : m ∈ x.primeFactorsList := by
      simp only [m,e,List.mem_cons]
      omega
    have h := small m hm
    rw [e] at prod
    simp only [List.prod_cons] at prod
    have le : p*q*r ≤ x := Nat.le_of_dvd (by omega) ⟨rest.prod, by rw [← prod]; ring⟩
    have cube : m^3 ≤ p*q*r := by
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold m; omega) (by unfold m; omega))
        (by unfold m; omega)
    omega

lemma digits (n : ℕ) : Nat.digits 10 (Nat.ofDigits 10 (7 :: List.replicate (n+1) 9)) =
    7 :: List.replicate (n+1) 9 := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro l hl
    simp at hl
    omega
  · intro h
    rw [List.getLast_cons (by simp), List.getLast_replicate]
    decide

lemma zeros (n : ℕ) :
    Nat.ofDigits 10 (List.zipWith (fun x y : ℕ => max x y - min x y)
      (List.replicate (n+1) 9) (List.replicate n 9)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ] at ih
    rw [List.replicate_succ,List.replicate_succ (n := n),List.zipWith_cons_cons,
      Nat.ofDigits_cons,ih]
    rfl

lemma chain (n : ℕ) (hp : Nat.Prime (Nat.ofDigits 10 (7 :: List.replicate (n+1) 9))) :
    T (Nat.ofDigits 10 (7 :: List.replicate (n+1) 9)) := by
  have h : dd (Nat.ofDigits 10 (7 :: List.replicate (n+1) 9)) = 2 := by
    unfold dd
    rw [digits,List.tail_cons]
    have e : ∀ L : List ℕ, List.zipWith (fun x y : ℕ => max x y - min x y)
        (7 :: List.replicate (n+1) 9) (9::L) =
        2 :: List.zipWith (fun x y : ℕ => max x y - min x y) (List.replicate (n+1) 9) L :=
      fun _ => rfl
    conv => lhs; arg 2; arg 3; rw [List.replicate_succ]
    rw [e,Nat.ofDigits_cons,zeros]
  refine ⟨1,le_rfl,?_,by simp [h]⟩
  intro j hj
  interval_cases j
  · exact hp
  · simpa [h] using Nat.prime_two

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087594.main := by
  intro h₁ h₂
  let f := fun n => Nat.ofDigits 10 (7 :: List.replicate (n+1) 9)
  have inj : Function.Injective f := by
    intro i j e
    have eq := congrArg (fun t => (Nat.digits 10 t).length) e
    simpa [f,digits] using eq
  obtain ⟨C,bound⟩ := h₂
  intro finite
  obtain ⟨N,hn⟩ := h₁ (4*finite.toFinset.card+C)
  let S := (range N).filter fun n => ∀ p : ℕ, p.Prime → p ∣ f n → f n < p^3
  let P := fun n => Even (f n).primeFactorsList.length
  have good : (S.filter fun n => ¬ P n).card ≤ finite.toFinset.card := by
    refine card_le_card_of_injOn f ?_ inj.injOn
    intro n hn'
    obtain ⟨hS,hP⟩ := mem_filter.mp hn'
    apply finite.mem_toFinset.mpr
    have big : 1 < f n := by unfold f; rw [Nat.ofDigits_cons]; omega
    exact chain n (sifted (f n) big (mem_filter.mp hS).2 hP)
  have both := card_filter_add_card_filter_not (s := S) P
  have hbound : 4*(S.filter P).card ≤ 3*S.card+C := bound N
  have hN : 4*finite.toFinset.card+C < S.card := hn
  omega

end
end OMA.R_oeis_a087594_R1
