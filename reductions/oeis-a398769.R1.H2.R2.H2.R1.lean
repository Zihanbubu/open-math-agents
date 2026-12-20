import OMAReductions.R_oeis_a398769_R1_H2_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a398769_R1_H2_R2_H2_R1
open Finset OMA.S_oeis_a398769
open scoped Classical
noncomputable section

/- The upper block gives a gap for a single sequence of multiples.
   The lower block has a forbidden residue with at most one position
   parameter. Neither test uses the two exceptional digits jointly. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m+2)%2=1 → ∀ q : ℕ,
    let S := 10^((m+2)/2)
    let P := 27*7^m*q
    9*P+7+9*S ≤ 7*10^(m+2) ∨ 7*10^(m+2)+9*S ≤ 9*P+7

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m+2)%2=1 → ∀ q : ℕ, 27*7^m*q < 10^(m+2) →
    ∀ c : ℕ, (c=3 ∨ c=5 ∨ c=9) → ∀ i : ℕ, i ≤ (m+2)/2 →
      let S := 10^((m+2)/2)
      (9*(27*7^m*q)+7+63*10^i)%S ≠ (9*c*10^i)%S

lemma run (x : ℕ) : 9*(7*10^x/9)+7 = 7*10^x := by
  have h : 10^x%9=1 := by rw [Nat.pow_mod]; norm_num
  have : (7*10^x)%9=7 := by rw [Nat.mul_mod,h]
  omega

lemma expand (u v w a b : ℕ) :
    let R := fun t : ℕ => 7*10^t/9
    let N := R u + 10^u*(a+10*(R v+10^v*(b+10*R w)))
    9*N+7+63*10^u+63*10^(u+v+1) =
      7*10^(u+v+w+2)+9*a*10^u+9*b*10^(u+v+1) := by
  dsimp only
  simp only [pow_add]
  linear_combination run u + 10^u * 10 * run v + 10^u * 10^v * 100 * run w

lemma scale (i j : ℕ) (h : i < j) : 10*10^i ≤ 10^j := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

lemma tail (k j L u P a b : ℕ) (hj : k ≤ j) (hl : k ≤ L)
    (e : 9*P+7+63*10^u+63*10^j = 7*10^L+9*a*10^u+9*b*10^j) :
    ∃ i ≤ k, (9*P+7+63*10^i)%10^k = (9*a*10^i)%10^k := by
  have hj' : (10:ℕ)^j%10^k=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ hj)
  have hl' : (10:ℕ)^L%10^k=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ hl)
  have g := congrArg (fun x : ℕ => x%10^k) e
  have eq : (9*P+7+63*10^u)%10^k = (9*a*10^u)%10^k := by
    have p : 63*10^j%10^k=0 := by rw [Nat.mul_mod,hj']; simp
    have q : 9*b*10^j%10^k=0 := by rw [Nat.mul_mod,hj']; simp
    have r : 7*10^L%10^k=0 := by rw [Nat.mul_mod,hl']; simp
    rw [Nat.add_mod _ (63*10^j),p,add_zero,Nat.mod_mod,
      Nat.add_mod _ (9*b*10^j),q,add_zero,Nat.mod_mod,
      Nat.add_mod (7*10^L),r,zero_add,Nat.mod_mod] at g
    exact g
  rcases le_total u k with h|h
  · exact ⟨u,h,eq⟩
  have hu : (10:ℕ)^u%10^k=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ h)
  refine ⟨k,le_rfl,?_⟩
  rw [Nat.add_mod,Nat.mul_mod 63,hu,Nat.mul_mod (9*a),hu] at eq
  rw [Nat.add_mod,Nat.mul_mod 63,Nat.mod_self,Nat.mul_mod (9*a),Nat.mod_self]
  exact eq

theorem main : H1 → H2 → OMA.R_oeis_a398769_R1_H2_R2.H2 := by
  intro h1 h2 u v w a b
  let m := u+v+w
  let j := u+v+1
  let k := (m+2)/2
  let R := fun t : ℕ => 7*10^t/9
  let N := R u + 10^u*(a+10*(R v+10^v*(b+10*R w)))
  change (a=3 ∨ a=5 ∨ a=9) → (b=3 ∨ b=5 ∨ b=9) →
    3 ∣ a*b → (m+2)%2=1 → 9 ∣ 7*m+a+b → (a+b*10^((v+1)%6))%7=0 →
    ¬ 7^m*a*b*(7*m+a+b) ∣ N
  intro ha hb h3 hodd h9 _ hd
  have hm : 3 ≤ m := by omega
  obtain ⟨s,hs⟩ := h3
  obtain ⟨t,ht⟩ := h9
  have div : 27*7^m ∣ N := by
    apply dvd_trans _ hd
    refine ⟨s*t,?_⟩
    rw [mul_assoc (7^m) a b,hs,ht]
    ring
  obtain ⟨q,hq⟩ := div
  have e : 9*N+7+63*10^u+63*10^j = 7*10^(m+2)+9*a*10^u+9*b*10^j :=
    expand u v w a b
  have uj : u < j := by unfold j; omega
  have jl : j < m+2 := by unfold m j; omega
  have ax := Nat.mul_le_mul_right (10^u) (show 9*a ≤ 81 by omega)
  have bx := Nat.mul_le_mul_right (10^j) (show 9*b ≤ 81 by omega)
  have su := scale u j uj
  by_cases h : j < k
  · have sj := scale j k h
    have dis : 9*N+7+9*10^k ≤ 7*10^(m+2) ∨ 7*10^(m+2)+9*10^k ≤ 9*N+7 := by
      rw [hq]
      exact h1 m hm hodd q
    have positive : 0 < (10:ℕ)^k := by positivity
    omega
  have sl := scale j (m+2) jl
  have lt : N < 10^(m+2) := by omega
  obtain ⟨i,hi,hit⟩ := tail k j (m+2) u N a b (by omega) (by unfold k; omega) e
  rw [hq] at hit lt
  exact h2 m hm hodd q lt a ha i hi hit

end
end OMA.R_oeis_a398769_R1_H2_R2_H2_R1
