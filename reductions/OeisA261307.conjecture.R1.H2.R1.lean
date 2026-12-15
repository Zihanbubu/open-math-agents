import OMAReductions.R_OeisA261307_conjecture_R1

-- Credit: @Zihanbubu
/-!
A261307. Count and energy of *previous* non-unit jumps, not the final
gcd. The potential in @LDJAI's R1 is constant along free stretches.
Track the distance to the next multiple simultaneously for every
divisor of this potential. See also board #612464 for finite results.
-/
namespace OMA.R_OeisA261307_conjecture_R1_H2_R1
open OeisA261307 Finset OMA.R_OeisA261307_conjecture_R1

theorem charge (m n : ℕ) (hm : 23 ≤ m) (hz : a m = 0) (hn : m+1 ≤ n)
    (live : ∀ j, m < j → j < n → 0 < a j) :
    let P := 7*m+6
    let g := fun j => Nat.gcd (a j) (7*j+6)
    let E := (Ico (m+1) n).filter (fun j => 1 < g j)
    7*(n+a n)+6 ≤ 8*P+7 ∧
    ∀ d : ℕ, 1 < d → d ∣ 7*(n+a n)+6 →
      P + a n % d ≤ a n + 2*(∑ j ∈ E, g j) + d := by
  let g := fun j => Nat.gcd (a j) (7*j+6)
  induction n, hn using Nat.le_induction with
  | base =>
    dsimp only
    rw [restart_value m (by omega) hz]
    exact ⟨by omega, fun d hd _ => by have := Nat.mod_lt (7*m+6) (show 0 < d by omega); omega⟩
  | succ n hn ih =>
    have ha := live n (by omega) (by omega)
    obtain ⟨bound,ihd⟩ := ih (fun j h k => live j h (by omega))
    have hg : g n ≤ a n := Nat.gcd_le_left _ ha
    have gp : 0 < g n := Nat.gcd_pos_of_pos_left _ ha
    have dec : a (n+1) + g n = a n := by
      rw [positive_step n (by omega) ha]; exact Nat.sub_add_cancel hg
    dsimp only
    refine ⟨by omega, ?_⟩
    intro d hd dvd
    rw [Nat.Ico_succ_right_eq_insert_Ico hn]
    by_cases big : 1 < g n
    · have div : g n ∣ 7*(n+a n)+6 := by
        rw [show 7*(n+a n)+6=7*n+6+7*a n by ring]
        exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      have aux := ihd (g n) big div
      rw [filter_insert, if_pos (show 1 < Nat.gcd (a n) (7*n+6) from big),
        sum_insert (by simp)]
      have := Nat.mod_lt (a (n+1)) (show 0 < d by omega)
      dsimp [g] at *
      omega
    · have one : g n = 1 := by omega
      rw [filter_insert, if_neg (show ¬ 1 < Nat.gcd (a n) (7*n+6) from big)]
      have dvd' : d ∣ 7*(n+a n)+6 := by rwa [show n+a n=n+1+a (n+1) by omega]
      have aux := ihd d hd dvd'
      have ne : a n % d ≠ 0 := by
        intro eq
        have h := Nat.dvd_of_mod_eq_zero eq
        have k : d ∣ 7*n+6 := by
          rw [show 7*(n+a n)+6=7*n+6+7*a n by ring] at dvd'
          exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h 7)).mpr dvd'
        have gd : d ∣ g n := Nat.dvd_gcd h k
        exact (not_le_of_gt hd) (one ▸ Nat.le_of_dvd gp gd)
      have he : a n % d = a (n+1) % d + 1 := by
        have small := Nat.mod_lt (a (n+1)) (show 0 < d by omega)
        rw [show a n = a (n+1)+1 by omega,Nat.add_mod,Nat.mod_eq_of_lt hd] at ne ⊢
        by_cases e : a (n+1)%d+1=d
        · simp [e] at ne
        exact Nat.mod_eq_of_lt (by omega)
      dsimp [g] at *
      omega

theorem budget (p c Q S : ℕ) (h : S^2 ≤ c*Q)
    (hc : 25*c^2 ≤ p) (hq : 100*Q^2 ≤ p^3) : 7*S ≤ p := by
  have he : (49*(c*Q))^2 ≤ (p^2)^2 := by
    nlinarith only [Nat.mul_le_mul hc hq, Nat.zero_le (c^2*Q^2)]
  have hs : (7*S)^2 ≤ p^2 := by
    have : 49*(c*Q) ≤ p^2 := by nlinarith
    nlinarith
  nlinarith

def H1 : Prop :=
  ∀ m n : ℕ, 23 ≤ m → a m = 0 → m < n → (∀ j, m < j → j ≤ n → 0 < a j) →
    1 < Nat.gcd (a n) (7*n+6) →
    let E := (Ico (m+1) n).filter (fun j => 1 < Nat.gcd (a j) (7*j+6))
    25 * E.card ^ 2 ≤ 7*m + 6

def H2 : Prop :=
  ∀ m n : ℕ, 23 ≤ m → a m = 0 → m < n → (∀ j, m < j → j ≤ n → 0 < a j) →
    1 < Nat.gcd (a n) (7*n+6) →
    let E := (Ico (m+1) n).filter (fun j => 1 < Nat.gcd (a j) (7*j+6))
    100 * (∑ j ∈ E, Nat.gcd (a j) (7*j+6) ^ 2)^2 ≤ (7*m + 6)^3

theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R1.H2 := by
  intro hc he n hn
  let x := a n
  let g := Nat.gcd x (7*n+6)
  let B := 7*(n+1+(x-g))+6
  change 1 < g → g < x → ¬ Nat.Prime B → x < 2*B.minFac → _
  intro big proper nonprime small
  exfalso
  have start : 23 < n := by
    by_contra! bad
    have early : ∀ k : Fin 24, 2 < k.val → 0 < a k.val → Nat.gcd (a k.val) (7*k.val+6) ≤ 1 := by decide +kernel
    exact (not_le_of_gt big) (early ⟨n,by omega⟩ hn (show 0 < x by omega))
  let Z := (Ico 23 n).filter fun j => a j = 0
  have hz : Z.Nonempty := ⟨23,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,start⟩,by decide +kernel⟩⟩
  let m := Z.max' hz
  obtain ⟨hm,zero⟩ := mem_filter.mp (Z.max'_mem hz)
  obtain ⟨lo,hi⟩ := mem_Ico.mp hm
  have live : ∀ j, m < j → j ≤ n → 0 < a j := by
    intro j hj hjn
    by_cases eq : j = n
    · subst j; change 0 < x; omega
    by_contra! no
    have h : j ∈ Z := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    exact not_le_of_gt hj (le_max' Z j h)
  let E := (Ico (m+1) n).filter (fun j => 1 < Nat.gcd (a j) (7*j+6))
  let p := 7*m+6
  let S := ∑ j ∈ E, Nat.gcd (a j) (7*j+6)
  have mass : 7*S ≤ p :=
    budget _ _ _ _ (sq_sum_le_card_mul_sum_sq (s:=E) (f:=fun j => Nat.gcd (a j) (7*j+6)))
      (hc m n lo zero hi live big) (he m n lo zero hi live big)
  have half : 2*g ≤ x := by
    have gd : g ∣ x := Nat.gcd_dvd_left _ _
    obtain ⟨k,eq⟩ := gd
    have : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp_all only [mul_zero,mul_one] <;> omega
    nlinarith
  obtain ⟨bound,hd⟩ := charge m n lo zero hi (fun j u v => live j u v.le)
  have dv : g ∣ 7*(n+a n)+6 := by
    rw [show 7*(n+a n)+6=7*n+6+7*a n by ring]
    exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have bal : p + x%g ≤ x + 2*S + g := hd g big dv
  have pb : 167 ≤ p := by dsimp [p]; omega
  have lim : B ≤ 8*p+7 := by
    change 7*(n+x)+6 ≤ 8*p+7 at bound
    dsimp [B]; omega
  have sq := Nat.minFac_sq_le_self (show 0 < B by dsimp [B]; omega) nonprime
  have low : 5*p < 21*B.minFac := by omega
  have high : (5*p)^2 < (21*B.minFac)^2 := by nlinarith
  nlinarith only [high, sq, lim, pb, Nat.mul_le_mul_left p pb]

end OMA.R_OeisA261307_conjecture_R1_H2_R1
