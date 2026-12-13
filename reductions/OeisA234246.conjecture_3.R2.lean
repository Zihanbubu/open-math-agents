import FormalConjectures.OEIS.«234246»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA234246_conjecture_3_R2

open Finset
/- Multiple square shifts instead of the pointwise unbalanced Goldbach condition
of R1 (#12257, product identity adapted below). See board #579675, #585021.
H1 is a finite covering problem. H2 allows up to t/16 exceptional even
integers below t^4, with one prime restricted to t^2. -/
def H1 : Prop := ∀ n : ℕ, 60 ≤ n → n < 16^6 →
  ∃ m s : ℕ, 0 < m ∧ m < n ∧ n + m.totient = s*s + m

open scoped Classical in
def H2 : Prop := ∀ t : ℕ, 16 ≤ t →
  ((Icc 8 (t^4)).filter fun e => e%2 = 0 ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≤ t^2 ∧ p+q=e).card ≤ t/16

lemma hit {n m s : ℕ} (hm : 0 < m) (hl : m < n) (h : n + m.totient = s*s + m) :
    ∃ k, 0 < k ∧ k < n ∧ IsSquare (k + (n-k).totient) := by
  refine ⟨n-m, by omega, by omega, s, ?_⟩
  rw [show n-(n-m)=m by omega]
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OeisA234246.conjecture_3 := by
  classical
  intro small sparse n hn
  by_cases low : n < 16^6
  · obtain ⟨m,s,h,g,e⟩ := small n hn low
    exact hit h g e
  let a := Nat.sqrt n
  have ha : a*a ≤ n := Nat.sqrt_le _
  have hb : n < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have ex : ∃ u : ℕ, a < (u+1)^3 := ⟨a, by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (a+1)]⟩
  let t := Nat.find ex
  have ht : a < (t+1)^3 := Nat.find_spec ex
  have big : 16 ≤ t := by
    by_contra! l
    have := Nat.pow_le_pow_left (show t+1 ≤ 16 by omega) 3
    have := Nat.mul_le_mul (show a+1 ≤ 16^3 by omega) (show a+1 ≤ 16^3 by omega)
    omega
  have lb : t^3 ≤ a := by
    have h := Nat.find_min ex (show t-1 < Nat.find ex from Nat.sub_lt (by change 0 < t; omega) (by decide))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h
    exact le_of_not_gt h
  have size : t^6 ≤ n := by rw [show t^6=t^3*t^3 by ring]; exact (Nat.mul_le_mul lb lb).trans ha
  have at' : t ≤ a := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) t) lb
  let d := 2 + ((a+n+1)%2)
  let r := fun i : ℕ => a-(2*i+d)
  let f := fun i : ℕ => n+1-r i*r i
  by_contra miss
  have sub : (range (t/16+1)).image f ⊆
      (Icc 8 (t^4)).filter fun e => e%2 = 0 ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≤ t^2 ∧ p+q=e := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    replace hi := mem_range.mp hi
    have hr : r i + (2*i+d) = a := by unfold r d; omega
    have eq : f i + r i*r i = n+1 := by
      unfold f
      have := Nat.mul_le_mul (show r i ≤ a by omega) (show r i ≤ a by omega)
      omega
    have lo : 8 ≤ f i := by
      have h : r i+2 ≤ a := by unfold d at hr; omega
      nlinarith only [Nat.mul_le_mul h h, ha, eq, show 4 ≤ a by omega]
    have up : f i ≤ t^4 := by
      have bd : 8*(a+1-r i) ≤ 3*t := by unfold d at hr; omega
      have b := Nat.mul_le_mul bd (show a+1+r i ≤ 2*(t+1)^3 by omega)
      have aux : 6*t*(t+1)^3 ≤ 8*t^4 := by
        obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le big
        rw [h]; ring_nf; nlinarith [Nat.zero_le (u^3), Nat.zero_le (u^4)]
      have diff : (a+1-r i)*(a+1+r i)+r i*r i=(a+1)*(a+1) := by
        have h : a+1-r i+r i=a+1 := by omega
        nlinarith only [congrArg (fun v : ℕ => v*(a+1+r i)) h]
      have smallprod : (a+1-r i)*(a+1+r i) ≤ t^4 := by
        rw [mul_assoc, show 3*t*(2*(t+1)^3) = 6*t*(t+1)^3 by ring] at b
        omega
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,up⟩,?_,?_⟩
    · have par : r i*r i % 2 = r i % 2 := by
        rw [Nat.mul_mod]
        have h : r i % 2 = 0 ∨ r i % 2 = 1 := by omega
        rcases h with h|h <;> rw [h] <;> decide
      unfold d at hr
      omega
    · rintro ⟨p,q,hp,hq,hne,hp',hs⟩
      have less : p*q < n := calc
        p*q < p*t^4 := Nat.mul_lt_mul_of_pos_left (by have := hp.pos; omega) hp.pos
        _ ≤ t^2*t^4 := Nat.mul_le_mul_right _ hp'
        _ = t^6 := by ring
        _ ≤ n := size
      apply miss
      apply hit (s:=r i) (Nat.mul_pos hp.pos hq.pos) less
      have tot : (p*q).totient + p + q = p*q+1 := by
        rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime hp, Nat.totient_prime hq]
        obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
      omega
  have bound := (card_le_card sub).trans (sparse t big)
  have inj : Set.InjOn f (↑(range (t/16+1)) : Set ℕ) := by
    intro i hi j hj he
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have aux (k : ℕ) : r k*r k ≤ n :=
      le_trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) ha
    have hh : r i*r i = r j*r j := by unfold f at he; have := aux i; have := aux j; omega
    have h : r i = r j := by nlinarith only [hh]
    unfold r d at h
    omega
  rw [card_image_of_injOn inj,card_range] at bound
  omega

end OMA.R_OeisA234246_conjecture_3_R2
