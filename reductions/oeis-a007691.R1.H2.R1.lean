import OMAReductions.R_oeis_a007691_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a007691_R1_H2_R1
open Finset OMA.S_oeis_a007691
open scoped Classical
noncomputable section

private lemma classes (k q : ℕ) (hk : k%2=1) (hp : q.Prime)
    (hd : q ∣ 2^k-1) : q%8 = 1 ∨ q%8 = 7 := by
  let : Fact q.Prime := ⟨hp⟩
  have he : (2:ZMod q)^k = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    have ht : k < 2^k := Nat.lt_two_pow_self
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have ne : q ≠ 2 := by
    rintro rfl
    have e : (2 : ZMod 2) = 0 := by exact_mod_cast ZMod.natCast_self 2
    rw [e,zero_pow (by omega)] at he
    exact zero_ne_one he
  apply (ZMod.exists_sq_eq_two_iff ne).mp
  refine ⟨2^((k+1)/2),?_⟩
  rw [← pow_add, show (k+1)/2+(k+1)/2 = k+1 by omega, pow_succ, he, one_mul]

private lemma splitM (k : ℕ) (hk : k%2=1) (h : 3 ≤ k)
    (hr : 2^k-1 < (Nat.minFac (2^k-1))^3) (hn : ¬ Nat.Prime (2^k-1)) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a%8=1 ∧ b%8=7 ∧ a*b=2^k-1 ∧
      2^k-1 < a^3 ∧ 2^k-1 < b^3 := by
  let m := 2^k-1
  let a := m.minFac
  have ht : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) h
  have hm : 1 < m := by unfold m;omega
  have ap : a.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b,hb⟩ : ∃ b, m = a*b := Nat.minFac_dvd m
  have bb : 2 ≤ b := by
    by_contra! hh
    interval_cases b
    · simp at hb;omega
    · rw [mul_one] at hb
      apply hn
      change m.Prime
      rw [hb];exact ap
  have db : b ∣ m := ⟨a,hb.trans (mul_comm _ _)⟩
  have ab : a ≤ b := Nat.minFac_le_of_dvd bb db
  change m < a^3 at hr
  have bp : b.Prime := by
    by_contra hb'
    have lb : a ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega)).two_le ((Nat.minFac_dvd b).trans db)
    have sq := (Nat.pow_le_pow_left lb 2).trans (Nat.minFac_sq_le_self (by omega) hb')
    apply hr.not_ge
    calc
      a^3 = a * a^2 := by ring
      _ ≤ a*b := Nat.mul_le_mul_left _ sq
      _ = m := hb.symm
  have br := hr.trans_le (Nat.pow_le_pow_left ab 3)
  have ha8 := classes k a hk ap (Nat.minFac_dvd m)
  have hb8 := classes k b hk bp db
  have mm : m % 8 = 7 := by
    have hx : 8 ∣ (2:ℕ)^k := pow_dvd_pow 2 h
    unfold m
    omega
  rw [hb,Nat.mul_mod] at mm
  rcases ha8 with ha|ha <;> rcases hb8 with h₈|h₈
  · simp [ha,h₈] at mm
  · exact ⟨a,b,ap,bp,ha,h₈,hb.symm,hr,br⟩
  · exact ⟨b,a,bp,ap,h₈,ha,(mul_comm _ _).trans hb.symm,br,hr⟩
  · simp [ha,h₈] at mm

/-- Lower sieve estimate on arbitrarily large scales. -/
def H1 : Prop := ∀ T : ℕ, ∃ t > T, 2*t ≤
  ((Ioc t (2^t)).filter fun k : ℕ => k.Prime ∧ 2^k-1 < (Nat.minFac (2^k-1))^3).card

/-- Upper bound for balanced products with prescribed prime residue classes. -/
def H2 : Prop := ∃ T : ℕ, ∀ t > T,
  ((Ioc t (2^t)).filter fun k : ℕ => k.Prime ∧
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a%8=1 ∧ b%8=7 ∧ a*b=2^k-1 ∧
      2^k-1 < a^3 ∧ 2^k-1 < b^3).card < 2*t

theorem main : H1 → H2 → OMA.R_oeis_a007691_R1.H2 := by
  rintro rough ⟨T,bal⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,ht,hl⟩ := rough (T+B+3)
  have hu := bal t (by omega)
  by_contra hn
  apply (not_le_of_gt hu)
  apply hl.trans
  apply card_le_card
  intro k hk
  obtain ⟨hi,hp,hc⟩ := mem_filter.mp hk
  have kt := (mem_Ioc.mp hi).1
  refine mem_filter.mpr ⟨hi,hp,splitM k (hp.eq_two_or_odd.resolve_left (by omega)) (by omega) hc ?_⟩
  intro pr
  apply hn
  refine ⟨k-1,?_,by omega⟩
  change Nat.Prime (2^(k-1+1)-1)
  rwa [Nat.sub_add_cancel (by omega)]

end
end OMA.R_oeis_a007691_R1_H2_R1

