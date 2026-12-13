import FormalConjectures.OEIS.«233549»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA233549_conjecture_2_R2
open Finset
/-! Charge composite survivors to square discriminants without a prime-index restriction.
Exclude M twice a square, the Sophie Germain family causing the d=2 resonance. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≠ 26 → n ≤ 10000 →
  ∃ p < n, p.Prime ∧ Nat.Prime ((p.totient * (n-p).totient)^2+1)

def H2 : Prop := ∀ n : ℕ, 10000 < n →
  let M := fun i : ℕ => i.totient * (n-i).totient
  n / (2*(n.log2+1)^2) < ((range n).filter fun i =>
    let r := ((M i)^2+1).minFac
    i.Prime ∧ n ≤ M i ∧ 2*((M i/2).sqrt)^2 ≠ M i ∧
    (M i-r)^2+1 ≤ r*n.sqrt).card

def H3 : Prop := ∀ n : ℕ, 10000 < n →
  let M := fun i : ℕ => i.totient * (n-i).totient
  ((range n).filter fun i =>
    n ≤ M i ∧ 2*((M i/2).sqrt)^2 ≠ M i ∧
    ∃ d ∈ Icc 1 n.sqrt, (4*M i*d+d^2-4).sqrt^2+4 = 4*M i*d+d^2).card ≤
    n / (2*(n.log2+1)^2)

set_option maxHeartbeats 800000 in
private theorem discr {m t : ℕ} (l : 1 < m) (bad : ¬(m^2+1).Prime)
    (rough : (m-(m^2+1).minFac)^2+1 ≤ (m^2+1).minFac*t) :
    ∃ d ∈ Icc 1 t, (4*m*d+d^2-4).sqrt^2+4 = 4*m*d+d^2 := by
  let r := (m^2+1).minFac
  have hr : r.Prime := Nat.minFac_prime (by nlinarith)
  have rp := hr.pos
  have sq : r^2 ≤ m^2+1 := Nat.minFac_sq_le_self (by nlinarith) bad
  have rm : r ≤ m := by nlinarith
  obtain ⟨s,hs⟩ := Nat.minFac_dvd (m^2+1)
  change m^2+1 = r*s at hs
  let u := m-r
  have mu : m = r+u := by unfold u; omega
  change u^2+1 ≤ r*t at rough
  have key : r*s = r*(m+u)+(u^2+1) := by rw [← hs,mu]; ring
  have ls : m+u < s := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have us : s ≤ m+u+t := by
    apply Nat.le_of_mul_le_mul_left _ rp
    rw [key,mul_add r (m+u) t]
    omega
  let d := s-(m+u)
  have sd : s = m+u+d := by unfold d; omega
  have sum : s+r = 2*m+d := by omega
  have diff : s = r+(s-r) := by omega
  have id : (s-r)^2+4*(m^2+1) = (2*m+d)^2 := by
    rw [hs,← sum]
    conv_rhs => rw [diff]
    conv_lhs => rhs; rw [diff]
    ring
  have eq : (s-r)^2+4 = 4*m*d+d^2 := by nlinarith only [id]
  refine ⟨d,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [← eq,Nat.add_sub_cancel,Nat.sqrt_eq']

theorem main : H1 → H2 → H3 → type_of% @OeisA233549.conjecture_2 := by
  intro low supply errors n hn ne
  by_cases small : n ≤ 10000
  · exact low n hn ne small
  have big := Nat.lt_of_not_ge small
  by_contra miss
  apply not_le_of_gt (supply n big)
  refine le_trans (card_le_card ?_) (errors n big)
  intro i hi
  obtain ⟨h,pr,lb,ns,w⟩ := mem_filter.mp hi
  have bad : ¬((i.totient * (n-i).totient)^2+1).Prime :=
    fun hp => miss ⟨i,mem_range.mp h,pr,hp⟩
  exact mem_filter.mpr ⟨h,lb,ns,discr (lt_of_lt_of_le (show 1 < n by omega) lb) bad w⟩
end OMA.R_OeisA233549_conjecture_2_R2
