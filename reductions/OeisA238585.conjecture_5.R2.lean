import FormalConjectures.OEIS.«238585»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA238585_conjecture_5_R2
open Finset
/-! Short near-diagonal products; the error set allows arbitrary square roots. -/
def H1 : Prop := ∀ n : ℕ, 9 < n → n ≠ 18 → n ≤ 10000 →
  ∃ p : ℕ, p < n ∧ p.Prime ∧
    Nat.Prime (Nat.nth Nat.Prime (p-1)^2 + Nat.nth Nat.Prime (n-1)^2 - 1)

def H2 : Prop := ∀ n : ℕ, 10000 < n →
  let a := Nat.nth Nat.Prime (n-1)
  a.sqrt / 100 < ((Icc 1 a).filter fun b =>
    b^2 ≤ a*a.sqrt ∧ a < (b^2+a^2-1).minFac ∧
    ∃ p ∈ range n, p.Prime ∧ Nat.nth Nat.Prime (p-1) = b).card

def H3 : Prop := ∀ n : ℕ, 10000 < n →
  let a := Nat.nth Nat.Prime (n-1)
  ((Icc 1 a).filter fun b => b^2 ≤ a*a.sqrt ∧
    ∃ r ∈ Ioc a (a+a.sqrt), ∃ s ∈ Ioc a (a+a.sqrt),
      r.Prime ∧ s.Prime ∧ b^2+a^2 = r*s+1).card ≤ a.sqrt / 100

private theorem box {a v : ℕ} (ha : 2 ≤ a) (l : a^2 ≤ v)
    (u : v ≤ a^2+a*a.sqrt) (rough : a < v.minFac) (bad : ¬ v.Prime) :
    ∃ r ∈ Ioc a (a+a.sqrt), ∃ s ∈ Ioc a (a+a.sqrt), r.Prime ∧ s.Prime ∧ v=r*s := by
  let r := v.minFac
  have hv : 1 < v := by nlinarith
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have sq : r^2 ≤ v := Nat.minFac_sq_le_self (by omega) bad
  obtain ⟨s,e⟩ := Nat.minFac_dvd v
  change v = r*s at e
  change a < r at rough
  have rs : r ≤ s := by nlinarith
  have su : s ≤ a+a.sqrt := by
    by_contra! h
    nlinarith
  have hs : s.Prime := by
    by_contra h
    have sd : s ∣ v := by rw [e]; exact dvd_mul_left _ _
    have lr : r ≤ s.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
        ((Nat.minFac_dvd s).trans sd)
    have le : r^2 ≤ s := (Nat.pow_le_pow_left lr 2).trans (Nat.minFac_sq_le_self (by omega) h)
    nlinarith [Nat.sqrt_le_self a]
  exact ⟨r,mem_Ioc.mpr ⟨rough,rs.trans su⟩,s,mem_Ioc.mpr ⟨by omega,su⟩,hr,hs,e⟩

theorem main : H1 → H2 → H3 → type_of% @OeisA238585.conjecture_5 := by
  intro low supply bound n hn ne
  by_cases small : n ≤ 10000
  · exact low n hn ne small
  have big := Nat.lt_of_not_ge small
  let a := Nat.nth Nat.Prime (n-1)
  have ha : 2 ≤ a := (Nat.prime_nth_prime _).two_le
  by_contra miss
  apply not_le_of_gt (supply n big)
  refine le_trans (card_le_card ?_) (bound n big)
  intro b hb
  obtain ⟨bi,w,t,p,pi,hp,ep⟩ := mem_filter.mp hb
  have bp : 1 ≤ b := (mem_Icc.mp bi).1
  have bb : 0 < b^2 := by positivity
  have bad : ¬ (b^2+a^2-1).Prime := by
    intro h
    exact miss ⟨p,mem_range.mp pi,hp,by rw [ep]; exact h⟩
  change b^2 ≤ a*a.sqrt at w
  obtain ⟨r,ri,s,si,pr,ps,e⟩ := box ha (v:=b^2+a^2-1) (by omega)
    (by omega) t bad
  exact mem_filter.mpr ⟨bi,w,r,ri,s,si,pr,ps,by change b^2+a^2 = r*s+1; omega⟩
end OMA.R_OeisA238585_conjecture_5_R2
