import FormalConjectures.OEIS.«69004»

-- Reduction OeisA69004.conjecture1.R2 of Number of times $n^2 + s^2$ is prime for positive integers $s < n$
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! A short Gaussian row sieve with an absolute error of eight.
Stop trial division at n-8. For s^2 <= 16n a composite survivor has
least prime factor among the eight odd numbers in [n-7,n+8].
No two offsets can collide there, by the difference of squares.
No positive uniform lower ratio of a(n) to pi(n) is assumed. -/
namespace OMA.R_OeisA69004_conjecture1_R2
open Finset

private lemma sep {n x y p : ℕ} (hp : p.Prime)
    (hx : p ∣ n^2+x^2) (hy : p ∣ n^2+y^2)
    (h : x+y < p) (lt : x < y) : False := by
  have hd := Nat.dvd_sub hy hx
  rw [Nat.add_sub_add_left, show y^2-x^2 = (y+x)*(y-x) by obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le; rw [Nat.add_sub_cancel_left]; apply Nat.sub_eq_of_eq_add; ring] at hd
  rcases hp.dvd_mul.mp hd with d|d
  · have := Nat.le_of_dvd (by omega : 0 < y+x) d
    omega
  · have := Nat.le_of_dvd (by omega : 0 < y-x) d
    omega

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 65536 → ∃ s ∈ Ico 1 n, (n^2+s^2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 65536 < n → ∃ S : Finset ℕ, 8 < S.card ∧
    ∀ s ∈ S, 0 < s ∧ s^2 ≤ 16*n ∧ n-8 < (n^2+s^2).minFac

theorem main : H1 → H2 → type_of% @OeisA69004.conjecture1 := by
  intro h1 h2 n hn
  suffices w : ∃ s ∈ Ico 1 n, (n^2+s^2).Prime by
    obtain ⟨s,hs,p⟩ := w
    unfold OeisA69004.a
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨s,hs,by rw [if_pos p]; exact Nat.one_pos⟩
  rcases le_or_gt n 65536 with small|big
  · exact h1 n hn small
  obtain ⟨S,sz,cover⟩ := h2 n big
  let f := fun s => (n^2+s^2).minFac
  have lim (s) (hs : s ∈ S) : 3*s < n := by
    have a := (cover s hs).2.1
    by_contra! e
    have b := Nat.pow_le_pow_left e 2
    nlinarith
  have odd (s) (hs : s ∈ S) : f s % 2 = 1 := by
    have a : n-8 < f s := (cover s hs).2.2
    exact (Nat.minFac_prime (show n^2+s^2 ≠ 1 by nlinarith)).eq_two_or_odd.resolve_left
      (show f s ≠ 2 by omega)
  by_contra fail
  apply (not_le_of_gt sz)
  rw [← card_range 8]
  apply card_le_card_of_injOn (fun s => (f s+7-n)/2)
  · intro x hx
    have hs := cover x hx
    have hx' := lim x hx
    have c : ¬ (n^2+x^2).Prime := fun hp => fail ⟨x,mem_Ico.mpr (by omega),hp⟩
    have m : f x ^ 2 ≤ n^2+x^2 := Nat.minFac_sq_le_self (by nlinarith) c
    have le : f x ≤ n+8 := by
      by_contra! h
      nlinarith [hs.2.1]
    apply mem_range.mpr
    dsimp
    omega
  · intro x hx y hy eq
    dsimp only at eq
    have ax : n-8 < f x := (cover x hx).2.2
    have ay : n-8 < f y := (cover y hy).2.2
    have hu := odd x hx
    have hv := odd y hy
    have same : f x = f y := by omega
    have pr : (f x).Prime := Nat.minFac_prime (by nlinarith)
    have dx : f x ∣ n^2+x^2 := Nat.minFac_dvd _
    have dy : f x ∣ n^2+y^2 := same.symm ▸ (show f y ∣ n^2+y^2 from Nat.minFac_dvd _)
    have := lim x hx
    have ly := lim y hy
    rcases lt_trichotomy x y with l|l|l
    · exact (sep pr dx dy (by omega) l).elim
    · exact l
    · exact (sep pr dy dx (by omega) l).elim




end OMA.R_OeisA69004_conjecture1_R2
