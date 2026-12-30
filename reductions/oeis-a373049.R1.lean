import OMAStatements.S_oeis_a373049

-- Reduction oeis-a373049.R1 of A373049: Integers k such that the product of the nonzero digits of the k-th Fibonacci number (A000045) is a perfect power.
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
It suffices to control two quadratic statistics. On the dyadic index
interval [N,2N) first pool by the parities at 2,3,5, forgetting 7.
The first statistic measures collisions in this projection. The
second measures cancellation of the 7-sign within the eight pools.
Neither hypothesis singles out any of the sixteen possible classes.

The bounds have slack around the uniform heuristics 1/8 and 0. The
sum is less than 2/15, which forces every class to occur by the
second moment inequality below. We use only the trivial class and
reconstruct a square root digit by digit. No distribution statement
for Fibonacci numbers is being assumed as an established result.
-/

private abbrev Pool := Fin 2 × Fin 2 × Fin 2
private abbrev Color := Pool × Fin 2

private def label (s : List ℕ) : Pool :=
  (Fin.ofNat 2 (s.count 2 + s.count 6 + s.count 8), Fin.ofNat 2 (s.count 3 + s.count 6), Fin.ofNat 2 (s.count 5))

private def mask20 (s : List ℕ) : Color := (label s, Fin.ofNat 2 (s.count 7))

private theorem factor20 (s : List ℕ) (h : ∀ d ∈ s, d < 10) :
    (s.filter (fun d => d ≠ 0)).prod =
      2^(s.count 2 + 2*s.count 4 + s.count 6 + 3*s.count 8) *
      3^(s.count 3 + s.count 6 + 2*s.count 9) * 5^s.count 5 * 7^s.count 7 := by
  induction s with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have e := ih fun d hd => h d (by simp [hd])
    simp [Nat.mul_add,pow_add] at e
    interval_cases a <;>
      simp [List.count_cons,e, Nat.mul_add, pow_add] <;> ring

private theorem found20 (s : List ℕ) (h : ∀ d ∈ s, d < 10) (z : mask20 s = 0) :
    ∃ a : ℕ, a^2 = (s.filter (fun d => d ≠ 0)).prod := by
  have a : (s.count 2 + s.count 6 + s.count 8) % 2 = 0 :=
    congrArg (fun v : Color => v.1.1.val) z
  have b : (s.count 3 + s.count 6) % 2 = 0 :=
    congrArg (fun v : Color => v.1.2.1.val) z
  have c : s.count 5 % 2 = 0 := congrArg (fun v : Color => v.1.2.2.val) z
  have d : s.count 7 % 2 = 0 := congrArg (fun v : Color => v.2.val) z
  rw [factor20 s h]
  let x := s.count 2 + 2*s.count 4 + s.count 6 + 3*s.count 8
  let y := s.count 3 + s.count 6 + 2*s.count 9
  refine ⟨2^(x/2) * 3^(y/2) * 5^(s.count 5/2) * 7^(s.count 7/2),?_⟩
  simp only [mul_pow, ← pow_mul]
  rw [show x/2*2=x by unfold x; omega,show y/2*2=y by unfold y; omega,
      show s.count 5 /2*2=s.count 5 by omega, show s.count 7/2*2=s.count 7 by omega]

private theorem full20 (N : ℕ) (hN : 0 < N) (f : ℕ → Color)
    (h : 1000 * (∑ i : Pool,
      (∑ k ∈ Finset.range N, if (f k).1 = i then (1:ℤ) else 0)^2) ≤ 129 * (N:ℤ)^2)
    (h' : 1000 * (∑ i : Pool,
      (∑ k ∈ Finset.range N, if (f k).1 = i then
        (if (f k).2 = 0 then (1:ℤ) else -1) else 0)^2) ≤ 3 * (N:ℤ)^2)
    (t : Color) : ∃ k < N, f k = t := by
  classical
  let v := fun i : Color => ∑ k ∈ Finset.range N, if f k = i then (1:ℤ) else 0
  have tot : ∑ i : Color, v i = N := by
    unfold v
    rw [Finset.sum_comm]
    simp
  have one (i : Pool) (k : ℕ) :
      ((if f k = (i,0) then (1:ℤ) else 0) + (if f k = (i,1) then 1 else 0) =
        if (f k).1 = i then 1 else 0) ∧
      ((if f k = (i,0) then (1:ℤ) else 0) - (if f k = (i,1) then 1 else 0) =
        if (f k).1 = i then (if (f k).2 = 0 then 1 else -1) else 0) := by
    obtain ⟨p,b⟩ := f k
    fin_cases b <;> by_cases e : p = i <;> norm_num [e]
  have two (i : Pool) :
      (v (i,0) + v (i,1)) = (∑ k ∈ Finset.range N, if (f k).1 = i then (1:ℤ) else 0) ∧
      (v (i,0) - v (i,1)) = (∑ k ∈ Finset.range N, if (f k).1 = i then
        (if (f k).2 = 0 then (1:ℤ) else -1) else 0) := by
    unfold v
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact ⟨Finset.sum_congr rfl fun k _ => (one i k).1,
      Finset.sum_congr rfl fun k _ => (one i k).2⟩
  have energy : 2000 * (∑ i : Color, v i ^ 2) ≤ 132 * (N:ℤ)^2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    simp_rw [← (two _).1] at h
    simp_rw [← (two _).2] at h'
    have pair (i : Pool) : v (i,0)^2 + v (i,1)^2 + (v (i,0)^2 + v (i,1)^2) =
        (v (i,0) + v (i,1))^2 + (v (i,0) - v (i,1))^2 := by ring
    have step := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pair i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun i => (v (i,0) + v (i,1))^2)] at step
    linarith
  by_contra! hn
  have z : v t = 0 := Finset.sum_eq_zero fun k hk => if_neg (hn k (Finset.mem_range.mp hk))
  have var := Finset.single_le_sum (f := fun i => (15*v i - (N:ℤ))^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ t)
  have quad (i : Color) : (15*v i - (N:ℤ))^2 =
      225 * v i^2 - 30 * (N:ℤ) * v i + (N:ℤ)^2 := by ring
  simp_rw [quad] at var
  rw [z,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,tot] at var
  have card : Fintype.card Color = 16 := by simp [Color,Pool]
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at var
  have pos : 0 < (N:ℤ)^2 := by positivity
  norm_num at var
  linarith


namespace OMA.R_oeis_a373049_R1

def H1 : Prop :=
  let key := fun k : ℕ =>
    let s := Nat.digits 10 (Nat.fib k)
    ((Fin.ofNat 2 (s.count 2 + s.count 6 + s.count 8)),
     (Fin.ofNat 2 (s.count 3 + s.count 6)), (Fin.ofNat 2 (s.count 5)))
  ∀ B : ℕ, ∃ N > B,
    1000 * (∑ i : Fin 2 × Fin 2 × Fin 2,
      (∑ k ∈ Finset.range N, if key (N+k) = i then (1:ℤ) else 0)^2) ≤ 129 * (N:ℤ)^2

def H2 : Prop :=
  let key := fun k : ℕ =>
    let s := Nat.digits 10 (Nat.fib k)
    ((Fin.ofNat 2 (s.count 2 + s.count 6 + s.count 8)),
     (Fin.ofNat 2 (s.count 3 + s.count 6)), (Fin.ofNat 2 (s.count 5)))
  let bit := fun k : ℕ => (Fin.ofNat 2 ((Nat.digits 10 (Nat.fib k)).count 7))
  ∃ B : ℕ, ∀ N > B,
    1000 * (∑ i : Fin 2 × Fin 2 × Fin 2,
      (∑ k ∈ Finset.range N, if key (N+k) = i then
        (if bit (N+k) = 0 then (1:ℤ) else -1) else 0)^2) ≤ 3 * (N:ℤ)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373049.main := by
  intro h₁ h₂ hfin
  obtain ⟨M,hM⟩ := Set.Finite.bddAbove hfin
  obtain ⟨B,hB⟩ := h₂
  obtain ⟨N,hN,h⟩ := h₁ (M+B)
  obtain ⟨k,hk,e⟩ := full20 N (by omega)
    (fun k => mask20 (Nat.digits 10 (Nat.fib (N+k)))) h (hB N (by omega)) 0
  obtain ⟨a,ha⟩ := found20 _ (fun d hd => Nat.digits_lt_base (by decide : 1 < 10) hd) e
  have le : N+k ≤ M := hM (show N+k ∈ {j : ℕ | ∃ a b : ℕ, 2 ≤ b ∧
    a ^ b = ((Nat.digits 10 (Nat.fib j)).filter (fun d => d ≠ 0)).prod} from ⟨a,2,le_rfl,ha⟩)
  omega

end OMA.R_oeis_a373049_R1
