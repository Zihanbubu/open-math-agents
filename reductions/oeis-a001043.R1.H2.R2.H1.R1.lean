import OMAReductions.R_oeis_a001043_R1_H2_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a001043_R1_H2_R2_H1_R1
open Finset OMA.S_oeis_a001043
open scoped Classical
noncomputable section

/- For a common denominator L the weight of b is L/b. The four seed
   weights cover [3,13]; each weight at most the current interval length
   extends it without holes. The large-denominator chain only has to
   bridge to the largest weight of the bulk, not cover the target.
   The tail divergence theorem of @pRizz in the parent motivates H1. -/
private def seed : Finset ℕ := {1,3,5,7}
private def valid (L w : ℕ) := 0 < w ∧ w ∣ L ∧ ∃ k, L / w = primeBlockSum 3 k

private def covers (s : Finset ℕ) (h : ℕ) :=
  ∀ t : ℕ, 3 ≤ t → t ≤ h → ∃ u ⊆ s, ∑ w ∈ u, w = t

private lemma start : covers seed 13 := by
  have cert : ∀ t : Fin 14, 3 ≤ t.val →
      ∃ u ∈ seed.powerset, ∑ w ∈ u, w = t.val := by decide +kernel
  intro t ht hh
  obtain ⟨u,hu,e⟩ := cert ⟨t, by omega⟩ ht
  exact ⟨u, mem_powerset.mp hu, e⟩

private lemma extend {s : Finset ℕ} {h w : ℕ} (hc : covers s h)
    (hn : w ∉ s) (hw : w+2 ≤ h) : covers (insert w s) (h+w) := by
  intro t ht hh
  by_cases hl : t ≤ h
  · obtain ⟨u,hu,e⟩ := hc t ht hl
    exact ⟨u, hu.trans (subset_insert _ _), e⟩
  obtain ⟨u,hu,e⟩ := hc (t-w) (by omega) (by omega)
  refine ⟨insert w u, insert_subset_insert w hu, ?_⟩
  rw [sum_insert (fun a => hn (hu a)), e]
  omega

private lemma chain (T : Finset ℕ)
    (h : ∀ w ∈ T, 7 < w ∧ w ≤ 11 + ∑ v ∈ T.filter (· < w), v) :
    covers (seed ∪ T) (13 + ∑ w ∈ T, w) := by
  induction T using Finset.induction_on_max with
  | empty => simpa using start
  | insert w s hs ih =>
    have hn : w ∉ s := fun a => lt_irrefl w (hs w a)
    obtain ⟨ha,hb⟩ := h w (mem_insert_self _ _)
    rw [filter_insert, if_neg (lt_irrefl w), filter_true_of_mem hs] at hb
    have hc := ih (by
      intro v hv
      have h' := h v (mem_insert_of_mem hv)
      rw [filter_insert, if_neg (not_lt.mpr (hs v hv).le)] at h'
      exact h')
    have hw : w ∉ seed := by simp [seed]; omega
    rw [union_insert, sum_insert hn, show 13+(w+∑ i ∈ s, i) = (13+∑ i ∈ s, i)+w by omega]
    exact extend hc (by simp [hw,hn]) (by omega)

private lemma bulk (T U : Finset ℕ) (c : ℕ) (hc : covers T (13 + c))
    (h : ∀ v ∈ U, v ∉ T ∧ v ≤ 11 + c) :
    covers (T ∪ U) ((13 + c) + ∑ w ∈ U, w) := by
  induction U using Finset.induction_on with
  | empty => simpa using hc
  | @insert w s hn ih =>
    obtain ⟨ha,hb⟩ := h w (mem_insert_self _ _)
    have h' := ih fun v hv => h v (mem_insert_of_mem hv)
    rw [union_insert, sum_insert hn, add_comm w, ← add_assoc]
    exact extend h' (by simp [ha,hn]) (by omega)

private lemma invWeight {L w : ℕ} (hl : 0 < L) (hw : w ∣ L) :
    L / (L / w) = w := by
  have e := Nat.div_mul_cancel hw
  have hp : 0 < L/w := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at e; omega)
  calc
    _ = (L/w*w)/(L/w) := by rw [e]
    _ = w := Nat.mul_div_cancel_left _ hp

private lemma weights_inj {L : ℕ} {s : Finset ℕ} (hl : 0 < L)
    (hs : ∀ w ∈ s, w ∣ L) : Set.InjOn (fun w => L/w) ↑s := by
  intro x hx y hy e
  change L/x = L/y at e
  exact (invWeight hl (hs x hx)).symm.trans ((congrArg (L / ·) e).trans (invWeight hl (hs y hy)))

private lemma convertSum {L : ℕ} {s : Finset ℕ} (hl : 0 < L)
    (hs : ∀ w ∈ s, valid L w) :
    HasPrimeBlockExpansion 3 (((∑ w ∈ s, w : ℕ) : ℚ) / L) := by
  refine ⟨s.image (L / ·), ?_, ?_⟩
  · intro b hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    have ht := hs w hw
    have e := Nat.div_mul_cancel ht.2.1
    exact ⟨Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at e; omega),ht.2.2⟩
  rw [sum_image (weights_inj hl (fun w hw => (hs w hw).2.1)), Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro w hw
  have e : ((L/w : ℕ) : ℚ)*w = L := by exact_mod_cast Nat.div_mul_cancel (hs w hw).2.1
  have hL : (L : ℚ) ≠ 0 := by positivity
  have hd : ((L/w : ℕ) : ℚ) ≠ 0 := by intro hz; rw [hz,zero_mul] at e; exact hL e.symm
  rw [div_eq_div_iff hd hL, one_mul, mul_comm]; exact e.symm

def H1 : Prop := ∀ A : ℕ, ∃ S : Finset ℕ,
  (∀ b ∈ S, A ≤ b ∧ Odd b ∧ ∃ k, b = primeBlockSum 3 k) ∧
  ∀ L : ℕ, 0 < L → (∀ b ∈ S, b ∣ L) → L ≤ ∑ b ∈ S, L / b

def H2 : Prop := ∀ d : ℕ, 0 < d → Odd d → ∀ S : Finset ℕ,
  (∀ b ∈ S, 100*d ≤ b ∧ Odd b) →
  ∃ L : ℕ, ∃ T : Finset ℕ, 3*d ≤ L ∧ d ∣ L ∧
    (∀ w ∈ seed ∪ T, valid L w) ∧
    (∀ w ∈ T, 7 < w ∧ w ≤ 11 + ∑ v ∈ T.filter (· < w), v) ∧
    (∀ b ∈ S, b ∣ L ∧ 7 < L/b ∧ L/b ∉ T ∧ L/b ≤ 11 + ∑ w ∈ T, w)

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H2_R2.H1 := by
  intro h1 h2 q hq hq' hodd
  have hd := q.den_pos
  obtain ⟨S,hS,hMass⟩ := h1 (100*q.den)
  obtain ⟨L,T,hL,hdiv,hv,hT,hb⟩ := h2 q.den hd hodd S
    (fun b h => ⟨(hS b h).1,(hS b h).2.1⟩)
  have hl : 0 < L := by omega
  have hdv := fun b h => (hb b h).1
  let U := S.image (L / ·)
  have hsum : L ≤ ∑ w ∈ U, w := by
    unfold U
    rw [sum_image (weights_inj hl hdv)]
    exact hMass L hl hdv
  have hc := chain T hT
  have hfin := bulk (seed ∪ T) U (∑ w ∈ T, w) hc (by
    intro v hv'
    obtain ⟨b,h,rfl⟩ := mem_image.mp hv'
    obtain ⟨_,h7,hn,hu⟩ := hb b h
    exact ⟨by simp [seed,hn]; omega,hu⟩)
  let t := q.num.toNat * (L / q.den)
  have hp := Rat.num_pos.mpr hq
  have e : (t : ℚ) / L = q := by
    have ec : (q.den : ℚ) * ((L/q.den : ℕ) : ℚ) = L := by
      exact_mod_cast Nat.mul_div_cancel' hdiv
    rw [div_eq_iff (by positivity : (L : ℚ) ≠ 0)]
    unfold t
    have en : (q.num.toNat : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hp.le
    rw [Nat.cast_mul, en, ← ec]
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have ht : 3 ≤ t := by
    have hu : 3 ≤ L/q.den := (Nat.le_div_iff_mul_le hd).mpr hL
    exact hu.trans (Nat.le_mul_of_pos_left _ (by omega))
  have ht' : t ≤ L := by
    rw [← e, div_le_iff₀ (by positivity : (0 : ℚ) < L),one_mul] at hq'
    exact_mod_cast hq'
  obtain ⟨u,hu,et⟩ := hfin t ht (by omega)
  rw [← e, ← et]
  apply convertSum hl
  intro v ha
  rcases mem_union.mp (hu ha) with h|h
  · exact hv v h
  obtain ⟨b,hb',rfl⟩ := mem_image.mp h
  have hw := hdv b hb'
  refine ⟨by have := (hb b hb').2.1; omega, ⟨b,(Nat.div_mul_cancel hw).symm⟩, ?_⟩
  rw [invWeight hl hw]
  exact (hS b hb').2.2

end
end OMA.R_oeis_a001043_R1_H2_R2_H1_R1

