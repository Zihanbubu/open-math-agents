import FormalConjectures.OEIS.«228624»

-- Reduction OeisA228624.conjecture_2.R2 of Determinant of square/cube sum matrix — conjecture 2
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Large simple prime divisors and the common content of principal
cofactors. No inverse, pivot hypothesis on a preceding order, or modular
determinant of the target is assumed. The finite range is within the
experimental scan of gabrielmontufar (note 1495297). -/
namespace OMA.R_OeisA228624_conjecture_2_R2
open Matrix

private def A (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
  if ∃ m ≤ i.val+j.val+2, m^3=i.val+j.val+2 then 1 else 0

private lemma rigidity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (sym : Mᵀ = M) (h : M.det=0) (i j : Fin n) (ne : M.adjugate i i ≠ 0) :
    M.adjugate i i * M.adjugate j j = M.adjugate i j ^ 2 := by
  let v (t : Fin n) := fun k => M.adjugate k t
  have ker (t : Fin n) : M *ᵥ v t = 0 := by
    ext k
    change (M * M.adjugate) k t = 0
    rw [mul_adjugate,h,zero_smul]
    rfl
  let w := M.adjugate i i • v j - M.adjugate i j • v i
  have kw : M *ᵥ w = 0 := by
    unfold w
    rw [mulVec_sub,mulVec_smul,mulVec_smul,ker,ker,smul_zero,smul_zero,sub_zero]
  have wi : w i = 0 := by simp [w,v,mul_comm]
  let B := M.updateRow i (Pi.single i 1)
  have bw : B *ᵥ w = 0 := by
    unfold B
    rw [updateRow_mulVec,kw,single_dotProduct,wi,one_mul]
    ext k
    by_cases e : k=i <;> simp [e]
  have z := congrArg (fun x => B.adjugate *ᵥ x) bw
  change B.adjugate *ᵥ (B *ᵥ w) = B.adjugate *ᵥ 0 at z
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at z
  have nz : B.det ≠ 0 := by rw [adjugate_apply] at ne; exact ne
  have wj : w j = 0 := by
    have t : B.det * w j = 0 := congrFun z j
    exact (mul_eq_zero.mp t).resolve_left nz
  have s : M.adjugate j i = M.adjugate i j := by
    change M.adjugateᵀ i j = _
    rw [adjugate_transpose,sym]
  change M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i = 0 at wj
  rw [s,←sq] at wj
  exact sub_eq_zero.mp wj

def H1 : Prop := ∀ n : ℕ, 176<n → n≤512 → OeisA228624.b n ≠ 0
def H2 : Prop := ∀ n : ℕ, 512<n → ∃ (i : Fin n) (p : ℤ), Prime p ∧ (n:ℤ)<p ∧
  p ∣ (A n).adjugate i i ∧ ¬ p^2 ∣ (A n).adjugate i i
def H3 : Prop := ∀ n : ℕ, 512<n → ∀ p : ℤ, Prime p → (n:ℤ)<p →
  ∃ j : Fin n, ¬ p ∣ (A n).adjugate j j

theorem main : H1 → H2 → H3 → type_of% @OeisA228624.conjecture_2 := by
  intro seed simple content n hn
  by_cases h : n≤512
  · exact seed n hn h
  have big := lt_of_not_ge h
  obtain ⟨i,p,pr,hp,d,one⟩ := simple n big
  obtain ⟨j,b⟩ := content n big p pr hp
  have sym : (A n)ᵀ = A n := by
    ext x y
    simp [A,add_comm y.val x.val]
  intro zero
  have nonzero : (A n).adjugate i i ≠ 0 := by
    intro e
    apply one
    rw [e]
    exact dvd_zero _
  have rel := rigidity (A n) sym zero i j nonzero
  have t : p ∣ (A n).adjugate i j :=
    pr.dvd_of_dvd_pow (rel ▸ dvd_mul_of_dvd_left d ((A n).adjugate j j) :
      p ∣ (A n).adjugate i j ^ 2)
  have a := pow_dvd_pow_of_dvd t 2
  rw [←rel] at a
  exact one ((pr.pow_dvd_of_dvd_mul_right 2 b) a)

end OMA.R_OeisA228624_conjecture_2_R2
