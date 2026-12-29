import OMAReductions.R_oeis_a275489_R1_H2_R1

-- Reduction oeis-a275489.R1.H2.R1.H2.R1 of step oeis-a275489.R1.H2.R1.H2
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A275489; Lean statement by Sudharsan Rajendiran.
-- The prime fibre argument is an elementary necessary condition on a minimal
-- cover, not a claim of novelty about covering systems.

namespace OMA.R_oeis_a275489_R1_H2_R1_H2_R1

open OMA.S_oeis_a275489 Finset

/-- A subcover with a restriction simultaneously at every prime power.
For p dividing its period M at least p members carry the full p-part. -/
def H1 : Prop := ∀ (n : ℕ) (D : Fin n → ℕ) (r : Fin n → ℤ), (∀ i, 0 < D i) →
    (∀ x : ℤ, ∃ i, x ≡ r i [ZMOD (D i : ℤ)]) →
    ∃ J : Finset (Fin n), (∀ x : ℤ, ∃ i ∈ J, x ≡ r i [ZMOD (D i : ℤ)]) ∧
      ∀ p : ℕ, p.Prime → p ∣ J.lcm D →
        p ≤ (J.filter (fun i => ¬ D i ∣ J.lcm D / p)).card

/-- Open. Find a missed point just for supports surviving all the
prime restrictions, with the period recomputed on the support itself. -/
def H2 : Prop := ∀ n : ℕ, 301 < n →
    let D : Fin n → ℕ := fun i => 2*i.val+3
    ∀ (J : Finset (Fin n)) (r : Fin n → ℤ),
    (∀ p : ℕ, p.Prime → p ∣ J.lcm D →
        p ≤ (J.filter (fun i => ¬ D i ∣ J.lcm D / p)).card) →
    ∃ x : ℤ, ∀ i ∈ J, ¬ x ≡ r i [ZMOD (D i : ℤ)]

/-- Two hits at offsets less than p would make the modulus divide
the fibre step: take the gcd of T*p and T times the offset difference. -/
theorem no_repeat {d T p a b : ℕ} (hp : p.Prime) (hd : d ∣ T*p)
    (ht : ¬ d ∣ T) (ha : a < p) (hb : b < p)
    (e : T*a ≡ T*b [MOD d]) : a = b := by
  have aux (u v : ℕ) (hu : u < v) (hv : v < p)
      (h : T*u ≡ T*v [MOD d]) : False := by
    have hdif := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left T hu.le)).mp h
    rw [← Nat.mul_sub] at hdif
    have cop : p.Coprime (v-u) :=
      hp.coprime_iff_not_dvd.mpr fun dv => by
        have := Nat.le_of_dvd (show 0 < v-u by omega) dv
        omega
    have z := Nat.dvd_gcd hd hdif
    rw [Nat.gcd_mul_left, cop.gcd_eq_one, mul_one] at z
    exact ht z
  rcases lt_trichotomy a b with l|l|l
  · exact (aux a b l hb e).elim
  · exact l
  · exact (aux b a l ha e.symm).elim

theorem extract : H1 := by
  classical
  intro n D r pos cover
  let C := fun S : Finset (Fin n) => ∀ x : ℤ, ∃ i ∈ S, x ≡ r i [ZMOD (D i : ℤ)]
  let allC := univ.filter C
  have full : (univ : Finset (Fin n)) ∈ allC := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x
    obtain ⟨i,h⟩ := cover x
    exact ⟨i,mem_univ _,h⟩
  obtain ⟨J,hJ,hmin⟩ := exists_min_image allC card ⟨_,full⟩
  have cj : C J := (mem_filter.mp hJ).2
  refine ⟨J,cj,?_⟩
  intro p hp hdiv
  let M := J.lcm D
  let T := M/p
  have hM : 0 < M := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (pos i).ne')
  have short : T < M := Nat.div_lt_self hM hp.one_lt
  have prod : T*p = M := Nat.div_mul_cancel hdiv
  let fixed := J.filter (fun i => D i ∣ T)
  have smaller : fixed ⊂ J := by
    apply filter_ssubset.mpr
    by_contra! bad
    have dv : M ∣ T := lcm_dvd bad
    have htp : 0 < T := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at prod; omega)
    exact short.not_ge (Nat.le_of_dvd htp dv)
  have gap : ¬ C fixed := by
    intro cf
    exact (card_lt_card smaller).not_ge (hmin fixed (mem_filter.mpr ⟨mem_univ _, cf⟩))
  unfold C at gap
  push Not at gap
  obtain ⟨x,hx⟩ := gap
  choose g hg hit using fun t : ℕ => cj (x + ((T*t : ℕ) : ℤ))
  have moving (t : ℕ) : ¬ D (g t) ∣ T := by
    intro hd
    have dv : (D (g t) : ℤ) ∣ ((T*t : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hd _)
    have he := (Int.ModEq.add_left x dv.zero_modEq_int).trans (hit t)
    exact hx (g t) (mem_filter.mpr ⟨hg t,hd⟩) (by simpa using he)
  have uniq : Set.InjOn g (range p) := by
    intro a ha b hb eq
    have h₁ := hit a
    rw [eq] at h₁
    have h₂ := Int.ModEq.add_left_cancel' x (h₁.trans (hit b).symm)
    have dv : D (g b) ∣ T*p := by rw [prod]; exact dvd_lcm (hg b)
    exact no_repeat hp dv (moving b) (mem_range.mp ha) (mem_range.mp hb)
      (Int.natCast_modEq_iff.mp h₂)
  have inj := card_le_card_of_injOn (s := range p)
    (t := J.filter (fun i => ¬ D i ∣ T)) g
    (fun t _ => mem_filter.mpr ⟨hg t,moving t⟩) uniq
  rw [card_range] at inj
  exact inj

theorem main : H1 → H2 → OMA.R_oeis_a275489_R1_H2_R1.H2 := by
  intro sieve avoid n hn
  let D : Fin n → ℕ := fun i => 2*i.val+3
  let P := univ.lcm D
  have pos (i : Fin n) : 0 < D i := by dsimp [D]; omega
  have pp : 0 < (P : ℤ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (show P ≠ 0 from
      lcm_ne_zero_iff.mpr fun i _ => (pos i).ne'))
  refine ⟨P, ?_⟩
  rintro L ⟨r,s,h⟩
  by_contra! lng
  have long : (P : ℤ) < L := by exact_mod_cast lng
  have glob (x : ℤ) : ∃ i, x ≡ r i [ZMOD (D i : ℤ)] := by
    let y := (x-s) % (P : ℤ)
    have hy : 0 ≤ y := Int.emod_nonneg _ pp.ne'
    have lt : y < P := Int.emod_lt_of_pos _ pp
    obtain ⟨i,hi⟩ := h (s+y) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have e : s + y ≡ x [ZMOD (P : ℤ)] := by
      simpa [y] using (Int.mod_modEq (x-s) (P : ℤ)).add_left s
    have dv : (D i : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_lcm (mem_univ i))
    exact ⟨i, (e.symm.of_dvd dv).trans (by simpa [D] using hi)⟩
  obtain ⟨J,cj,rich⟩ := sieve n D r pos glob
  obtain ⟨x,hx⟩ := avoid n hn J r rich
  obtain ⟨i,hi,hit⟩ := cj x
  exact hx i hi hit

end OMA.R_oeis_a275489_R1_H2_R1_H2_R1
