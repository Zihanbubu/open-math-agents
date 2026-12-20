import OMAReductions.R_oeis_a083125_R2
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a083125_R2_H1_R1
open OMA.S_oeis_a083125

open Finset Filter
open scoped Classical

/-- Arbitrarily good square-root-scale coverage of finite boxes by finite prefixes.
There is no bound on the waiting time. -/
def H1 : Prop :=
  ∀ a, IsA083125 a → ∀ L : ℕ, 0 < L → ∀ᶠ m : ℕ in atTop,
    let B := (range (10^(2*m+1))).filter fun y => y%10 = 1
    ∃ N : ℕ, L * (B \ (range N).image a).card ≤ 10^m

/-- Purely arithmetic partner count. Proved below by tuning the outer digits. -/
def H2 : Prop :=
  ∀ x : ℕ, x%10 = 1 → ∃ C : ℕ, 0 < C ∧ ∃ᶠ m : ℕ in atTop,
    let B := (range (10^(2*m+1))).filter fun y => y%10 = 1
    10^m ≤ C * (B.filter fun y => IsPalindrome (y*x)).card

/-- Quantitative version of the greedy forcing in @nixhound's R2. -/
theorem few {a : ℕ → ℕ} (ha : IsA083125 a) {x : ℕ} (hx : 0 < x)
    (miss : x ∉ Set.range a) (N : ℕ) (B : Finset ℕ) :
    (B.filter fun y => IsPalindrome (y*x)).card ≤
      (B \ (range N).image a).card + (x-1) := by
  let I := (range N).filter fun i => IsPalindrome (a i*x)
  have hI : I.card ≤ x-1 := by
    have h : I.card ≤ (Ico 1 x).card := by
      refine card_le_card_of_injOn (fun i => a (i+1)) ?_ ?_
      · intro i hi
        have hpal := (mem_filter.mp hi).2
        have hsmall : a (i+1) ≤ x := (ha.2 i).2 ⟨hx,fun j _ h => miss ⟨j,h⟩,hpal⟩
        have hne : a (i+1) ≠ x := fun h => miss ⟨i+1,h⟩
        exact mem_Ico.mpr ⟨(ha.2 i).1.1,lt_of_le_of_ne hsmall hne⟩
      · intro i hi j hj he
        exact Nat.succ.inj (OMA.R_oeis_a083125_R2.distinct ha he)
    simpa using h
  have hsub : (B.filter fun y => IsPalindrome (y*x)) ⊆
      (B \ (range N).image a) ∪ I.image a := by
    intro y hy
    obtain ⟨hb,hp⟩ := mem_filter.mp hy
    by_cases h : y ∈ (range N).image a
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩,rfl⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans hI) _))

theorem main : H1 → H2 → OMA.R_oeis_a083125_R2.H1 := by
  intro hcov har a ha
  refine ⟨1,by decide,0,?_⟩
  intro x hx hx1
  rw [pow_one] at hx1
  by_contra hmiss
  obtain ⟨C,hC,hfreq⟩ := har x hx1
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hcov a ha (2*C) (by omega))
  obtain ⟨m,hm,hlo⟩ := frequently_atTop.1 hfreq (max T (2*C*(x-1)))
  obtain ⟨N,hN⟩ := hT m (by omega)
  let B := (range (10^(2*m+1))).filter fun y => y%10 = 1
  have hup := Nat.mul_le_mul_left (2*C) (few ha hx hmiss N B)
  rw [Nat.mul_add, mul_assoc 2 C ((B.filter _).card)] at hup
  have hpow : m < 10^m := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide) _)
  change 10^m ≤ C * (B.filter fun y => IsPalindrome (y*x)).card at hlo
  change 2*C * (B \ (range N).image a).card ≤ 10^m at hN
  omega

/-- One copy of 1 followed by h-1 zeros per layer, on each side.
The two newly placed ones each contribute 1 modulo x. -/
theorem layers {x h t : ℕ} (hh : 0 < h) (hp : 10^h ≡ 1 [MOD x])
    (w : List ℕ) (hw : w.length = 2*(t*h)+1) (r : ℕ) :
    let u := (List.replicate r (1 :: List.replicate (h-1) (0 : ℕ))).flatten
    u.length = r*h ∧ (∀ a ∈ u, a < 10) ∧
    Nat.ofDigits 10 (u ++ w ++ u.reverse) ≡ Nat.ofDigits 10 w + 2*r [MOD x] := by
  let p := 1 :: List.replicate (h-1) (0 : ℕ)
  have hlen : p.length=h := by simp [p]; omega
  have hsmall : ∀ a ∈ p, a < 10 := by
    simp [p]
  have hv : Nat.ofDigits 10 p = 1 := by simp [p,Nat.ofDigits_cons,Nat.ofDigits_replicate_zero]
  have hr : Nat.ofDigits 10 p.reverse = 10^(h-1) := by
    simp [p,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,Nat.ofDigits_cons]
  induction r with
  | zero => simp; rfl
  | succ r ih =>
    let u := (List.replicate r p).flatten
    obtain ⟨hu,hd,hm⟩ := ih
    change u.length=r*h at hu
    let v := u ++ w ++ u.reverse
    change Nat.ofDigits 10 v ≡ Nat.ofDigits 10 w + 2*r [MOD x] at hm
    have he : (p.length+v.length)+(h-1) = h*(2+2*r+2*t) := by
      simp only [v,List.length_append,List.length_reverse,hu,hw,hlen]
      rw [show h*(2+2*r+2*t) = h+h+2*(r*h)+2*(t*h) by ring]
      omega
    simp only [List.replicate_succ,List.flatten_cons]
    change (p ++ u).length = _ ∧ (∀ a ∈ p ++ u, a < 10) ∧ _
    refine ⟨by rw [List.length_append,hlen,hu,Nat.succ_mul,add_comm],?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hsmall _ ha
      · exact hd _ ha
    · change Nat.ofDigits 10 (p ++ u ++ w ++ (p ++ u).reverse) ≡ _ [MOD x]
      rw [show p ++ u ++ w ++ (p ++ u).reverse = (p ++ v) ++ p.reverse by
        simp [v,List.append_assoc]]
      rw [Nat.ofDigits_append,Nat.ofDigits_append,List.length_append,hv,hr,← pow_add,he,pow_mul,hlen]
      have hl := ((Nat.ModEq.refl 1).add (hp.mul hm)).add (hp.pow (2+2*r+2*t))
      simpa only [one_mul,one_pow,Nat.mul_succ,show (2:ℕ)=1+1 by rfl,add_assoc,add_comm,add_left_comm] using hl

theorem tune {x : ℕ} (hx : x%10 = 1) (a : ℕ) :
    ∃ r, 1 ≤ r ∧ r ≤ x ∧ x ∣ a+2*r := by
  have hrem := Nat.mod_lt a (show 0 < x by omega)
  let s := x-a%x
  let r := if s%2=0 then s/2 else (s+x)/2
  have hd : x ∣ a+s := by
    refine ⟨a/x+1,?_⟩
    rw [Nat.mul_add,mul_one]
    have := Nat.mod_add_div a x
    unfold s
    omega
  have hl : 0 < s ∧ s ≤ x := by unfold s; omega
  refine ⟨r,?_,?_,?_⟩
  · unfold r; split <;> omega
  · unfold r; split <;> omega
  · unfold r
    split
    · rwa [show 2*(s/2) = s by omega]
    · rw [show 2*((s+x)/2) = s+x by omega,← add_assoc]
      exact dvd_add hd (dvd_refl x)

/-- Start with any t*h digits, mirror them around a zero,
then select the number of outer layers to make the product divisible by x. -/
theorem many {x h : ℕ} (hx : x%10 = 1) (hh : 0 < h)
    (hp : 10^h ≡ 1 [MOD x]) (t : ℕ) :
    let m := t*h+x*h
    let B := (range (10^(2*m+1))).filter fun y => y%10 = 1
    10^(t*h) ≤ (B.filter fun y => IsPalindrome (y*x)).card := by
  intro m B
  let Y := B.filter fun y => IsPalindrome (y*x)
  let v := fun f : Fin (t*h) → Fin 10 => List.ofFn fun i => (f i : ℕ)
  let w := fun f => v f ++ (0 :: (v f).reverse)
  let u := fun r => (List.replicate r (1 :: List.replicate (h-1) (0 : ℕ))).flatten
  let W := fun f r => u r ++ w f ++ (u r).reverse
  have hw (f) : (w f).length = 2*(t*h)+1 := by simp [w,v]; omega
  have hlen (r : ℕ) : (u r).length = r*h := by
    induction r with
    | zero => simp [u]
    | succ r ih =>
      unfold u at ih
      simp only [u,List.replicate_succ,List.flatten_cons,List.length_append,List.length_cons,
        List.length_replicate,ih,Nat.succ_mul]
      omega
  have hW (f r) : (W f r).length = 2*(t*h+r*h)+1 := by
    simp only [W,List.length_append,List.length_reverse,hlen,hw]
    omega
  have enc (f) : ∃ y, y ∈ Y ∧ ∃ r, Nat.digits 10 (y*x) = W f r := by
    obtain ⟨r,hr,hrx,hd⟩ := tune hx (Nat.ofDigits 10 (w f))
    obtain ⟨_,hu,hm⟩ := layers hh hp (w f) (hw f) r
    have dv : x ∣ Nat.ofDigits 10 (W f r) :=
      Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    obtain ⟨y,hy⟩ := dv
    have he : y*x = Nat.ofDigits 10 (W f r) := (mul_comm _ _).trans hy.symm
    have hv : ∀ a ∈ v f, a < 10 := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact (f i).isLt
    have hsmall : ∀ a ∈ W f r, a < 10 := by
      intro a ha
      simp only [W,w,List.mem_append,List.mem_cons,List.mem_reverse] at ha
      rcases ha with ((ha | ha | ha | ha) | ha)
      · exact hu a ha
      · exact hv a ha
      · omega
      · exact hv a ha
      · exact hu a ha
    have hpal : (W f r).reverse = W f r := by
      simp [W,w,List.append_assoc]
    have hlead : ∃ z, W f r = 1 :: z := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp [W,u,List.replicate_succ]
    obtain ⟨z,hz⟩ := hlead
    have heq : Nat.digits 10 (y*x) = W f r := by
      rw [he]
      apply Nat.digits_ofDigits 10 (by decide) _ hsmall
      intro hne
      have hl : (W f r).getLast? = some 1 := by
        rw [← List.head?_reverse,hpal,hz]
        rfl
      rw [List.getLast?_eq_some_getLast hne] at hl
      have := Option.some.inj hl
      omega
    have hbound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hsmall
    have hlt : y < 10^(2*m+1) := by
      have hsub : (W f r).length ≤ 2*m+1 := by
        rw [hW]
        unfold m
        have := Nat.mul_le_mul_right h hrx
        omega
      have hle : y ≤ y*x := by simpa using Nat.mul_le_mul_left y (show 1 ≤ x by omega)
      rw [he] at hle
      exact (hle.trans_lt hbound).trans_le (Nat.pow_le_pow_right (by decide) hsub)
    have hone : y%10 = 1 := by
      have hmod : y*x%10=1 := by
        rw [he,hz,Nat.ofDigits_cons]
        omega
      rw [Nat.mul_mod,hx,mul_one,Nat.mod_mod] at hmod
      exact hmod
    exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,hone⟩,
      by unfold IsPalindrome; rw [heq]; exact hpal⟩,r,heq⟩
  choose y hy representation using enc
  have hcard : (univ : Finset (Fin (t*h) → Fin 10)).card ≤ Y.card := by
    refine card_le_card_of_injOn y (fun f _ => hy f) ?_
    intro f _ g _ hfg
    obtain ⟨r,hr⟩ := representation f
    obtain ⟨s,hs⟩ := representation g
    have he : W f r = W g s := by rw [← hr,← hs,hfg]
    have he' := congrArg List.length he
    rw [hW,hW] at he'
    have hrs : r = s := Nat.mul_right_cancel hh (by omega)
    subst s
    have hwfg : w f = w g := List.append_cancel_left (List.append_cancel_right he)
    have hvfg : v f = v g := by
      have htake := congrArg (List.take (t*h)) hwfg
      change (v f ++ _).take (t*h) = (v g ++ _).take (t*h) at htake
      rw [List.take_append_of_le_length (show t*h ≤ (v f).length by simp [v]),
          List.take_append_of_le_length (show t*h ≤ (v g).length by simp [v]),
          List.take_of_length_le (show (v f).length ≤ t*h by simp [v]),
          List.take_of_length_le (show (v g).length ≤ t*h by simp [v])] at htake
      exact htake
    funext i
    exact Fin.ext (congrFun (List.ofFn_inj.mp hvfg) i)
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin] using hcard

theorem H2_holds : H2 := by
  intro x hx
  let h := x.totient
  have hh : 0 < h := Nat.totient_pos.mpr (by omega)
  have hc : Nat.Coprime 10 x := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hx]
    decide
  refine ⟨10^(x*h),by positivity,frequently_atTop.mpr ?_⟩
  intro t
  have ht : t ≤ t*h := by simpa using Nat.mul_le_mul_left t hh
  refine ⟨t*h+x*h,by omega,?_⟩
  dsimp only
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (many hx hh (Nat.ModEq.pow_totient hc) t)

end OMA.R_oeis_a083125_R2_H1_R1

