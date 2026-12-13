import FormalConjectures.OEIS.«234694»

-- Credit: @Zihanbubu
namespace OMA.R_OeisA234694_conjecture_6_R2
open Finset
/-! A global error term independent of the rank set. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 2000 →
  ∃ k, 0 < k ∧ k < n ∧
    Nat.Prime (Nat.nth Nat.Prime (k + Nat.nth Nat.Prime (n-k-1) - 1) + 2)

def H2 : Prop := ∀ n : ℕ, 2000 < n →
  let L := n.log2+1
  let d := n.sqrt.sqrt/2
  let B := n.sqrt * L
  n/(2*L) < ((((Ioo 0 n).image fun k =>
    Nat.nth Nat.Prime (k + Nat.nth Nat.Prime (n-k-1) - 1) + 2)).filter fun v =>
      v ≤ B^2 ∧ 4*d ≤ v.sqrt ∧ v.sqrt < v.minFac+d).card

def H3 : Prop := ∀ n : ℕ, 2000 < n →
  let L := n.log2+1
  let d := n.sqrt.sqrt/2
  let B := n.sqrt * L
  (((Icc (3*d) B) ×ˢ (range (3*d+1))).filter fun z =>
    z.1.Prime ∧ (z.1+z.2).Prime ∧ (z.1*(z.1+z.2)-2).Prime).card ≤ n/(2*L)

set_option maxHeartbeats 600000 in
private theorem narrow {v B d : ℕ} (hd : 0 < d) (lim : v ≤ B^2)
    (lo : 4*d ≤ v.sqrt) (rough : v.sqrt < v.minFac+d) (bad : ¬v.Prime) :
    ∃ r ∈ Icc (3*d) B, ∃ i ∈ range (3*d+1), r.Prime ∧ (r+i).Prime ∧ v=r*(r+i) := by
  let r := v.minFac
  have sq := Nat.sqrt_le v
  have hv : 1 < v := by nlinarith
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have rr : r^2 ≤ v := Nat.minFac_sq_le_self (by omega) bad
  change v.sqrt < r+d at rough
  have upper := Nat.sqrt_lt'.mp rough
  have lb : 3*d ≤ r := by omega
  obtain ⟨s,e⟩ := Nat.minFac_dvd v
  change v = r*s at e
  have rs : r ≤ s := by nlinarith
  have su : s ≤ r+3*d := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right d (show d ≤ r by omega)]
  have hs : s.Prime := by
    by_contra h
    have sd : s ∣ v := by rw [e]; exact dvd_mul_left _ _
    have lr : r ≤ s.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
        ((Nat.minFac_dvd s).trans sd)
    have le : r^2 ≤ s := (Nat.pow_le_pow_left lr 2).trans (Nat.minFac_sq_le_self (by omega) h)
    nlinarith
  have rb : r ≤ B := by nlinarith
  refine ⟨r,mem_Icc.mpr ⟨lb,rb⟩,s-r,mem_range.mpr (by omega),hr,?_⟩
  rw [Nat.add_sub_of_le rs]
  exact ⟨hs,e⟩

theorem main : H1 → H2 → H3 → type_of% @OeisA234694.conjecture_6 := by
  intro low supply errors n hn
  by_cases small : n ≤ 2000
  · exact low n hn small
  have big := Nat.lt_of_not_ge small
  have sd : 2 ≤ n.sqrt.sqrt := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  let d := n.sqrt.sqrt/2
  have hd : 0 < d := by unfold d; omega
  by_contra miss
  apply not_le_of_gt (supply n big)
  let prod := fun z : ℕ × ℕ => z.1*(z.1+z.2)
  refine le_trans (card_le_card (t := image prod _) ?_) (card_image_le.trans (errors n big))
  intro v hv
  obtain ⟨h,u,l,w⟩ := mem_filter.mp hv
  obtain ⟨k,hk,e⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := mem_Ioo.mp hk
  have bad : ¬v.Prime := fun pr => miss ⟨k,a,b,by rw [← e] at pr; exact pr⟩
  have pr : (v-2).Prime := by rw [← e,Nat.add_sub_cancel]; exact Nat.prime_nth_prime _
  obtain ⟨r,ri,i,hi,p,q,eq⟩ := narrow hd u l w bad
  refine mem_image.mpr ⟨(r,i),mem_filter.mpr ⟨mem_product.mpr ⟨ri,hi⟩,p,q,?_⟩,eq.symm⟩
  rw [eq] at pr
  exact pr
end OMA.R_OeisA234694_conjecture_6_R2
