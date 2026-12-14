import FourNets
import FourCoefficients

/-!
# The four-point bound in the real plane

The bound applies to the two full groups and the three centers.
The last two marks will be placed later.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

variable {S : Finset Pt} {a : ℂ}

def Supports (S : Finset Pt) (a b : ℂ) : Prop :=
  ∀ ⦃p x z⦄, p ∈ S → C.Vis p x z → z + b*x+a=0

lemma coefficients (hp : p ∈ S) (hq : q ∈ S) (px : C.Vis p x z) (qy : C.Vis q y w)
    (col : Collinear ℝ (S : Set Pt)) (ne : x≠y) : ∃ a b, C.Supports S a b := by
  let b := -(w-z)/(y-x)
  have he : b*(y-x)= -(w-z) := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
  have pq : p≠q := fun e => ne (px.equal qy e).1
  refine ⟨-(z+b*x),b,?_⟩
  intro r t u hr rv
  have hh := (px.line qy rv pq).mp (col.mem_affineSpan_of_mem_of_ne hp hq hr pq)
  unfold test at hh
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
  linear_combination hh + (t-x)*he

lemma whites (hp : S ⊆ C.K) (co : Collinear ℝ (S : Set Pt))
    (many : 1 < (S ∩ C.W).card) : S ⊆ C.W := by
  obtain ⟨p,hp',q,hq',ne⟩ := one_lt_card.mp many
  obtain ⟨h₀,k₀⟩ := mem_inter.mp hp'
  obtain ⟨h₁,k₁⟩ := mem_inter.mp hq'
  obtain ⟨c,hc,rfl⟩ := mem_image.mp k₀
  obtain ⟨d,hd,rfl⟩ := mem_image.mp k₁
  have cd := ne_of_apply_ne C.white ne
  have fixed {p x z} (hs : p ∈ S) (pt : C.Vis p x z) : z=0 := by
    have hh := ((C.white_show hc).line (C.white_show hd) pt ne).mp
      (co.mem_affineSpan_of_mem_of_ne h₀ h₁ hs ne)
    simpa only [test,sub_zero,sub_self,mul_zero,
      mul_eq_zero_iff_left (sub_ne_zero.mpr cd.symm)] using hh
  intro r hr
  rcases mem_union.mp (hp hr) with h|h
  · rcases mem_union.mp h with k|k
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp k
      have z := fixed hr (C.red_show hx)
      have e := tf (D.nz hx)
      rw [z,mul_zero] at e
      exact (D.no_red hx (by linear_combination -e)).elim
    obtain ⟨x,hx,rfl⟩ := mem_image.mp k
    have z := fixed hr (C.blue_show hx)
    have e := tk (D.nz (D.gh hx))
    rw [z,mul_zero] at e
    apply (D.no_blue (D.gh hx) _).elim
    apply mul_left_cancel₀ gn
    linear_combination -e - gk
  exact h

lemma red_pair (co : Collinear ℝ (S : Set Pt)) (many : 1 < (S ∩ C.A).card)
    (hp : p ∈ S ∩ C.B) (ex : p ∉ C.A) :
    ∃ a b, C.Supports S a b ∧ a*b=γ := by
  obtain ⟨s,hs,r,hr,ne⟩ := one_lt_card.mp many
  obtain ⟨h₀,k₀⟩ := mem_inter.mp hs
  obtain ⟨h₁,k₁⟩ := mem_inter.mp hr
  obtain ⟨h₂,k₂⟩ := mem_inter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp k₀
  obtain ⟨y,hy,rfl⟩ := mem_image.mp k₁
  obtain ⟨u,hu,rfl⟩ := mem_image.mp k₂
  have off : u^3≠1 := fun e => ex (by rw [← C.shared (common_iff.mpr e)]; exact C.red_mem (D.gh hu))
  have xy := ne_of_apply_ne C.red ne
  obtain ⟨a,b,h⟩ := C.coefficients h₀ h₁ (C.red_show hx) (C.red_show hy) co xy
  exact ⟨a,b,h,D.conic hx hy hu xy off (h h₀ (C.red_show hx))
    (h h₁ (C.red_show hy)) (h h₂ (C.blue_show hu))⟩

lemma blue_pair (co : Collinear ℝ (S : Set Pt)) (many : 1 < (S ∩ C.B).card)
    (hp : p ∈ S ∩ C.A) (ex : p ∉ C.B) :
    ∃ a b, C.Supports S a b ∧ a*b=γ := by
  obtain ⟨s,hs,r,hr,ne⟩ := one_lt_card.mp many
  obtain ⟨h₀,k₀⟩ := mem_inter.mp hs
  obtain ⟨h₁,k₁⟩ := mem_inter.mp hr
  obtain ⟨h₂,k₂⟩ := mem_inter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp k₀
  obtain ⟨y,hy,rfl⟩ := mem_image.mp k₁
  obtain ⟨u,hu,rfl⟩ := mem_image.mp k₂
  have off : u^3≠1 := fun e => ex (by rw [C.shared (common_iff.mpr e)]; exact C.blue_mem (D.sg (common_iff.mpr e)))
  have xy := ne_of_apply_ne C.blue ne
  obtain ⟨a,b,h⟩ := C.coefficients h₀ h₁ (C.blue_show hx) (C.blue_show hy) co xy
  exact ⟨a,b,h,D.reverse_conic hx hy hu xy off (h h₀ (C.blue_show hx))
    (h h₁ (C.blue_show hy)) (h h₂ (C.red_show hu))⟩

theorem cap : Green69.AtMostOnLine 4 C.K := by
  intro S hs co
  by_contra! gt
  have ns : (S ∩ C.W).card ≤ 1 := by
    by_contra! h
    have := (card_le_card (C.whites hs co h)).trans C.size_W.le
    omega
  have ar := C.red_law.internal.1 (S ∩ C.A) inter_subset_right
    (co.subset (coe_subset.mpr inter_subset_left))
  have bl := C.blue_law.internal.1 (S ∩ C.B) inter_subset_right
    (co.subset (coe_subset.mpr inter_subset_left))
  have total : S.card ≤ (S ∩ C.U).card+(S ∩ C.W).card := by
    refine le_trans (card_le_card ?_) (card_union_le ..)
    rw [←inter_union_distrib_left]
    exact subset_inter Subset.rfl hs
  have sub : (S ∩ C.U).card ≤ (S ∩ C.A).card+(S ∩ C.B).card := by
    rw [U,inter_union_distrib_left]
    exact card_union_le ..
  obtain ⟨p,hp,hpa⟩ : ∃ p ∈ S ∩ C.B, p ∉ C.A := by
    by_contra! no
    have incl : S ∩ C.U ⊆ S ∩ C.A := by
      rw [U,inter_union_distrib_left]
      exact union_subset Subset.rfl fun p h => mem_inter.mpr ⟨(mem_inter.mp h).1,no p h⟩
    have := card_le_card incl
    omega
  obtain ⟨a,b,h,eq⟩ : ∃ a b, C.Supports S a b ∧ a*b=γ := by
    by_cases large : 1 < (S ∩ C.A).card
    · exact C.red_pair co large hp hpa
    have hb : 1 < (S ∩ C.B).card := by omega
    by_contra! no
    have incl : S ∩ C.U ⊆ S ∩ C.B := by
      rw [U,inter_union_distrib_left]
      apply union_subset _ Subset.rfl
      intro q hq
      refine mem_inter.mpr ⟨(mem_inter.mp hq).1,?_⟩
      by_contra e
      obtain ⟨a,b,h,eq⟩ := C.blue_pair co hb hq e
      exact no a b h eq
    have := card_le_card incl
    omega
  have small : (S ∩ C.B).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨sq,kq⟩ := mem_inter.mp hq
    obtain ⟨sr,kr⟩ := mem_inter.mp hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp kq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp kr
    exact congrArg C.blue (D.blue_unique eq hx hy (h sq (C.blue_show hx)) (h sr (C.blue_show hy)))
  have none : (S ∩ C.W).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨sq,kq⟩ := mem_inter.mp hq
    obtain ⟨sp,kp⟩ := mem_inter.mp hp
    obtain ⟨c,hc,rfl⟩ := mem_image.mp kq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp kp
    exact D.no_white eq hy (h sp (C.blue_show hy)) hc (h sq (C.white_show hc))
  omega

end Picture
end OrchardFour
end
