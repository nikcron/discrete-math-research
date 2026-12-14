import FourMarks

/-!
# Ordinary and rich pairs internal to the two nodal groups

The common three labels form an ordinary triangle within each group.
Here the chord parameter is multiplied by a fixed scalar to apply
the product-one law and the count in SixLines.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

variable {V : Finset ℂ} {F : ℂ → Pt} {s x y z : ℂ}

structure GroupLaw (V : Finset ℂ) (F : ℂ → Pt) (s : ℂ) : Prop where
  nz : s≠0
  members : ∀ x ∈ V, x≠0
  inj : Set.InjOn F V
  complete : ∀ x ∈ V, ∀ y ∈ V, (s^3*x*y)⁻¹ ∈ V
  chords : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x≠y → x≠z → y≠z →
    (F z ∈ line[ℝ,F x,F y] ↔ (s*x)*(s*y)*(s*z)=1)

namespace GroupLaw
variable (h : GroupLaw V F s)
include h

theorem internal :
    (∀ S : Finset Pt, S ⊆ V.image F → Collinear ℝ (S : Set Pt) → S.card ≤ 3) ∧
    V.card^2 ≤ (edges (V.image F) (V.image F) (V.image F)).card + 3*V.card := by
  let T := V.image (s*·)
  let G := fun u => F (u/s)
  have gs (x) : G (s*x)=F x := by unfold G; rw [mul_div_cancel_left₀ x h.nz]
  have tm : T.image G=V.image F := by
    rw [image_image]
    exact image_congr (fun x _ => gs x)
  have tc : T.card=V.card := card_image_of_injective V (mul_right_injective₀ h.nz)
  have law : Chords T G := by
    intro p hp q hq r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    rw [gs,gs,gs]
    exact fun a b c => h.chords x hx y hy z hz
      (ne_of_apply_ne _ a) (ne_of_apply_ne _ b) (ne_of_apply_ne _ c)
  have gi : Set.InjOn G T := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    rw [gs,gs]
    exact fun e => congrArg (s*·) (h.inj hx hy e)
  have tn : ∀ x ∈ T, x≠0 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mul_ne_zero h.nz (h.members x hx)
  have close : ∀ x ∈ T, ∀ y ∈ T, (x*y)⁻¹ ∈ T := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    refine mem_image.mpr ⟨_,h.complete x hx y hy,?_⟩
    have := h.nz
    have := h.members x hx
    have := h.members y hy
    field_simp
  rw [←tm,←tc]
  refine ⟨fun _ a b => law.cap a b,?_⟩
  simpa only [card_empty,mul_zero,add_zero] using inside gi law tn close (Subset.refl _) ∅
    (empty_subset _) (by simp)

theorem ordinary (hs : s^3 ∈ flexes) (ne : s^3 ≠ 1)
    (hx : x ∈ flexes) (hy : y ∈ flexes) (vx : x ∈ V) (vy : y ∈ V) :
    ¬ Rich (V.image F) (F x) (F y) := by
  rintro ⟨n,p,hp,nx,ny,col⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  have a : x≠y := ne_of_apply_ne _ n
  have b : x≠z := ne_of_apply_ne _ nx.symm
  have c : y≠z := ne_of_apply_ne _ ny.symm
  have e : s^3*(x*y*z)=1 := by
    rw [show s^3*(x*y*z)=(s*x)*(s*y)*(s*z) by ring]
    exact (h.chords x vx y vy z hz a b c).mp col
  have hz3 : z^3=1 := by
    have g := congrArg (·^3) e
    simpa only [mul_pow,flex_pow hs,flex_pow hx,flex_pow hy,one_mul,one_pow] using g
  let w := (x*y)⁻¹
  have hw : w ∈ flexes := common_iff.mpr (by unfold w; rw [inv_pow,mul_pow,flex_pow hx,flex_pow hy]; simp)
  have one : x*y*w=1 := mul_inv_cancel₀ (mul_ne_zero (h.members _ vx) (h.members _ vy))
  have aw : x≠w := by
    intro f
    apply a
    apply mul_right_cancel₀ (pow_ne_zero 2 (h.members _ vx))
    rw [←f] at one
    linear_combination flex_pow hx - one
  have bw : y≠w := by
    intro f
    apply a
    apply mul_right_cancel₀ (pow_ne_zero 2 (h.members _ vy))
    rw [←f] at one
    linear_combination one - flex_pow hy
  have zw : z=w := by
    by_contra f
    have high := three_lt_card.mpr
      ⟨x,hx,y,hy,z,common_iff.mpr hz3,w,hw,a,b,aw,c,bw,f⟩
    rw [flex_count] at high
    exact (lt_irrefl _ high)
  rw [zw,one,mul_one] at e
  exact ne e

end GroupLaw

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

lemma red_law : GroupLaw D.H C.red ρ := by
  refine ⟨rn,fun _ h => D.nz h,C.red_inj,?_,?_⟩
  · intro x hx y hy
    have hu : ρ^3 ∈ D.H := D.gh (D.sg (common_iff.mpr cube))
    rw [D.mh,inv_pow,mul_pow,mul_pow,D.mh.mp hx,D.mh.mp hy,D.mh.mp hu]
    simp
  intro x hx y hy z hz a b c
  rw [Shows.line_iff (C.red_show hx) (C.red_show hy) (C.red_show hz)
    (fun e => a (C.red_inj hx hy e)),red_chart (D.nz hx),red_chart (D.nz hy),
    red_chart (D.nz hz)]
  exact chord_iff (mul_ne_zero rn (D.nz hx)) (mul_ne_zero rn (D.nz hy))
    (mul_ne_zero rn (D.nz hz)) (mt (mul_left_cancel₀ rn) a)
    (mt (mul_left_cancel₀ rn) b) (mt (mul_left_cancel₀ rn) c)

lemma blue_law : GroupLaw D.G C.blue (ρ^2) := by
  have hn := pow_ne_zero 2 rn
  refine ⟨hn,fun _ h => D.nz (D.gh h),C.blue_inj,?_,?_⟩
  · intro x hx y hy
    have u : (ρ^2)^3 ∈ flexes := by
      rw [common_iff,←pow_mul,←pow_mul,show 2*(3*3) = 9*2 from rfl,pow_mul,root9.pow_eq_one,one_pow]
    rw [D.mg,inv_pow,mul_pow,mul_pow,D.mg.mp hx,D.mg.mp hy,D.mg.mp (D.sg u)]
    simp
  intro x hx y hy z hz a b c
  have scaled (x : ℂ) (hx : x ∈ D.G) :
      Shows C.chart.a (C.blue x) (ρ⁻¹*(ρ^2*x)) (-ρ^4*ordinate (ρ^2*x)) := by
    rw [←blue_chart (D.nz (D.gh hx)),show ρ⁻¹*(ρ^2*x)=ρ*x by have := rn; field_simp]
    exact C.blue_show hx
  rw [Shows.line_iff (scaled x hx) (scaled y hy) (scaled z hz)
    (fun e => a (C.blue_inj hx hy e)),transformed_test,
    mul_eq_zero_iff_left (mul_ne_zero (inv_ne_zero rn) (neg_ne_zero.mpr (pow_ne_zero 4 rn)))]
  exact chord_iff (mul_ne_zero hn (D.nz (D.gh hx))) (mul_ne_zero hn (D.nz (D.gh hy)))
    (mul_ne_zero hn (D.nz (D.gh hz))) (mt (mul_left_cancel₀ hn) a)
    (mt (mul_left_cancel₀ hn) b) (mt (mul_left_cancel₀ hn) c)

end Picture
end OrchardFour
end
