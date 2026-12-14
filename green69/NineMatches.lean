import FourConic
import FourTriangle
import FourLines

/-!
# Nine large-group partners at each exclusive small mark

The two conic lines contribute three partners each. The centers
supply three more partners, distinct from these six.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour


def targets (y : ℂ) := OrchardFour.triple (γ*y) ∪ OrchardFour.triple ((y^2)⁻¹) ∪ axes.image (fun c => c^2/y)

namespace Scale
variable (D : Scale) {x y z c u v : ℂ}

lemma odd_label (hy : y ∈ D.G) (hx : x ∈ D.G) : x≠γ*y := by
  intro e
  have t := D.mg.mp hx
  rw [e,mul_pow,D.gamma_order,D.mg.mp hy] at t
  norm_num at t

lemma no_overlap (hy : y ∈ D.source) :
    Disjoint (OrchardFour.triple (γ*y)) (OrchardFour.triple ((y^2)⁻¹)) := by
  have hg := (mem_sdiff.mp hy).1
  have hn := D.nz (D.gh hg)
  have diff : (y^2)⁻¹≠γ*y := D.odd_label hg (D.mg.mpr (by
    rw [inv_pow,←pow_mul,mul_comm,pow_mul,D.mg.mp hg,one_pow,inv_one]))
  apply disjoint_left.mpr
  intro x hx h'
  rw [triple_iff (D.one hy).nz] at hx
  rw [triple_iff (D.two hy).nz] at h'
  rcases hx with rfl|e <;> rcases h' with f|f
  · exact diff f.symm
  · apply g1
    have := gn
    field_simp at f
    exact f
  · apply D.free_label hy
    rw [f] at e
    have := gn
    field_simp at e
    exact e.symm
  · exact diff (mul_left_cancel₀ (pow_ne_zero 2 (D.nz
      ((D.one hy).member ((triple_iff (D.one hy).nz).mpr (.inr e))))) (f.trans e.symm))

lemma no_match (hy : y ∈ D.source) (hc : c ∈ axes) :
    c^2/y ∉ OrchardFour.triple (γ*y) ∪ OrchardFour.triple ((y^2)⁻¹) := by
  have hg := (mem_sdiff.mp hy).1
  have hn := D.nz (D.gh hg)
  have d := D.mate hc hg
  have := gn
  intro h
  rcases mem_union.mp h with l|l
  · rcases (triple_iff (D.one hy).nz).mp l with r|r
    · exact D.odd_label hg d r
    field_simp at r
    apply D.free_label hy
    rw [←r,←pow_mul,show 4*3=3*4 from rfl,pow_mul,axis_pow hc]
    norm_num
  rcases (triple_iff (D.two hy).nz).mp l with r|r
  · exact D.mate_free hc hy (by
      have e : y^3=1 := by
        field_simp at r
        have q := congrArg (·^3) r
        rw [mul_pow,←pow_mul,mul_comm 2 3,pow_mul,axis_pow hc] at q
        simpa using q
      rw [div_pow,flex_pow (center_sq hc),e,div_one])
  have t := congrArg (·^D.g) r
  rw [mul_pow,←pow_mul,mul_comm 2 D.g,pow_mul,D.mg.mp d,one_pow,one_mul,
    inv_pow,←pow_mul,mul_comm 2 D.g,pow_mul,D.mg.mp hg,one_pow,inv_one,D.gamma_order] at t
  norm_num at t

lemma target_size (hy : y ∈ D.source) : (targets y).card=9 := by
  have free : Disjoint (OrchardFour.triple (γ*y) ∪ OrchardFour.triple ((y^2)⁻¹)) (axes.image fun c => c^2/y) := by
    apply disjoint_left.mpr
    intro x h hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact D.no_match hy hc h
  have inj : Set.InjOn (fun c => c^2/y) ↑axes := by
    intro c hc d hd e
    exact axis_inj hc hd ((div_left_inj' (D.nz (D.gh (mem_sdiff.mp hy).1))).mp e)
  rw [targets,card_union_of_disjoint free,card_union_of_disjoint (D.no_overlap hy),
    card_image_of_injOn inj,(D.one hy).card,(D.two hy).card,axes_card]

lemma target_spec (hy : y ∈ D.source) (hx : x ∈ targets y) :
    x ∈ D.H ∧ x^3≠1 := by
  rcases mem_union.mp hx with l|l
  · rcases mem_union.mp l with a|a
    · exact ⟨(D.one hy).member a,(D.one hy).free a⟩
    exact ⟨(D.two hy).member a,(D.two hy).free a⟩
  obtain ⟨c,hc,rfl⟩ := mem_image.mp l
  exact ⟨D.gh (D.mate hc (mem_sdiff.mp hy).1),D.mate_free hc hy⟩

end Scale

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

lemma target_rich (hy : y ∈ D.source) (hx : x ∈ targets y) :
    Rich C.K (C.red x) (C.blue y) := by
  rcases mem_union.mp hx with l|l
  · rcases mem_union.mp l with a|a
    · exact C.across (D.one hy) hy (.inl rfl) a
    have hz := D.nz (D.gh (mem_sdiff.mp hy).1)
    exact C.across (D.two hy) hy (.inr (mul_inv_cancel₀ (pow_ne_zero 2 hz))) a
  obtain ⟨c,hc,rfl⟩ := mem_image.mp l
  exact (C.mixed hc (mem_sdiff.mp hy).1 (D.free_ne hc hy)).2.2

lemma partners : 9*(D.g-3) ≤ (edges C.K (C.A \ C.B) (C.B \ C.A)).card := by
  rw [swap_edges]
  have size : (C.B \ C.A).card=D.g-3 := by
    rw [card_sdiff,C.inter,C.size_J,C.size_B]
  rw [←size,mul_comm]
  apply row_count
  intro p hp
  obtain ⟨pb,pa⟩ := mem_sdiff.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp pb
  have hu : y ∈ D.source := by
    refine mem_sdiff.mpr ⟨hy,fun h => pa ?_⟩
    rw [← C.shared h]
    exact C.red_mem (D.gh hy)
  rw [←D.target_size hu]
  apply OrchardSix.small_image C.red
  · exact fun _ h _ k => C.red_inj (D.target_spec hu h).1 (D.target_spec hu k).1
  intro x hx
  obtain ⟨h,n⟩ := D.target_spec hu hx
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨C.red_mem h,C.red_off h n⟩,(C.target_rich hu hx).symm⟩

theorem lower : 17*D.g^2+15*D.g ≤ (edges C.K C.K C.K).card+66 := by
  rw [show edges C.K C.K C.K=edges C.K (C.U ∪ C.W) (C.U ∪ C.W) from rfl,
    partition_edges C.K C.disjoint,swap_edges C.K C.U C.W]
  have t := C.together
  have p := C.partners
  have w := C.white_count
  have e := C.center_line
  have d := Nat.le_of_dvd D.pos D.triple
  omega

end Picture
end OrchardFour
end
