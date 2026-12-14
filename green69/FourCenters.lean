import FourMarks

/-!
# The center involutions

For c³ = −1 the center joins the label y of the small group
to the label c²/y of the large group. Each center misses at
most one point of the small group.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

variable {x y c d : ℂ}

lemma on_match (hc : c ∈ axes) (hy : y≠0) :
    test c 0 y (k y) (c^2/y) (f (c^2/y))=0 := by
  have hn := axis_ne hc
  have e : y*f (c^2/y)+c*k y=0 := by
    unfold f k
    field_simp
    ring_nf
    linear_combination (c^3+γ*y^3)*axis_pow hc
  unfold test
  rw [sub_zero,sub_zero]
  apply mul_left_cancel₀ hy
  linear_combination (y-c)*e - k y*div_mul_cancel₀ (c^2) hy

lemma center_sq (hc : c ∈ axes) : c^2 ∈ flexes := by
  rw [common_iff,←pow_mul,mul_comm,pow_mul,axis_pow hc]
  norm_num

lemma axis_inj (hc : c ∈ axes) (hd : d ∈ axes) (e : c^2=d^2) : c=d := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (axis_ne hd))
  linear_combination axis_pow hc - axis_pow hd - c*e

lemma row_count {K A B : Finset Pt} {m : ℕ}
    (h : ∀ p ∈ A, m ≤ (B.filter (Rich K p)).card) :
    A.card*m ≤ (edges K A B).card := by
  have hs : Set.MapsTo (fun t : Pt × Pt => t.1) ↑(edges K A B) (A : Set Pt) :=
    fun t h => (edge.mp (show t ∈ edges K A B from h)).1
  rw [card_eq_sum_card_fiberwise hs,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => (h p hp).trans ?_
  apply OrchardSix.small_image (fun q => (p,q))
  · exact fun _ _ _ _ e => congrArg Prod.snd e
  intro q hq
  obtain ⟨hb,r⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨edge.mpr ⟨hp,hb,r⟩,rfl⟩

namespace Scale
variable (D : Scale) {x y z c u v : ℂ}

def source := D.G \ flexes
lemma source_card : D.source.card=D.g-3 := by
  rw [source,card_sdiff_of_subset D.sg,D.g_size,flex_count]

lemma y_axis (hy : y ∈ D.G) (hc : c ∈ axes) : y ≠ c := by
  intro e
  have eq := D.mg.mp hy
  rw [e,g,pow_mul,axis_pow hc,D.odd.neg_pow,one_pow] at eq
  norm_num at eq

lemma mate (hc : c ∈ axes) (hy : y ∈ D.G) : c^2/y ∈ D.G := by
  rw [D.mg,div_pow,D.mg.mp (D.sg (center_sq hc)),D.mg.mp hy,div_one]
lemma distinct (hc : c ∈ axes) (hy : y ∈ D.G) (h : y ≠ -c) : c^2/y ≠ y := by
  intro e
  have t := (div_eq_iff (D.nz (D.gh hy))).mp e
  rw [←sq] at t
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp t.symm).elim (D.y_axis hy hc) h
lemma free_label (hy : y ∈ D.source) : y^3≠1 :=
  fun eq => (mem_sdiff.mp hy).2 (common_iff.mpr eq)
lemma free_ne (hc : c ∈ axes) (hy : y ∈ D.source) : y ≠ -c := by
  intro e
  apply D.free_label hy
  rw [e,neg_pow,axis_pow hc]
  norm_num
lemma mate_free (hc : c ∈ axes) (hy : y ∈ D.source) : (c^2/y)^3≠1 := by
  rw [div_pow,flex_pow (center_sq hc),one_div,Ne,inv_eq_one]
  exact D.free_label hy

end Scale

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

lemma mixed (hc : c ∈ axes) (hy : y ∈ D.G) (h : y ≠ -c) :
    Rich C.K (C.white c) (C.blue y) ∧
    Rich C.K (C.white c) (C.red (c^2/y)) ∧ Rich C.K (C.red (c^2/y)) (C.blue y) := by
  have hm := D.gh (D.mate hc hy)
  have ne : C.red (c^2/y) ≠ C.blue y := fun e => D.distinct hc hy h (C.red_blue hm hy e).1
  apply three_rich (C.w_sub (C.white_mem hc)) (C.b_sub (C.blue_mem hy))
    (C.a_sub (C.red_mem hm)) (C.white_blue hc hy) (C.white_red hc hm) ne
  rw [←on_line (C.white_blue hc hy)]
  exact ((C.white_show hc).line (C.blue_show hy) (C.red_show hm) (C.white_blue hc hy)).mpr
    (on_match hc (D.nz (D.gh hy)))

lemma from_white (hc : c ∈ axes) :
    D.g-1 + (D.g-3) ≤ (C.U.filter (Rich C.K (C.white c))).card := by
  have d : Disjoint (C.A \ C.B) C.B := sdiff_disjoint
  rw [U,←sdiff_union_self_eq_union,filter_union,card_union_of_disjoint
    (d.mono (filter_subset ..) (filter_subset ..)),add_comm _ (C.B.filter (Rich C.K (C.white c))).card]
  apply Nat.add_le_add
  · have eq : -c ∈ D.G := by
      apply D.sg
      rw [common_iff,neg_pow,axis_pow hc]
      norm_num
    rw [← D.g_size,← card_erase_of_mem eq]
    apply OrchardSix.small_image C.blue (C.blue_inj.mono (coe_subset.mpr (erase_subset ..)))
    intro y hy
    obtain ⟨ne,hg⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨C.blue_mem hg,(C.mixed hc hg ne).1⟩
  rw [←D.source_card]
  apply OrchardSix.small_image (fun y => C.red (c^2/y))
  · intro y hy z hz e
    have g := C.red_inj (D.gh (D.mate hc (mem_sdiff.mp hy).1))
      (D.gh (D.mate hc (mem_sdiff.mp hz).1)) e
    rw [div_eq_mul_inv,div_eq_mul_inv] at g
    exact inv_injective (mul_left_cancel₀ (pow_ne_zero 2 (axis_ne hc)) g)
  intro y hy
  have hg := (mem_sdiff.mp hy).1
  have hm := D.gh (D.mate hc hg)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨C.red_mem hm,C.red_off hm (D.mate_free hc hy)⟩,
    (C.mixed hc hg (D.free_ne hc hy)).2.1⟩

lemma white_count : 6*D.g ≤ (edges C.K C.W C.U).card+12 := by
  have c := row_count (K:=C.K) (A:=C.W) (B:=C.U) (m:=D.g-1+(D.g-3)) (by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
    exact C.from_white hc)
  rw [C.size_W] at c
  omega

lemma center_line : 6 ≤ (edges C.K C.W C.W).card := by
  have sub : C.W.offDiag ⊆ edges C.K C.W C.W := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp h
    change p≠q at ne
    have d : ({p,q} : Finset Pt).card < C.W.card :=
      card_le_two.trans_lt (by rw [C.size_W]; decide)
    obtain ⟨r,hr,h⟩ := exists_mem_notMem_of_card_lt_card d
    simp only [mem_insert,mem_singleton,not_or] at h
    obtain ⟨hp',hq'⟩ := h
    refine edge.mpr ⟨hp,hq,ne,r,C.w_sub hr,hp',hq',?_⟩
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (show p∈C.W from hp)
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (show q∈C.W from hq)
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    rw [(C.white_show hc).line (C.white_show hd) (C.white_show he) ne]
    simp [test]
  simpa only [offDiag_card,C.size_W] using card_le_card sub

end Picture
end OrchardFour
end
