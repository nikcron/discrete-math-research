import FourPlane

/-!
# Shared marks and the largest cubic

The two groups share the three labels in μ₃. Any two additional
points away from the first graph leave the maximum unchanged.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

def A := D.H.image C.red
def B := D.G.image C.blue
def J := flexes.image C.red
def W := axes.image C.white
def U := C.A ∪ C.B
def K := C.U ∪ C.W

lemma red_mem (hx : x ∈ D.H) : C.red x ∈ C.A := mem_image_of_mem _ hx
lemma blue_mem (hx : x ∈ D.G) : C.blue x ∈ C.B := mem_image_of_mem _ hx
lemma white_mem (hc : c ∈ axes) : C.white c ∈ C.W := mem_image_of_mem _ hc
lemma red_inj : Set.InjOn C.red D.H :=
  fun _ hx _ hy h => ((C.red_show hx).equal (C.red_show hy) h).1
lemma blue_inj : Set.InjOn C.blue D.G :=
  fun _ hx _ hy h => ((C.blue_show hx).equal (C.blue_show hy) h).1
lemma white_inj : Set.InjOn C.white axes :=
  fun _ hx _ hy h => ((C.white_show hx).equal (C.white_show hy) h).1
lemma shared (hx : x ∈ flexes) : C.red x=C.blue x := by
  unfold red blue
  rw [(common (D.nz (D.gh (D.sg hx)))).mpr (flex_pow hx)]
lemma red_blue (hx : x ∈ D.H) (hy : y ∈ D.G) (h : C.red x=C.blue y) :
    x=y ∧ x ∈ flexes := by
  obtain ⟨rfl,e⟩ := (C.red_show hx).equal (C.blue_show hy) h
  exact ⟨rfl,common_iff.mpr ((common (D.nz hx)).mp e)⟩

lemma inter : C.A ∩ C.B=C.J := by
  ext p
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,e⟩ := mem_image.mp hb
    exact mem_image_of_mem C.red (C.red_blue hx hy e.symm).2
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_inter.mpr ⟨C.red_mem (D.gh (D.sg hx)),C.shared hx ▸ C.blue_mem (D.sg hx)⟩

lemma red_off (hx : x ∈ D.H) (h : x^3≠1) : C.red x ∉ C.B := by
  intro e
  obtain ⟨y,hy,eq⟩ := mem_image.mp e
  exact h (flex_pow (C.red_blue hx hy eq.symm).2)
lemma blue_off (hy : y ∈ D.G) (h : y^3≠1) : C.blue y ∉ C.A := by
  intro e
  obtain ⟨x,hx,eq⟩ := mem_image.mp e
  obtain ⟨rfl,hs⟩ := C.red_blue hx hy eq
  exact h (flex_pow hs)

lemma white_red (hc : c ∈ axes) (hx : x ∈ D.H) : C.white c ≠ C.red x := by
  intro e
  have h := ((C.white_show hc).equal (C.red_show hx) e).2
  apply D.no_red hx
  linear_combination -tf (D.nz hx) - x*h
lemma white_blue (hc : c ∈ axes) (hy : y ∈ D.G) : C.white c ≠ C.blue y := by
  intro e
  have h := ((C.white_show hc).equal (C.blue_show hy) e).2
  apply D.no_blue (D.gh hy)
  apply mul_left_cancel₀ gn
  linear_combination -(tk (D.nz (D.gh hy))) - y*h - gk

lemma disjoint : Disjoint C.U C.W := by
  apply disjoint_left.mpr
  intro p hp hw
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
  rcases mem_union.mp hp with h|h
  · obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact C.white_red hc hx e.symm
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact C.white_blue hc hy e.symm

lemma size_A : C.A.card=4*D.g := (card_image_of_injOn C.red_inj).trans D.h_size
lemma size_B : C.B.card=D.g := (card_image_of_injOn C.blue_inj).trans D.g_size
lemma size_J : C.J.card=3 := (card_image_of_injOn
  (C.red_inj.mono (coe_subset.mpr (D.sg.trans D.gh)))).trans flex_count
lemma size_W : C.W.card=3 := (card_image_of_injOn C.white_inj).trans axes_card
lemma size_K : C.K.card=5*D.g := by
  have hh := card_union_add_card_inter C.A C.B
  rw [C.inter,C.size_J,C.size_A,C.size_B] at hh
  rw [K,card_union_of_disjoint C.disjoint,C.size_W,U]
  omega

lemma a_sub : C.A ⊆ C.K := subset_union_left.trans subset_union_left
lemma b_sub : C.B ⊆ C.K := subset_union_right.trans subset_union_left
lemma w_sub : C.W ⊆ C.K := subset_union_right

lemma on_A (hp : p ∈ C.A) : OnGraph (C.chart.a^2) p := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact ((C.red_show hx).on (D.nz hx)).mpr rfl

lemma graph_eq (hp : p ∈ C.K) (e : OnGraph (C.chart.a^2) p) : p ∈ C.A := by
  rcases mem_union.mp hp with h|h
  · rcases mem_union.mp h with ha|hb
    · exact ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have eq := ((C.blue_show hx).on (D.nz (D.gh hx))).mp e
    unfold blue
    rw [eq]
    exact C.red_mem (D.gh hx)
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  have h := ((C.white_show hc).on (D.nz (D.wh hc))).mp e
  exact (C.white_red hc (D.wh hc) (by unfold white red; rw [h])).elim

lemma cubic_A : Green69.OnCubic C.A := by
  refine ⟨equation (C.chart.a^2),equation_ne _,equation_deg _,?_⟩
  intro p h
  exact (equation_eval _ p).trans (C.on_A h)

theorem largest {L : Finset Pt} (hn : 4 ≤ D.g) (ak : C.K ⊆ L)
    (cn : L.card=5*D.g+2)
    (extra : ∀ p ∈ L, OnGraph (C.chart.a^2) p → p ∈ C.K)
    {S : Finset Pt} (hs : S ⊆ L) (hc : Green69.OnCubic S) : S.card ≤ 4*D.g := by
  by_contra! h
  have large : 9 < (S ∩ C.A).card := by
    have le := card_le_card (union_subset hs (C.a_sub.trans ak))
    have eq := card_union_add_card_inter S C.A
    rw [C.size_A] at eq
    omega
  obtain ⟨p,hp,deg,z⟩ := hc
  have rigid := cubic_rigidity (sq_pos_of_ne_zero C.chart.ne) hp deg large
    (fun q hq => C.on_A (mem_inter.mp hq).2)
    (fun q hq => z _ (mem_inter.mp hq).1)
  have incl : S ⊆ C.A := by
    intro q hq
    have hit := rigid q (z _ hq)
    exact C.graph_eq (extra q (hs hq) hit) hit
  exact h.not_ge ((card_le_card incl).trans C.size_A.le)

end Picture
end OrchardFour
end
