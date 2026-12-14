import FourNets
import FourCenters

/-!
# Counting the common triangle once

Pairs between common points are ordinary in each group and rich
after the centers are added. All other internal rich pairs are disjoint.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

variable {A B K : Finset Pt} {p q : Pt}

lemma rich_grow (h : Rich A p q) (sub : A ⊆ K) : Rich K p q := by
  obtain ⟨pq,r,hr,u,v,eq⟩ := h
  exact ⟨pq,r,sub hr,u,v,eq⟩

lemma inside_extra (sub : A ⊆ K) (j : B ⊆ A)
    (ord : ∀ p ∈ B, ∀ q ∈ B, ¬ Rich A p q)
    (ext : ∀ p ∈ B, ∀ q ∈ B, p≠q → Rich K p q) :
    (edges A A A).card+B.offDiag.card ≤ (edges K A A).card := by
  have d : Disjoint (edges A A A) B.offDiag :=
    disjoint_left.mpr fun ⟨p,q⟩ hu hv =>
      ord p (mem_offDiag.mp hv).1 q (mem_offDiag.mp hv).2.1 (edge.mp hu).2.2
  rw [←card_union_of_disjoint d]
  apply card_le_card
  rintro ⟨p,q⟩ h
  rcases mem_union.mp h with l|l
  · obtain ⟨hp,hq,e⟩ := edge.mp l
    exact edge.mpr ⟨hp,hq,rich_grow e sub⟩
  obtain ⟨hp,hq,e⟩ := mem_offDiag.mp l
  exact edge.mpr ⟨j hp,j hq,ext p hp q hq e⟩

lemma overlapping (K A B : Finset Pt) :
    (edges K A A).card+(edges K B B).card+2*(edges K (A \ B) (B \ A)).card ≤
    (edges K (A ∪ B) (A ∪ B)).card+(A ∩ B).offDiag.card := by
  have eq : edges K A A ∩ edges K B B ⊆ (A ∩ B).offDiag := by
    intro t ht
    obtain ⟨x,y⟩ := mem_inter.mp ht
    obtain ⟨a,b,c⟩ := edge.mp x
    obtain ⟨d,e,_⟩ := edge.mp y
    exact mem_offDiag.mpr ⟨mem_inter.mpr ⟨a,d⟩,mem_inter.mpr ⟨b,e⟩,c.1⟩
  let R := edges K A A ∪ edges K B B
  let E := edges K (A \ B) (B \ A)
  let F := edges K (B \ A) (A \ B)
  have size := card_union_add_card_inter (edges K A A) (edges K B B)
  have sum : R.card+E.card+F.card ≤ (edges K (A ∪ B) (A ∪ B)).card := by
    have d : Disjoint R E := by
      simp only [disjoint_left,R,E,mem_union,edge,mem_sdiff]
      tauto
    have e : Disjoint (R ∪ E) F := by
      simp only [disjoint_left,R,E,F,mem_union,edge,mem_sdiff]
      tauto
    rw [←card_union_of_disjoint d,←card_union_of_disjoint e]
    apply card_le_card
    intro t
    simp only [R,E,F,mem_union,edge,mem_sdiff]
    tauto
  have same : E.card=F.card := swap_edges ..
  change (edges K A A).card+(edges K B B).card+2*E.card ≤ _
  dsimp only [R] at sum
  have := card_le_card eq
  omega

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

lemma joint_rich (hp : p ∈ C.J) (hq : q ∈ C.J) (ne : p≠q) : Rich C.K p q := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  let c := -((x*y)^2)
  have cube : (x*y)^3=1 := by rw [mul_pow,flex_pow hx,flex_pow hy,one_mul]
  have hc : c ∈ axes := by
    rw [axis_iff,show c= -((x*y)^2) from rfl,neg_pow,←pow_mul,mul_comm 2 3,pow_mul,cube]
    norm_num
  have c2 : c^2=x*y := by
    unfold c
    linear_combination x*y*cube
  have yn := D.nz (D.gh (D.sg hy))
  have eq : c^2/y=x := by rw [c2,mul_div_cancel_right₀ _ yn]
  have h : y ≠ -c := by
    intro e
    apply ne
    apply congrArg C.red
    apply mul_right_cancel₀ yn
    rw [←c2,e]
    ring
  have r := (C.mixed hc (D.sg hy) h).2.2
  rwa [eq,← C.shared hy] at r

lemma inside_A : (4*D.g)^2+6 ≤ (edges C.K C.A C.A).card+3*(4*D.g) := by
  have ord : ∀ p ∈ C.J, ∀ q ∈ C.J, ¬ Rich C.A p q := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    exact C.red_law.ordinary (common_iff.mpr cube) k1 hx hy
      (D.gh (D.sg hx)) (D.gh (D.sg hy))
  have h := inside_extra C.a_sub (show C.J ⊆ C.A by rw [←C.inter]; exact inter_subset_left)
    ord (fun _ a _ b => C.joint_rich a b)
  rw [offDiag_card,C.size_J] at h
  have he := C.red_law.internal.2
  rw [D.h_size] at he
  change (4*D.g)^2 ≤ (edges C.A C.A C.A).card+3*(4*D.g) at he
  omega

lemma inside_B : D.g^2+6 ≤ (edges C.K C.B C.B).card+3*D.g := by
  have ord : ∀ p ∈ C.J, ∀ q ∈ C.J, ¬ Rich C.B p q := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    rw [C.shared hx,C.shared hy]
    have eq : (ρ^2)^3= -γ := by unfold γ κ; ring
    apply C.blue_law.ordinary _ _ hx hy (D.sg hx) (D.sg hy)
    · rw [common_iff,eq,neg_pow,gamma_cube]; norm_num
    · rw [eq]; exact ng1
  have h := inside_extra C.b_sub (show C.J ⊆ C.B by rw [←C.inter]; exact inter_subset_right)
    ord (fun _ a _ b => C.joint_rich a b)
  rw [offDiag_card,C.size_J] at h
  have he := C.blue_law.internal.2
  rw [D.g_size] at he
  change D.g^2 ≤ (edges C.B C.B C.B).card+3*D.g at he
  omega

lemma together :
    17*D.g^2 + 6 + 2*(edges C.K (C.A \ C.B) (C.B \ C.A)).card ≤
      (edges C.K C.U C.U).card + 15*D.g := by
  have h := overlapping C.K C.A C.B
  rw [C.inter,offDiag_card,C.size_J] at h
  unfold U
  linarith only [h,C.inside_A,C.inside_B]

end Picture
end OrchardFour
end
