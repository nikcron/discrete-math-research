import OrchardData

/-!
# 3294 rich ordered pairs with at most four points on a line

The same configuration has thirteen points on one irreducible
cubic. Here the thirteen hits and nonzero polynomial are verified.
Irreducibility is a separate calculation in the companion paper.
-/

noncomputable section
namespace SmallOrchard.Sixty
open OrchardSix Finset
open scoped Classical

lemma member (p : Id × Id) : p ∈ richIx ↔ p.2 ∈ richRow p.1 := by
  simp only [richIx,mem_filter,mem_univ,true_and]

theorem pair_count : richIx.card = 3294 := by
  have hr := member
  generalize richIx = E at hr ⊢
  have maps : Set.MapsTo (fun q : Id × Id => q.1)
      (E : Set (Id × Id)) ((univ : Finset Id) : Set Id) := by
    intro q _
    exact mem_univ q.1
  rw [card_eq_sum_card_fiberwise maps]
  have total : ∑ i, degrees i = 3294 := by decide +kernel
  refine Eq.trans (sum_congr rfl ?_) total
  intro i _
  rw [← (rows i).2]
  apply card_bij (fun q _ => q.2)
  · rintro ⟨x,y⟩ h
    obtain ⟨m,rfl⟩ := mem_filter.mp h
    exact (hr _).mp m
  · intro p hp q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  intro y hy
  exact ⟨(i,y),mem_filter.mpr ⟨(hr _).mpr hy,rfl⟩,rfl⟩

def emb : ℤ →+* ℝ := Int.castRingHom ℝ
theorem emb_inj : Function.Injective emb := Int.cast_injective

def draw (i : Id) : Pt := (emb (pts i).1,emb (pts i).2)
def marks := univ.image draw

theorem inj : Function.Injective draw := by
  intro i j eq
  apply distinct
  exact Prod.ext (emb_inj (congrArg Prod.fst eq)) (emb_inj (congrArg Prod.snd eq))
theorem card_marks : marks.card = 69 := by
  rw [marks,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem through {i j k : Id} (h : i ≠ j) :
    draw k ∈ line[ℝ,draw i,draw j] ↔ zero i j k := by
  rw [on_line (inj.ne h)]
  unfold zero
  rw [← emb_inj.eq_iff]
  simp only [draw,area,map_zero,map_mul,map_sub]

theorem cap : Green69.AtMostOnLine 4 marks := by
  intro S hs col
  rcases le_or_gt S.card 1 with hm | hm
  · omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (hs hy)
  have ij : i ≠ j := fun e => ne (congrArg draw e)
  refine le_trans (card_le_card (t:=(line i j).image draw) ?_) (card_image_le.trans ((rows i).1 j ij))
  intro z hz
  obtain ⟨k,_,rfl⟩ := mem_image.mp (hs hz)
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(through ij).mp
    (col.mem_affineSpan_of_mem_of_ne hx hy hz ne)⟩,rfl⟩

lemma is_rich (i j : Id) :
    (i,j) ∈ richIx ↔ i ≠ j ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ zero i j k := by
  simp only [richIx,richRow,mem_filter,mem_univ,true_and]
  refine and_congr_right fun h => ?_
  have hi : i ∈ line i j := mem_filter.mpr ⟨mem_univ _,by simp [zero]⟩
  have hj : j ∈ line i j := mem_filter.mpr ⟨mem_univ _,by simp [zero]⟩
  have card : ({i,j} : Finset Id).card = 2 := by simp [h]
  constructor
  · intro hm
    have ns : ¬line i j ⊆ {i,j} := by
      intro sub
      have := card_le_card sub
      omega
    obtain ⟨k,hk,hout⟩ := not_subset.mp ns
    simp only [mem_insert,mem_singleton,not_or] at hout
    exact ⟨k,hout.1,hout.2,(mem_filter.mp hk).2⟩
  rintro ⟨k,ki,kj,hk⟩
  have ss : {i,j} ⊂ line i j := by
    refine ⟨insert_subset hi (singleton_subset_iff.mpr hj), ?_⟩
    exact fun sub => (show k ∉ ({i,j} : Finset Id) by simp [ki,kj])
      (sub (mem_filter.mpr ⟨mem_univ _,hk⟩))
  have := card_lt_card ss
  omega

theorem rich : Green69.numPairsWithThird marks = 3294 := by
  rw [Green69.numPairsWithThird,← pair_count,eq_comm]
  have hr := is_rich
  generalize richIx = E at hr ⊢
  apply card_bij (fun p _ => (draw p.1,draw p.2))
  · rintro ⟨i,j⟩ h
    obtain ⟨ne,k,ki,kj,h⟩ := (hr i j).mp h
    have mem (a) : draw a ∈ marks := mem_image_of_mem _ (mem_univ _)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem _,mem _⟩,inj.ne ne,
      draw k,mem _,inj.ne ki,inj.ne kj,(through ne).mpr h⟩
  · intro p _ q _ e
    exact Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  rintro ⟨x,y⟩ h
  obtain ⟨h,ne,z,hz,hx,hy,hline⟩ := mem_filter.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_product.mp h).1
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_product.mp h).2
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  have ij : i ≠ j := fun e => ne (congrArg draw e)
  exact ⟨(i,j),(hr i j).mpr ⟨ij,k,fun e => hx (congrArg draw e),
    fun e => hy (congrArg draw e),(through ij).mp hline⟩,rfl⟩

open MvPolynomial

def test (i : Id) : ℤ :=
  let x := (pts i).1
  let y := (pts i).2
  (-242591023947976704000)+225435796185600*x-2635624953561600*y+54054000*x^2+
    1950268320*x*y-9234585360*y^2-35*x^3+180*x^2*y+4155*x*y^2-10340*y^3

def hits : Finset Id := univ.filter fun i => test i = 0

def curve : PlanePoly :=
  let x : PlanePoly := X 0
  let y : PlanePoly := X 1
  (-C 242591023947976704000)+C 225435796185600*x-C 2635624953561600*y+C 54054000*x^2+
    C 1950268320*x*y-C 9234585360*y^2-C 35*x^3+C 180*x^2*y+C 4155*x*y^2-C 10340*y^3

lemma degree_curve : curve.totalDegree ≤ 3 := by
  unfold curve
  dsimp only
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · simp [totalDegree_neg]
  all_goals refine (totalDegree_mul ..).trans ?_
  all_goals simp [totalDegree_X_pow]
  all_goals
    have K (r : ℝ) (i : Fin 2) : (C r * X i).totalDegree ≤ 1 :=
      (totalDegree_mul ..).trans (by simp)
    have J : (C (180:ℝ) * X (0 : Fin 2)^2).totalDegree ≤ 2 :=
      (totalDegree_mul ..).trans (by simp [totalDegree_X_pow])
    have := K 1950268320 0
    have := K 4155 0
    omega

lemma curve_ne : curve ≠ 0 := by
  intro h
  have e := congrArg (fun p => evP p 0 0) h
  norm_num [evP,curve] at e

theorem lower : ∃ A ⊆ marks, A.card=13 ∧ Green69.OnCubic A := by
  refine ⟨hits.image draw, image_mono draw (subset_univ _),?_,curve,curve_ne,degree_curve,?_⟩
  · rw [card_image_of_injective _ inj]
    decide +kernel
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have e := congrArg emb (show test i = 0 from (mem_filter.mp hi).2)
  simpa [curve,test,draw,map_ofNat] using e

end SmallOrchard.Sixty
end
