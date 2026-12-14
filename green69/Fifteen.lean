import FifteenData

/-!
# An integer orchard with 27 three-point lines

Every nonzero real polynomial of total degree at most three
misses at least five of the fifteen points. A specific cubic
attains the bound.
-/

noncomputable section
namespace SmallOrchard.Fifteen

open OrchardSix Finset
open scoped Classical

def emb : ℤ →+* ℝ := Int.castRingHom ℝ
theorem emb_inj : Function.Injective emb := Int.cast_injective

def draw (i : Id) : Pt := (emb (pts i).1,emb (pts i).2)
def marks := univ.image draw

theorem inj : Function.Injective draw := by
  intro i j eq
  apply distinct
  exact Prod.ext (emb_inj (congrArg Prod.fst eq)) (emb_inj (congrArg Prod.snd eq))
theorem card_marks : marks.card = 15 := by
  rw [marks,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem through {i j k : Id} (h : i ≠ j) :
    draw k ∈ line[ℝ,draw i,draw j] ↔ zero i j k := by
  rw [on_line (inj.ne h)]
  unfold zero
  rw [← emb_inj.eq_iff]
  simp only [draw,area,map_zero,map_mul,map_sub]

theorem cap : Green69.AtMostOnLine 3 marks := by
  intro S hs col
  rcases le_or_gt S.card 1 with hm | hm
  · omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (hs hy)
  have ij : i ≠ j := fun e => ne (congrArg draw e)
  refine le_trans (card_le_card (t:=(line i j).image draw) ?_) (card_image_le.trans (line_count i j ij))
  intro z hz
  obtain ⟨k,_,rfl⟩ := mem_image.mp (hs hz)
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(through ij).mp
    (col.mem_affineSpan_of_mem_of_ne hx hy hz ne)⟩,rfl⟩

theorem rich : Green69.numPairsWithThird marks = 162 := by
  rw [Green69.numPairsWithThird,← pair_count,eq_comm]
  apply card_bij (fun p _ => (draw p.1,draw p.2))
  · rintro ⟨i,j⟩ h
    obtain ⟨_,ne,k,ki,kj,h⟩ := mem_filter.mp h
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
  exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij,k,fun e => hx (congrArg draw e),
    fun e => hy (congrArg draw e),(through ij).mp hline⟩,rfl⟩

def evalC (w : Fin 10 → ℝ) (i : Id) := ∑ j, emb (mon (pts i) j) * w j

lemma expand {n : ℕ} (s : Fin n → Id) (c : Fin n → ℤ) (w : Fin 10 → ℝ) :
    ∑ i, emb (c i) * evalC w (s i) = ∑ j, emb (∑ i, c i * mon (pts (s i)) j) * w j := by
  simp only [evalC, map_sum, map_mul, sum_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]

lemma coords {p : PlanePoly} (nz : p ≠ 0) (deg : p.totalDegree ≤ 3) :
    ∃ w k, w k ≠ 0 ∧ ∀ u, evP p (draw u).1 (draw u).2 = evalC w u := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,H⟩ := ten deg
  let w : Fin 10 → ℝ := ![a,b,c,d,e,f,g,h,i,j]
  have hw : ∃ k, w k ≠ 0 := by
    by_contra! hz
    apply nz
    apply MvPolynomial.funext
    intro v
    have two : v = ![v 0,v 1] := by ext r; fin_cases r <;> rfl
    rw [two,map_zero]
    have z := H (v 0) (v 1)
    rw [show a=0 from hz 0,show b=0 from hz 1,show c=0 from hz 2,
      show d=0 from hz 3,show e=0 from hz 4,show f=0 from hz 5,
      show g=0 from hz 6,show h=0 from hz 7,show i=0 from hz 8,show j=0 from hz 9] at z
    simpa [evP] using z
  obtain ⟨k,hk⟩ := hw
  refine ⟨w,k,hk,?_⟩
  intro u
  rw [H]
  simp [evalC,Fin.sum_univ_succ,mon,draw,w]
  ring

theorem upper (p : PlanePoly) (nz : p ≠ 0) (deg : p.totalDegree ≤ 3)
    {S : Finset Pt} (hs : S ⊆ marks) (hon : ∀ q ∈ S, evP p q.1 q.2=0) :
    S.card ≤ 10 := by
  obtain ⟨w,k,hk,hw⟩ := coords nz deg
  have wn : ∃ i, evalC w i ≠ 0 := by
    by_contra! h0
    have H := expand row (B k) w
    simp [h0,unisolvent.2,apply_ite,ite_mul] at H
    exact hk (H.resolve_left (unisolvent.1 k))
  let T := univ.filter fun i => evalC w i ≠ 0
  have ct : 5 ≤ T.card := by
    apply miss_five all_checks (by decide) _ wn
    intro j
    simpa [annihilate,emb] using expand id (fun i => H i j) w
  have cd : Disjoint (T.image draw) S := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hz).2 ((hw z).symm.trans (hon _ h))
  have hu : (T.image draw) ∪ S ⊆ marks := union_subset (image_mono draw (subset_univ _)) hs
  have hc := card_le_card hu
  rw [card_marks,card_union_of_disjoint cd,card_image_of_injective _ inj] at hc
  omega

open MvPolynomial

def test (i : Id) : ℤ :=
  let x := (pts i).1
  let y := (pts i).2
  (-474)*x+204*y-28*x^2+156*x*y-53*y^2-2*x^3-5*x*y^2+2*y^3

def hits : Finset Id := univ.filter fun i => test i = 0

def curve : PlanePoly :=
  let x : PlanePoly := X 0
  let y : PlanePoly := X 1
  (-C 474)*x+C 204*y-C 28*x^2+C 156*x*y-C 53*y^2-C 2*x^3-C 5*x*y^2+C 2*y^3

lemma degree_curve : curve.totalDegree ≤ 3 := by
  unfold curve
  dsimp only
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  all_goals refine (totalDegree_mul ..).trans ?_
  all_goals simp [totalDegree_X_pow]
  all_goals
    have H (r : ℝ) : (C r * X (0 : Fin 2)).totalDegree ≤ 1 :=
      (totalDegree_mul ..).trans (by simp)
    first | exact H _ | exact lt_of_le_of_lt (H _) (by decide)

lemma curve_ne : curve ≠ 0 := by
  intro h
  have e := congrArg (fun p => evP p 0 1) h
  norm_num [evP,curve] at e

theorem lower : ∃ A ⊆ marks, A.card=10 ∧ Green69.OnCubic A := by
  refine ⟨hits.image draw, image_mono draw (subset_univ _),?_,curve,curve_ne,degree_curve,?_⟩
  · rw [card_image_of_injective _ inj]
    decide +kernel
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have e := congrArg emb (show test i = 0 from (mem_filter.mp hi).2)
  simpa [curve,test,draw,map_ofNat] using e

theorem fifteen :
    ∃ S : Finset (ℝ × ℝ), S.card = 15 ∧ Green69.AtMostOnLine 3 S ∧
      Green69.numPairsWithThird S = 162 ∧
      (∃ A ⊆ S, A.card=10 ∧ Green69.OnCubic A) ∧
      ∀ A ⊆ S, Green69.OnCubic A → A.card ≤ 10 := by
  refine ⟨marks,card_marks,cap,rich,lower,?_⟩
  rintro A hs ⟨p,hp,deg,z⟩
  exact upper p hp deg hs z

end SmallOrchard.Fifteen
end
