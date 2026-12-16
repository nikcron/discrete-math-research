import OrchardMatrix
import OrchardPlane
import Interpolation

/-!
# No cubic contains 31 of these 69 marks

If 31 marks are on a cubic, one group of four misses the cubic
subset at least three times. A nonzero septic through the 35 marks
outside both the subset and that triple would give a nonzero product
of degree at most ten vanishing outside the triple. The modular
certificate rules this out.
-/

noncomputable section
namespace SmallOrchard.Sixty
open OrchardSix Finset Matrix
open scoped Classical
open SmallOrchard.Pack

def reduce {m n : Type} (A : Matrix m n ℤ) := A.map (Int.castRingHom F)

lemma inverse : reduce B * reduce M = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have e := Pack.read (B i) (fun k => M k j)
  change (residue (middle (Bcode i) (Mcode j)) : F) = _ at e
  rw [checkB] at e
  simpa only [reduce,Matrix.map_apply,Int.coe_castRingHom,apply_ite,Nat.cast_one,Nat.cast_zero] using e.symm

lemma parity : reduce H * reduce M = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have e := Pack.read (H i) (fun k => M k j)
  change (residue (middle (Hcode i) (Mcode j)) : F) = _ at e
  rw [checkH] at e
  simpa only [reduce,Matrix.map_apply,Int.coe_castRingHom,Nat.cast_zero] using e.symm

lemma good_minor (a : Fin 17) (j : Fin 4) :
    ((reduce H).submatrix id (pick a j)).det ≠ 0 := by
  change ((Int.castRingHom F).mapMatrix (H.submatrix id (pick a j))).det ≠ 0
  rw [← RingHom.map_det]
  change ((minor a j : ℤ) : F) ≠ 0
  rw [← Pack.cast_residue]
  intro z
  have num : (residue (minor a j) : ZMod 41).val = 0 := by rw [z,ZMod.val_zero]
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := Pack.range_residue (minor a j); omega)] at num
  exact checkD a j num

lemma choose_triple (S : Finset Id) (h : S.card = 31) :
    ∃ a j, ∀ k, pick a j k ∉ S := by
  let T (a : Fin 17) := univ.filter fun k => groups a k ∈ S
  let U := univ.sigma T
  have le : U.card ≤ S.card := by
    refine card_le_card_of_injOn (fun p => groups p.1 p.2) ?_ ?_
    · intro p hp
      exact (mem_filter.mp (mem_sigma.mp hp).2).2
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
    obtain ⟨rfl,rfl⟩ := disjoint_groups a b c d e
    rfl
  have sm : ∃ a, (T a).card ≤ 1 := by
    by_contra! hbig
    have low : (∑ _ : Fin 17, (2:ℕ)) ≤ U.card := by
      rw [show U = univ.sigma T from rfl,card_sigma]
      exact sum_le_sum fun i _ => hbig i
    simp at low
    omega
  obtain ⟨a,ha⟩ := sm
  obtain ⟨b,hb⟩ := card_le_one_iff_subset_singleton.mp ha
  obtain ⟨j,hj⟩ := omit_one b
  exact ⟨a,j,fun k hk => hj k (mem_singleton.mp (hb (mem_filter.mpr ⟨mem_univ _,hk⟩)))⟩

def expand (w : Col → ℝ) (x y : ℝ) :=
  ∑ j, (x^(exps j).1 * y^(exps j).2) * w j

lemma coordinates (p : PlanePoly) (h : p.totalDegree ≤ 10) :
    ∃ w, ∀ x y, evP p x y = expand w x y := by
  have claim (s : Finset (Fin 2 →₀ ℕ)) (sub : s ⊆ p.support) :
      ∃ w, ∀ x y, evP (∑ v ∈ s, MvPolynomial.monomial v (MvPolynomial.coeff v p)) x y =
        expand w x y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp [evP,expand]⟩
    | @insert v s ne ih =>
      obtain ⟨w,hw⟩ := ih (subset_insert _ _ |>.trans sub)
      have t := (MvPolynomial.le_totalDegree (sub (mem_insert_self v s))).trans h
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at t
      obtain ⟨k,e⟩ := exps_cover ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ t
      refine ⟨fun i => (if i=k then MvPolynomial.coeff v p else 0)+w i,?_⟩
      intro x y
      rw [sum_insert ne,evP,map_add,←evP,←evP,hw]
      have he : evP (MvPolynomial.monomial v (MvPolynomial.coeff v p)) x y =
          MvPolynomial.coeff v p * (x^(v 0)*y^(v 1)) := by
        rw [evP,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
        rfl
      rw [he]
      simp [expand,mul_add,mul_ite,sum_add_distrib,e]
      ring
  exact p.as_sum.symm ▸ claim p.support Subset.rfl

lemma detects (a : Fin 17) (j : Fin 4) (p : PlanePoly) (h : p.totalDegree ≤ 10)
    (miss : ∀ i, i ∉ Set.range (pick a j) → evP p (draw i).1 (draw i).2 = 0) : p = 0 := by
  obtain ⟨w,hw⟩ := coordinates _ h
  have z : w = 0 := by
    refine detect M (pick a j) finSumFinEquiv (reduce B) (reduce H) inverse parity
      (good_minor a j) (fun _ _ => distinct_pick a j _ _) _ ?_
    intro i hi
    rw [← miss i hi,hw]
    simp [draw,emb,expand,Matrix.mulVec,dotProduct,M]
  apply MvPolynomial.funext
  intro v
  have two : v = ![v 0,v 1] := by ext r; fin_cases r <;> rfl
  rw [two,map_zero]
  change evP p _ _ = _
  rw [hw,z]
  simp [expand]

theorem upper (p : PlanePoly) (nz : p ≠ 0) (deg : p.totalDegree ≤ 3)
    {A : Finset Pt} (hs : A ⊆ marks) (hon : ∀ q ∈ A, evP p q.1 q.2=0) :
    A.card ≤ 30 := by
  by_contra! h
  let T := univ.filter fun i => draw i ∈ A
  have sub : A ⊆ T.image draw := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hq)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩
  obtain ⟨S,hsT,h31⟩ := exists_subset_card_eq
    (show 31 ≤ T.card from h.trans_le ((card_le_card sub).trans card_image_le))
  obtain ⟨a,j,hj⟩ := choose_triple S h31
  let J := univ.image (pick a j)
  have size : J.card = 3 := by
    rw [show J = univ.image (pick a j) from rfl,
      card_image_of_injective _ (fun x y => distinct_pick a j x y),card_univ,Fintype.card_fin]
  have dis : Disjoint J S := by
    rw [disjoint_left]
    rintro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact hj k
  have left : (J ∪ S)ᶜ.card ≤ 35 := by
    rw [card_compl,card_union_of_disjoint dis,size,h31]
    simp [Id]
  obtain ⟨q,nq,dq,evq⟩ := through35 _ left draw
  apply mul_ne_zero nz nq
  refine detects a j _ ((MvPolynomial.totalDegree_mul ..).trans (by omega)) ?_
  intro i hi
  rw [evP,map_mul]
  by_cases mem : i ∈ S
  · exact mul_eq_zero_of_left (hon _ (mem_filter.mp (hsT mem)).2) _
  exact mul_eq_zero_of_right _ (evq _ (mem_compl.mpr (fun hm => by
    obtain ⟨k,_,e⟩ := mem_image.mp ((mem_union.mp hm).resolve_right mem)
    exact hi ⟨k,e⟩)))

theorem sixty_nine :
    ∃ S : Finset (ℝ × ℝ), S.card = 69 ∧ Green69.AtMostOnLine 4 S ∧
      Green69.numPairsWithThird S = 3294 ∧
      (∃ A ⊆ S, A.card=13 ∧ Green69.OnCubic A) ∧
      ∀ A ⊆ S, Green69.OnCubic A → A.card ≤ 30 := by
  refine ⟨marks,card_marks,cap,rich,lower,?_⟩
  rintro A hs ⟨p,hp,deg,z⟩
  exact upper p hp deg hs z

end SmallOrchard.Sixty
end
