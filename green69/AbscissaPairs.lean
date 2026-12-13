import PivotExchange

/-! # Projecting the two ends of a secant to a real curve

At a fixed pivot P, the first two abscissae x and u of a collinear
record satisfy a polynomial relation whenever the two ends lie on
fixed nonlinear factors of degree at most d. Exclude at most 2dk
records because of exceptional slopes. The relation is nonzero and
has total degree at most 8d³. No assumptions on the arithmetic of
the coordinates are needed to construct it.

See GreenAxis.Drawing.project. The proof reduces powers with polynomial
coefficients in the slope, uses one common multiplier and compares the
number of products with the size of their spanning family. With integer
abscissae, Drawing.nonlinear bounds the contribution of any nonlinear
irreducible factor of the new relation.
-/

/- # Reducing powers over a scalar parameter with explicit degree bounds -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Polynomial
variable {I : Type} {S R : Finset I} {w v t : I → ℝ} {a b : ℝ} {i j r s d m n : ℕ}
    {L K : Polynomial ℝ} {F G : Curve} {p q : P}

structure Equation (S : Finset I) (t v : I → ℝ) (r d : ℕ) (L : Polynomial ℝ) : Prop where
  degree : L.natDegree ≤ d
  nonzero : ∀ z ∈ S, (Polynomial.eval) (t z) L ≠ 0
  rel : ∃ c : Fin r → Polynomial ℝ, (∀ j, (c j).natDegree ≤ d) ∧
    ∀ z ∈ S, (Polynomial.eval) (t z) L*v z^r=∑ j, (Polynomial.eval) (t z) (c j)*v z^j.val

lemma low_expansion (S : Finset I) (t v : I → ℝ) (b : L.natDegree ≤ d)
    (m : ℕ) (h : i < r) :
    ∃ c : Fin r → Polynomial ℝ, (∀ j, (c j).natDegree ≤ m*d) ∧
    ∀ z ∈ S, (Polynomial.eval) (t z) L^m*v z^i=∑ j, (Polynomial.eval) (t z) (c j)*v z^j.val := by
  refine ⟨fun j => if j.val=i then L^m else 0,?_,?_⟩
  · intro j
    dsimp only
    split
    · exact (natDegree_pow_le ..).trans (Nat.mul_le_mul_left m b)
    simp
  intro z _
  rw [sum_eq_single (⟨i,h⟩ : Fin r)]
  · simp
  · intro j _ n
    simp [show j.val ≠ i from fun p => n (Fin.ext p)]
  simp

lemma Equation.expand (q : Equation S t v r d L) (rp : 0 < r) (e : i ≤ m) :
    ∃ c : Fin r → Polynomial ℝ, (∀ j, (c j).natDegree ≤ m*d) ∧
    ∀ z ∈ S, (Polynomial.eval) (t z) L^m*v z^i=∑ j, (Polynomial.eval) (t z) (c j)*v z^j.val := by
  obtain ⟨hl,_,f,z,u⟩ := q
  induction m generalizing i with
  | zero => exact low_expansion S t v hl _ (by omega)
  | succ m ih =>
    by_cases h : i < r
    · exact low_expansion S t v hl _ h
    have b (j : Fin r) := ih (i:=i-r+j.val) (by omega)
    choose p w g using b
    refine ⟨fun a => ∑ j : Fin r, f j*p j a,?_,?_⟩
    · intro a
      rw [Nat.succ_mul,add_comm]
      exact natDegree_sum_le_of_forall_le _ _
        (fun j _ => (natDegree_mul_le ..).trans (Nat.add_le_add (z j) (w j a)))
    intro a ha
    calc
      _ = (Polynomial.eval) (t a) L^m * v a^(i-r) * ((Polynomial.eval) (t a) L*v a^r) := by
        rw [pow_succ,show v a^i=v a^(i-r)*v a^r from
          by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
        ring
      _ = ∑ j : Fin r, (Polynomial.eval) (t a) (f j)*((Polynomial.eval) (t a) L^m*v a^(i-r+j.val)) := by
        rw [u a ha,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      _ = _ := by
        simp only [fun j => g j a ha,mul_sum,eval_finsetSum,eval_mul,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro k _
        ring

end GreenAxis
end

/- # A common finite basis for two powers on a line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Polynomial
variable {I : Type} {S R : Finset I} {w v t : I → ℝ} {a b : ℝ} {i j r s d m n : ℕ}
    {L K : Polynomial ℝ} {F G : Curve} {p q : P}
open GreenGrid (Index combo combo_degree combo_ne)

abbrev BasisIndex (r s d m : ℕ) := (Fin r × Fin s) × Fin (m*d+m*d+1)

def basisVal (t v w : I → ℝ) (z : I) (q : BasisIndex r s d m) :=
  v z^q.1.1.val*w z^q.1.2.val*t z^q.2.val

def commonScale (L K : Polynomial ℝ) (t : I → ℝ) (m : ℕ) (z : I) :=
  (Polynomial.eval) (t z) L^m * (Polynomial.eval) (t z) K^m

lemma power_sum (h : L.natDegree ≤ n) (x : ℝ) :
    L.eval x = ∑ i : Fin (n+1), L.coeff i.val*x^i.val := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h),← Fin.sum_univ_eq_sum_range]

lemma Equation.pair (p : Equation S t v r d L) (q : Equation S t w s d K)
    (rp : 0 < r) (sp : 0 < s) (h : i ≤ m) (g : j ≤ m) :
    ∃ c : BasisIndex r s d m → ℝ, ∀ z ∈ S,
      commonScale L K t m z * (v z^i*w z^j)=∑ e, c e*basisVal t v w z e := by
  obtain ⟨A,u,e⟩ := p.expand rp h
  obtain ⟨B,l,f⟩ := q.expand sp g
  refine ⟨fun b => (A b.1.1*B b.1.2).coeff b.2.val,?_⟩
  intro z hz
  unfold commonScale
  rw [mul_mul_mul_comm,e z hz,f z hz,Fintype.sum_prod_type,
    Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  have x := power_sum ((natDegree_mul_le ..).trans (Nat.add_le_add (u a) (l b))) (t z)
  rw [eval_mul] at x
  simp only [basisVal]
  rw [mul_mul_mul_comm, x,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

lemma translated_dependency {J K : Type} [Fintype J] [Fintype K]
    (m : Fintype.card K < Fintype.card J) (c : J → K → ℝ) :
    ∃ f : J → ℝ, f ≠ 0 ∧ ∀ g : K → ℝ, ∑ i, f i*(∑ j, c i j*g j)=0 := by
  have n : ¬ LinearIndependent ℝ c := by
    intro l
    exact m.not_ge (by simpa using l.fintype_card_le_finrank)
  obtain ⟨f,u,i,v⟩ := Fintype.not_linearIndependent_iff.mp n
  refine ⟨f,fun e => v (congrFun e i),?_⟩
  intro g
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h := congrFun u j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [← sum_mul,h,zero_mul]

end GreenAxis
end

/- # A real eliminating polynomial for the two projected coordinates -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Polynomial
variable {I : Type} {S R : Finset I} {w v t : I → ℝ} {a b : ℝ} {i j r s d m n : ℕ}
    {L K : Polynomial ℝ} {F G : Curve} {p q : P}
open GreenGrid (Index combo combo_degree combo_ne)

def extent (d : ℕ) := 4*d^3

lemma basis_small (p : 0 < d) (a : r ≤ d) (b : s ≤ d) :
    Fintype.card (BasisIndex r s d (extent d)) < Fintype.card (Index (extent d)) := by
  simp only [BasisIndex,Index,Fintype.card_prod,Fintype.card_fin]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul a b))
  have h := Nat.pow_le_pow_right p (by decide : 2 ≤ 6)
  have f : 0 < d^2 := by positivity
  unfold extent
  linarith only [h,f]

lemma combo_at (c : Index d → ℝ) (x y : ℝ) :
    value (combo c) (x,y) = ∑ j, c j*(x^j.1.val*y^j.2.val) := by
  rw [value,combo,map_sum]
  apply sum_congr rfl
  intro j _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
    GreenGrid.gridMon_apply_zero,GreenGrid.gridMon_apply_one]
  simp [atPt]

lemma Equation.eliminate (p : Equation S t v r d L) (q : Equation S t w s d K)
    (rp : 0 < r) (sp : 0 < s) (a : r ≤ d) (b : s ≤ d) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 2*extent d ∧
      ∀ z ∈ S, value F (v z,w z)=0 := by
  have E (i : Index (extent d)) := p.pair q rp sp i.1.isLt.le i.2.isLt.le
  choose c u using E
  obtain ⟨f,nz,h⟩ := translated_dependency (basis_small (rp.trans_le a) a b) c
  refine ⟨combo f,combo_ne nz,combo_degree f,?_⟩
  intro z hz
  have e : commonScale L K t (extent d) z ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (p.nonzero z hz)) (pow_ne_zero _ (q.nonzero z hz))
  rw [combo_at]
  apply (mul_eq_zero.mp (show commonScale L K t (extent d) z *
    (∑ j, f j*(v z^j.1.val*w z^j.2.val))=0 from ?_)).resolve_left e
  rw [mul_sum]
  refine Eq.trans ?_ (h (basisVal t v w z))
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,u i z hz]

lemma move_nonzero (h : F ≠ 0) (p : P) : GreenGrid.move p F ≠ 0 := by
  intro e
  apply h
  apply MvPolynomial.funext
  intro x
  let a : P := (x 0,x 1)
  have v := GreenGrid.move_eval p (a-p) F
  rw [e,sub_add_cancel] at v
  have s : atPt a=x := by funext i;fin_cases i <;> rfl
  unfold value at v
  rw [s,map_zero] at v
  rw [map_zero]
  exact v.symm

end GreenAxis
end

/- # Every nonexceptional secant gives two equations in the slope -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Polynomial
variable {I : Type} {S R : Finset I} {w v t : I → ℝ} {a b : ℝ} {i j r s d m n : ℕ}
    {L K : Polynomial ℝ} {F G : Curve} {p q : P}
open GreenSecants (restriction coeffLine coeff_value coeff_bound along coord dir)
variable {x y : I → P}

lemma restrict_as_comp (F : Curve) (p : P) (t : ℝ) :
    restriction F p 0 t=(crossing p t F).comp (linear 1 p.1) := by
  apply Polynomial.funext
  intro x
  rw [GreenSecants.along,eval_comp,eval_linear,at_column]
  apply congrArg (value F)
  apply Prod.ext <;> simp [GreenSecants.coord,GreenSecants.dir] <;> ring

lemma restrict_small (F : Curve) (p : P) (t : ℝ) :
    (restriction F p 0 t).natDegree ≤ F.totalDegree :=
  (GreenSecants.family_ok F p).degree _

lemma restrict_lead (F : Curve) (p : P) (t : ℝ) :
    (coeffLine F p 0 F.totalDegree).eval t=lead F t := by
  have b : (crossing p t F).natDegree ≤ F.totalDegree := section_degree ..
  rw [coeff_value,restrict_as_comp,affine_coeff b,one_pow,mul_one]
  exact section_top le_rfl _ _

lemma restrict_zero (F : Curve) (p : P) {t v : ℝ}
    (z : value F (p.1+v,p.2+t*v)=0) :
    (coeffLine F p 0 F.totalDegree).eval t*v^F.totalDegree=
      ∑ i : Fin F.totalDegree, (Polynomial.eval) t (-coeffLine F p 0 i.val)*v^i.val := by
  have u : (restriction F p 0 t).eval v=0 := by
    rw [restrict_as_comp,eval_comp,eval_linear,at_column,one_mul,add_comm v,add_sub_cancel_left]
    exact z
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (restrict_small F p t)),
    sum_range_succ,← Fin.sum_univ_eq_sum_range] at u
  simp only [eval_neg,coeff_value,neg_mul,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right u

lemma point_equation (h : F.totalDegree ≤ d) (p : P)
    (ok : ∀ i ∈ S, lead F (t i) ≠ 0)
    (z : ∀ i ∈ S, value F (p.1+v i,p.2+t i*v i)=0) :
    Equation S t v F.totalDegree d (coeffLine F p 0 F.totalDegree) := by
  refine ⟨(coeff_bound ..).trans h,?_,fun i => -coeffLine F p 0 i.val,?_,?_⟩
  · intro i hi
    rw [restrict_lead]
    exact ok _ hi
  · intro i
    rw [natDegree_neg]
    exact (coeff_bound ..).trans h
  exact fun i hi => restrict_zero F p (z i hi)

def displacement (p : P) (x : I → P) (i : I) := (x i).1-p.1

def direction (p x : P) := (x.2-p.2)/(x.1-p.1)

lemma end_eq (p : P) (x : I → P) (i : I) (a : (x i).1 ≠ p.1) :
    (p.1+displacement p x i,p.2+direction p (x i)*displacement p x i)=x i := by
  rw [displacement,direction,div_mul_cancel₀ _ (sub_ne_zero.mpr a),add_sub_cancel,add_sub_cancel]

lemma other_eq (p : P) (x y : I → P) (i : I) (a : (x i).1 ≠ p.1)
    (b : GreenHeight.orient (x i) (y i) p=0) :
    (p.1+displacement p y i,p.2+direction p (x i)*displacement p y i)=y i := by
  apply Prod.ext
  · simp [displacement]
  simp only [displacement,direction]
  have e := sub_ne_zero.mpr a
  field_simp
  simp only [GreenHeight.orient,wedge,Prod.fst_sub,Prod.snd_sub] at b
  linarith only [b]

end GreenAxis
end

/- # Eliminating the common secant slope at a fixed pivot -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}

lemma fixed_columns (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (hi : i ∈ S) : (x i).1 ≠ p.1 := by
  rw [← hz i hi]
  exact fun q => h.xz.ne i hi (h.inj (h.fst i hi) (h.piv i hi) q)

def projected (x y : I → P) (i : I) := ((x i).1,(y i).1)

lemma Drawing.eliminate (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (hz : ∀ i ∈ S, z i=p)
    (ok : ∀ i ∈ S, lead F (direction p (x i)) ≠ 0 ∧ lead G (direction p (x i)) ≠ 0) :
    ∃ H : Curve, H ≠ 0 ∧ H.totalDegree ≤ 2*extent d ∧
      ∀ i ∈ S, value H (projected x y i)=0 := by
  let T (i : I) := direction p (x i)
  have e := point_equation (v:=displacement p x) (t:=T) f.ldeg p (fun i hi => (ok i hi).1)
    (fun i hi => by unfold T;rw [end_eq p x i (fixed_columns h hz hi)];exact l.left i hi)
  have b := point_equation (v:=displacement p y) (t:=T) f.rdeg p (fun i hi => (ok i hi).2)
    (fun i hi => by
      unfold T
      rw [other_eq p x y i (fixed_columns h hz hi) (by rw [← hz i hi];exact h.col i hi)]
      exact l.right i hi)
  obtain ⟨H,n,c,u⟩ := e.eliminate b ((by decide : 0 < 2).trans_le f.left.deg)
    ((by decide : 0 < 2).trans_le f.right.deg) f.ldeg f.rdeg
  let a : P := (-p.1,-p.1)
  refine ⟨GreenGrid.move a H,move_nonzero n _,(GreenGrid.move_degree ..).trans c,?_⟩
  intro i hi
  rw [GreenGrid.move_eval]
  exact u i hi

lemma Drawing.one_direction (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (e : ∀ i ∈ S, direction p (x i)=t) : S.card ≤ k := by
  rw [← card_image_of_injOn (h.xz.fixed hz)]
  apply capped_of_green h.cap _ (image_subset_iff.mpr h.fst) p (1,t)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have a := end_eq p x i (fixed_columns h hz hi)
  rw [e i hi,mul_comm t] at a
  refine ⟨displacement p x i,a.symm.trans ?_⟩
  ext <;> simp

lemma Drawing.bad_directions (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (f : Nonlinear F) (fd : F.totalDegree ≤ d) :
    (S.filter fun i => lead F (direction p (x i))=0).card ≤ d*k := by
  let g := GreenSecants.coeffLine F p 0 F.totalDegree
  have ne : g ≠ 0 := by
    obtain ⟨t,a⟩ := (lead_generic f.ir.ne_zero).exists
    rw [← restrict_lead F p] at a
    intro e
    exact a (by change g.eval t=0;rw [e,Polynomial.eval_zero])
  have b := (Multiset.toFinset_card_le g.roots).trans
    (g.card_roots'.trans ((GreenSecants.coeff_bound ..).trans fd))
  apply le_trans _ (Nat.mul_le_mul_right _ b)
  apply part_le (f:=fun i => direction p (x i))
  · intro i hi
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ne,Polynomial.IsRoot.def]
    exact (restrict_lead F p _).trans (mem_filter.mp hi).2
  intro t _
  exact (h.mono ((filter_subset ..).trans (filter_subset ..))).one_direction
    (fun i hi => hz _ (mem_filter.mp (mem_filter.mp hi).1).1)
    (fun _ q => (mem_filter.mp q).2)

end GreenAxis
end

/- # Projecting a list of collinear triples onto the two abscissae -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}

def regularized (S : Finset I) (x : I → P) (p : P) (F G : Curve) :=
  S.filter fun i => lead F (direction p (x i)) ≠ 0 ∧ lead G (direction p (x i)) ≠ 0

lemma Drawing.most (h : Drawing A k S x y z) (f : Family F G d) (hz : ∀ i ∈ S, z i=p) :
    S.card ≤ (regularized S x p F G).card+2*d*k := by
  let V (H : Curve) := S.filter fun i => lead H (direction p (x i))=0
  have b : S ⊆ regularized S x p F G ∪ (V F ∪ V G) := by
    intro i hi
    simp only [mem_union,mem_filter,regularized,V,hi,true_and]
    tauto
  apply ((card_le_card b).trans (card_union_le ..)).trans
  exact Nat.add_le_add_left ((card_union_le ..).trans
    ((Nat.add_le_add (h.bad_directions hz f.left f.ldeg)
      (h.bad_directions hz f.right f.rdeg)).trans (le_of_eq (by ring)))) _

theorem Drawing.project (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (hz : ∀ i ∈ S, z i=p) :
    ∃ R ⊆ S, S.card ≤ R.card+2*d*k ∧ ∃ H : Curve, H ≠ 0 ∧ H.totalDegree ≤ 2*extent d ∧
      ∀ i ∈ R, value H (projected x y i)=0 := by
  let R := regularized S x p F G
  have sub : R ⊆ S := filter_subset ..
  exact ⟨R,sub,h.most f hz,(h.mono sub).eliminate f (l.mono sub)
    (fun i hi => hz i (sub hi)) (fun _ q => (mem_filter.mp q).2)⟩

lemma Drawing.grid (h : Drawing A k S x y z) {w : P → ℕ} (a : Columns A N w) :
    S.image (projected x y) ⊆ GreenGrid.grid N := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain b := h.fst i hi
  obtain c := h.snd i hi
  exact mem_image.mpr ⟨(w (x i),w (y i)),mem_product.mpr ⟨mem_range.mpr (a.bound _ b),
    mem_range.mpr (a.bound _ c)⟩,Prod.ext (a.coord _ b) (a.coord _ c)⟩

lemma Drawing.nonlinear (h : Drawing A k S x y z) {w : P → ℕ} (a : Columns A N w)
    (f : Nonlinear F) (fd : F.totalDegree ≤ d) (hr : 0 < r)
    (b : ∀ i ∈ S, value F (projected x y i)=0) : S.card ≤ GreenGrid.arcCost N r d := by
  have e : Set.InjOn (projected x y) (↑S) := h.pairs
  rw [← card_image_of_injOn e]
  apply GreenGrid.arc_count f.ir fd f.deg hr (h.grid a)
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact b i hi

end GreenAxis
end
