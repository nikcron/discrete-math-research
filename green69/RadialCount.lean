import TestPolynomial

/-! # Label pairs for algebraic correspondences along rays

Given a finite planar set with few marks on any curve of degree at
most 9d, use the same partition for both roles of every row. At each
center a consider pairs (z,y) with y=a+t(z-a) and p(z,t)=0. No z
or y repeats in its role, but the polynomial p of degree bounded by
d may vary arbitrarily with a.

GreenForms.row_bound gives a linear bound in the number of blocks
for the number of pairs of labels in any row. It includes multiple
roots, leading coefficient exceptions and both endpoints on the
partition curve. The implied constant depends only on d and the
bound on the number of collinear marks.
-/

/- # Pulling a polynomial back along rays through a prescribed mark -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open MvPolynomial
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

def project (a : P) (e : P × ℝ) : P := e.2 • (e.1-a) + a
def reverse (a : P) (e : P × ℝ) : P × ℝ := (project a e,e.2⁻¹)

lemma project_reverse (a : P) (u : e.2 ≠ 0) : project a (reverse a e)=e.1 := by
  simp only [project,reverse,add_sub_cancel_right]
  rw [inv_smul_smul₀ u,sub_add_cancel]

lemma reverse_reverse (a : P) (u : e.2 ≠ 0) : reverse a (reverse a e)=e :=
  Prod.ext (project_reverse a u) (inv_inv _)

lemma project_cont (a : P) : Continuous (project a) := by unfold project;fun_prop

def pointForm (a : P) (i : Fin 2) : Form :=
  Polynomial.X * Polynomial.C (X i - C (atPt a i)) + Polynomial.C (C (atPt a i))

lemma pointForm_bound (a : P) (i : Fin 2) : bounded (pointForm a i) 2 := by
  unfold pointForm
  apply bounded.add _ (bounded.const (by simp))
  have e : (X i - C (atPt a i)).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact bounded.X.mul (bounded.const e)

lemma pointForm_eval (a : P) (e : P × ℝ) (i : Fin 2) :
    subst e (pointForm a i) = atPt (project a e) i := by
  rw [pointForm,map_add,map_mul,subst_X,subst_C,subst_C]
  fin_cases i <;> simp [value,project,atPt]

def pull (a : P) : Curve →+* Form :=
  eval₂Hom (Polynomial.C.comp C) (pointForm a)

lemma pull_eval (a : P) (e : P × ℝ) (F : Curve) :
    applyAt (pull a F) e = value F (project a e) := by
  unfold applyAt
  induction F using MvPolynomial.induction_on with
  | C c => simp [pull,subst_C,value]
  | add p q hp hq => simp only [map_add,hp,hq,value]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,show pull a (X i)=pointForm a i from eval₂Hom_X' ..,pointForm_eval]
    simp [value]

lemma pull_bound (a : P) (b : F.totalDegree ≤ d) : bounded (pull a F) (2*d) := by
  rw [as_sum F,map_sum]
  apply bounded.sum
  intro i hi
  change bounded (eval₂ _ (pointForm a) (monomial i (coeff i F))) _
  rw [eval₂_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  have z : bounded ((Polynomial.C.comp C : ℝ →+* Form) (coeff i F)) 0 :=
    bounded.const (by simp)
  have f := (le_totalDegree hi).trans b
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at f
  apply (z.mul (((pointForm_bound a 0).pow (i 0)).mul ((pointForm_bound a 1).pow (i 1)))).mono
  omega

end GreenForms
end

/- # Reversing the endpoint coordinates along a ray -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

def dual (a : P) (p : Form) :=
  ∑ i ∈ range (p.natDegree+1), pull a (p.coeff i) * Polynomial.X^(p.natDegree-i)

lemma dual_bound (a : P) (b : bounded p d) : bounded (dual a p) (3*d) := by
  apply bounded.sum
  intro i _
  apply ((pull_bound a (b.2 i)).mul (bounded.X.pow (p.natDegree-i))).mono
  have := b.1
  omega

lemma dual_eval (a : P) (p : Form) (u : e.2 ≠ 0) :
    applyAt (dual a p) e = e.2 ^ p.natDegree * applyAt p (reverse a e) := by
  rw [apply_sum p _ le_rfl,mul_sum]
  unfold applyAt dual
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_mul,map_pow,subst_X,← show applyAt (pull a (p.coeff i)) e =
    subst e (pull a (p.coeff i)) from rfl,pull_eval,pow_sub₀ _ u (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp only [reverse,inv_pow]
  ring

lemma dual_zero (a : P) (u : e.2 ≠ 0) (v : applyAt p e=0) :
    applyAt (dual a p) (reverse a e)=0 := by
  rw [dual_eval a p (show (reverse a e).2 ≠ 0 from inv_ne_zero u),reverse_reverse a u,v,mul_zero]

lemma not_all_roots (n : p ≠ 0) : ∃ e : P × ℝ, e.2 ≠ 0 ∧ applyAt p e ≠ 0 := by
  have lc := Polynomial.leadingCoeff_ne_zero.mpr n
  obtain ⟨x,_,h⟩ := GreenTrace.nearby_nonzero (x:=(0:P)) (p:=fun _ => True) lc
    (Eventually.of_forall (fun _ => trivial))
  have g : Set.Infinite {t : ℝ | t ≠ 0} := by
    exact (Set.Ioi_infinite 0).mono fun _ m => ne_of_gt m
  obtain ⟨t,a,b⟩ := g.exists_notMem_finset (p.map (evalPt x)).roots.toFinset
  refine ⟨(x,t),a,?_⟩
  intro e
  exact b (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (specialized_nonzero h)).mpr
    ((map_eval p (x,t)).trans e)))

lemma dual_ne (a : P) (n : p ≠ 0) : dual a p ≠ 0 := by
  obtain ⟨e,u,f⟩ := not_all_roots n
  have h := dual_eval a p (show (reverse a e).2 ≠ 0 from inv_ne_zero u)
  rw [reverse_reverse a u] at h
  have q : applyAt (dual a p) (reverse a e) ≠ 0 :=
    h.symm ▸ mul_ne_zero (pow_ne_zero _ (inv_ne_zero u)) f
  intro z
  exact q (by rw [z];simp [applyAt])

end GreenForms
end

/- # Keeping simple roots in the regular part of both projections -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

def gate (a : P) (p : Form) (R : ℝ) :=
  p.derivative * Polynomial.X * pull a (dual a p).leadingCoeff *
    (Polynomial.C (MvPolynomial.C (R^2)) - Polynomial.X^2)

def active (a : P) (p : Form) (R : ℝ) (e : P × ℝ) :=
  value p.leadingCoeff e.1 ≠ 0 ∧ applyAt p.derivative e ≠ 0 ∧
  e.2 ≠ 0 ∧ value (dual a p).leadingCoeff (project a e) ≠ 0 ∧ |e.2| < R

lemma gate_bound (a : P) (R : ℝ) (b : bounded p d) : bounded (gate a p R) (7*d+3) := by
  have t := pull_bound a (dual_bound a b).2.leading
  have h : bounded (Polynomial.C (MvPolynomial.C (R^2)) - Polynomial.X^2) 2 :=
    (bounded.const (by rw [MvPolynomial.totalDegree_C];omega)).sub (bounded.X.pow 2)
  exact ((((b.derivative.mul bounded.X).mul t).mul h).mono (by omega))

lemma gate_value (a : P) (R : ℝ) (p : Form) (e : P × ℝ) :
    applyAt (gate a p R) e = applyAt p.derivative e*e.2*
      value (dual a p).leadingCoeff (project a e) * (R^2-e.2^2) := by
  have h := pull_eval a e (dual a p).leadingCoeff
  unfold gate
  unfold applyAt at h ⊢
  rw [map_mul,map_mul,map_mul,subst_X,h,map_sub,subst_C,map_pow (subst e),subst_X]
  simp [value]

lemma active_iff :
    active a p R e ↔ value p.leadingCoeff e.1 ≠ 0 ∧ applyAt (gate a p R) e ≠ 0 ∧ |e.2| < R := by
  rw [gate_value]
  simp only [active,mul_ne_zero_iff]
  constructor
  · rintro ⟨l,h,n,u,b⟩
    refine ⟨l,⟨⟨⟨h,n⟩,u⟩,?_⟩,b⟩
    have m := pow_lt_pow_left₀ b (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at m
    exact sub_ne_zero.mpr m.ne'
  rintro ⟨l,⟨⟨⟨h,n⟩,u⟩,_⟩,b⟩
  exact ⟨l,h,n,u,b⟩

lemma active_open (h : active a p R e) : ∀ᶠ u in 𝓝 e, active a p R u := by
  obtain ⟨l,q,v⟩ := active_iff.mp h
  have b : ∀ᶠ u : P × ℝ in 𝓝 e, value p.leadingCoeff u.1 ≠ 0 :=
    ((GreenGrid.value_cont _).comp continuous_fst).continuousAt.eventually_ne l
  have c : ∀ᶠ u : P × ℝ in 𝓝 e, |u.2| < R :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds v)
  filter_upwards [b,(continuous_apply _).continuousAt.eventually_ne q,c] with u hu su t
  exact active_iff.mpr ⟨hu,su,t⟩

end GreenForms
end

/- # A controlled exceptional polynomial for both tests -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

lemma activity_local (h : locks p (gate a p R) G H)
    (g : value G e.1=0) (non : value H e.1 ≠ 0) (lc : value p.leadingCoeff e.1 ≠ 0) :
    ∀ᶠ u in 𝓝 e, value G u.1=0 → applyAt p u=0 → (active a p R u ↔ active a p R e) := by
  by_cases z : applyAt (gate a p R) e=0
  · filter_upwards [h e g non lc] with u hu ug up
    simp [active_iff,z,(hu ug up).mpr z]
  have sep : |e.2| ≠ R := by
    intro w
    apply z
    rw [gate_value,← w,sq_abs,sub_self,mul_zero]
  rcases sep.lt_or_gt with lo|hi
  · have ac := (active_iff (a:=a) (p:=p)).mpr ⟨lc,z,lo⟩
    filter_upwards [active_open ac] with u hu _ _
    exact iff_of_true hu ac
  have b : ∀ᶠ u : P × ℝ in 𝓝 e, R < |u.2| :=
    continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hi)
  filter_upwards [b] with u hu _ _
  exact iff_of_false (fun x => hu.not_ge x.2.2.2.2.le) (fun x => hi.not_ge x.2.2.2.2.le)

def steady (a : P) (p : Form) (R : ℝ) (G H F : Curve) :=
  ∀ e : P × ℝ, value G e.1=0 → value H e.1 ≠ 0 →
    ∀ᶠ u in 𝓝 e, value G u.1=0 → applyAt p u=0 →
      (active a p R u ↔ active a p R e) ∧
        (value F (project a u)=0 ↔ value F (project a e)=0)

def barrierCost (d : ℕ) := d+toll d*(7*d+3)+2*toll d

theorem barrier (f : G=0 ∨ Irreducible G) (a : P) (R : ℝ) (F : Curve)
    (b : bounded p d) (pos : 0 < p.natDegree) (lc : ¬G ∣ p.leadingCoeff) :
    ∃ H, ¬G ∣ H ∧ H.totalDegree ≤ barrierCost d*(F.totalDegree+1) ∧ steady a p R G H F := by
  obtain ⟨I,m,i,u⟩ := lock f b pos (gate_bound a R b)
  obtain ⟨J,n,j,v⟩ := lock f b pos (pull_bound a (F:=F) le_rfl)
  let H := p.leadingCoeff*I*J
  refine ⟨H,factors_avoid f (factors_avoid f lc m) n,?_,?_⟩
  · apply (MvPolynomial.totalDegree_mul ..).trans
    have e := (MvPolynomial.totalDegree_mul p.leadingCoeff I).trans (Nat.add_le_add b.2.leading i)
    unfold barrierCost
    linarith only [e,j,Nat.zero_le (d*F.totalDegree),Nat.zero_le (toll d),
      Nat.zero_le (toll d*(7*d+3)*F.totalDegree)]
  intro e g nz
  have q : value p.leadingCoeff e.1 ≠ 0 ∧ value I e.1 ≠ 0 ∧ value J e.1 ≠ 0 := by
    simpa only [H,value,map_mul,mul_ne_zero_iff,and_assoc] using nz
  filter_upwards [activity_local u g q.2.1 q.1,v e g q.2.2 q.1] with s h t sg sp
  exact ⟨h sg sp,by simpa only [pull_eval] using t sg sp⟩

end GreenForms
end

/- # Bounding all preimages of finitely many punctures -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

lemma active_forward (b : bounded p d) (x : P) (V : Finset ℝ)
    (ok : ∀ t ∈ V, applyAt p (x,t)=0 ∧ active a p R (x,t)) : V.card ≤ d := by
  rcases V.eq_empty_or_nonempty with h|⟨t,ht⟩
  · simp [h]
  exact (vertical_count (x:=x) (ok t ht).2.1 (fun _ q => (ok _ q).1)).trans b.1

def returns (a : P) (p : Form) (R : ℝ) (y z : P) :=
  ∃ t : ℝ, applyAt p (z,t)=0 ∧ active a p R (z,t) ∧ project a (z,t)=y

lemma returns_bound (b : bounded p d) (ok : ∀ z ∈ S, returns a p R y z) :
    S.card ≤ 3*d := by
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  unfold returns at ok
  choose! t z u e using ok
  have inv (x) (hx : x ∈ S) : project a (y,(t x)⁻¹)=x := by
    have h := project_reverse a (u x hx).2.2.1
    unfold reverse at h
    rw [e x hx] at h
    exact h
  let f (x : P) := (t x)⁻¹
  have inj : Set.InjOn f (↑S : Set P) := by
    intro x hx z hz v
    exact (inv _ hx).symm.trans ((congrArg (fun r => project a (y,r)) v).trans (inv _ hz))
  have lc : value (dual a p).leadingCoeff y ≠ 0 := by
    rw [← e w hw]
    exact (u _ hw).2.2.2.1
  rw [← card_image_of_injOn inj]
  apply le_trans _ (dual_bound a b).1
  apply vertical_count lc
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  have h := dual_zero a (u _ hx).2.2.1 (z _ hx)
  unfold reverse at h
  rw [e x hx] at h
  exact h

lemma preimages (a : P) (R : ℝ) (E : Finset P) (b : bounded p d) :
    ∃ B : Finset P, B.card ≤ E.card*(3*d+1) ∧ E ⊆ B ∧
      ∀ e : P × ℝ, applyAt p e=0 → active a p R e → project a e ∈ E → e.1 ∈ B := by
  have c (y) := finite_budget (returns a p R y) (3*d) (fun _ o => returns_bound b o)
  choose V v h using c
  refine ⟨E.biUnion V ∪ E,?_,subset_union_right,?_⟩
  · apply (card_union_le ..).trans
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right ((card_biUnion_le ..).trans
      (sum_le_card_nsmul _ _ _ (fun y _ => v y))) _
  intro e z u w
  exact mem_union_left _ (mem_biUnion.mpr ⟨_,w,(h _ _).mp ⟨e.2,z,u,rfl⟩⟩)

end GreenForms
end

/- # Local constancy of the pair of endpoint labels -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

def key (D : Plan A m) (a : P) (e : P × ℝ) :=
  (D.number e.1,D.number (project a e))

def useRoot (D : Plan A m) (G : Curve) (a : P) (p : Form) (R : ℝ) (e : P × ℝ) :=
  active a p R e ∧ (G=0 → value D.cells.poly (project a e) ≠ 0)

def protects (D : Plan A m) (G B : Curve) (a : P) (p : Form) (R : ℝ) :=
  ∀ e : P × ℝ, value G e.1=0 → value B e.1 ≠ 0 → applyAt p e=0 →
    useRoot D G a p R e → e.1 ∉ D.holes ∧ project a e ∉ D.holes ∧
      ∀ᶠ u in 𝓝 e, value G u.1=0 → (value D.cells.poly u.1=0 ↔ value D.cells.poly e.1=0)

lemma steady.accepted (b : steady a p R G H D.cells.poly)
    (g : value G e.1=0) (nz : value H e.1 ≠ 0) :
    ∀ᶠ u in 𝓝 e, value G u.1=0 → applyAt p u=0 →
      (useRoot D G a p R u ↔ useRoot D G a p R e) := by
  filter_upwards [b e g nz] with u hu ug up
  obtain ⟨v,q⟩ := hu ug up
  simp only [useRoot,v,ne_eq,q]

lemma consistent_pair (b : steady a p R G H D.cells.poly) {B : Curve}
    (protect : protects D G B a p R) :
    consistent (H*B) G (applyAt p) (useRoot D G a p R) (key D a) := by
  intro e g nz z
  have v : value H e.1 ≠ 0 ∧ value B e.1 ≠ 0 := by
    simpa only [OrchardRoots.Motion.value,map_mul,mul_ne_zero_iff] using nz
  have acc := b.accepted (D:=D) g v.1
  by_cases q : useRoot D G a p R e
  · obtain ⟨nx,ny,eq⟩ := protect _ g v.2 z q
    have u := (continuous_fst (Y:=ℝ)).continuousAt.eventually (D.number_stable nx)
    have w := (project_cont a).continuousAt.eventually (D.number_stable ny)
    filter_upwards [acc,eq,u,w,b e g v.1] with s h ss x y l k m
    exact ⟨h k m,fun _ => Prod.ext (x (ss k)) (y (l k m).2)⟩
  filter_upwards [acc] with s h k m
  exact ⟨h k m,fun y => (q y).elim⟩

lemma make_branch (pb : bounded p d) (b : steady a p R G H D.cells.poly) {B : Curve}
    (protect : protects D G B a p R) :
    Branch (H*B) G (applyAt p) (useRoot D G a p R) (key D a) d := by
  refine ⟨continuous_apply p,?_,⟨R,?_⟩,consistent_pair b protect,?_⟩
  · exact fun s _ q => ⟨_,q.1.2.1,partial_apply p s⟩
  · exact fun _ h => abs_le.mp h.1.2.2.2.2.le
  exact fun x V q => active_forward (a:=a) (R:=R) pb x V (fun _ z => ⟨(q _ z).1,(q _ z).2.1⟩)

end GreenForms
end

/- # The bound for pairs outside the partition curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

lemma outer_protected (D : Plan A m) (a : P) (p : Form) (R : ℝ) :
    protects D 0 D.cells.poly a p R := by
  intro e _ nz _ v
  refine ⟨mt D.holes_wall nz,mt D.holes_wall (v.2 rfl),?_⟩
  have b : ∀ᶠ u : P × ℝ in 𝓝 e, value D.cells.poly u.1 ≠ 0 :=
    ((value_cont _).comp continuous_fst).continuousAt.eventually_ne nz
  filter_upwards [b] with u hu _
  exact iff_of_false hu nz

lemma outer_open (e : P × ℝ) (nz : value D.cells.poly e.1 ≠ 0)
    (v : useRoot D 0 a p R e) :
    ∀ᶠ u in 𝓝 e, applyAt p u=0 → useRoot D 0 a p R u ∧ key D a u=key D a e := by
  have ny := v.2 rfl
  have u := (continuous_fst (Y:=ℝ)).continuousAt.eventually (D.number_stable (mt D.holes_wall nz))
  have w := (project_cont a).continuousAt.eventually (D.number_stable (mt D.holes_wall ny))
  have l : ∀ᶠ u : P × ℝ in 𝓝 e, value D.cells.poly u.1 ≠ 0 :=
    ((value_cont _).comp continuous_fst).continuousAt.eventually_ne nz
  have q : ∀ᶠ u in 𝓝 e, value D.cells.poly (project a u) ≠ 0 :=
    ((value_cont _).comp (project_cont a)).continuousAt.eventually_ne ny
  filter_upwards [active_open v.1,l,q,u,w] with s h g i x y _
  exact ⟨⟨h,fun _ => i⟩,Prod.ext (x (iff_of_false g nz)) (y (iff_of_false i ny))⟩

def outerCost (d : ℕ) := (2*barrierCost d+2)^2*2050*d

lemma outer_degree (D : Plan A m)
    (b : H.totalDegree ≤ barrierCost d*(D.cells.poly.totalDegree+1)) :
    (2*(H*D.cells.poly).totalDegree+2)^2*d ≤ outerCost d*(A.card/m+1) := by
  have e := (MvPolynomial.totalDegree_mul H D.cells.poly).trans (Nat.add_le_add_right b _)
  have f : (D.cells.poly.totalDegree+1)^2 ≤ 2050*(A.card/m+1) := by
    have := D.size
    nlinarith only [this,Nat.zero_le (A.card/m),sq_nonneg ((D.cells.poly.totalDegree:ℤ)-1)]
  calc
    _ ≤ ((2*barrierCost d+2)*(D.cells.poly.totalDegree+1))^2*d :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by linarith only [e]) 2)
    _ = (2*barrierCost d+2)^2*(D.cells.poly.totalDegree+1)^2*d := by rw [mul_pow]
    _ ≤ (2*barrierCost d+2)^2*(2050*(A.card/m+1))*d := by gcongr
    _ = _ := by unfold outerCost;ring

theorem outside (D : Plan A m) (a : P) (R : ℝ) (b : bounded p d) (pos : 0 < p.natDegree)
    (h : ∀ e ∈ L, applyAt p e=0 ∧ active a p R e ∧ value D.cells.poly e.1 ≠ 0 ∧
      value D.cells.poly (project a e) ≠ 0) :
    (L.image (key D a)).card ≤ outerCost d*(A.card/m+1) := by
  have lc : ¬(0:Curve) ∣ p.leadingCoeff := by
    rw [zero_dvd_iff,Polynomial.leadingCoeff_eq_zero]
    intro q
    simp [q] at pos
  obtain ⟨H,n,c,t⟩ := barrier (.inl rfl) a R D.cells.poly b pos lc
  rw [zero_dvd_iff] at n
  apply le_trans _ (outer_degree D c)
  have w := (make_branch b t (outer_protected D a p R)).open_bound (mul_ne_zero n D.cells.nz) L
    (fun e he => by
      obtain ⟨z,u,nx,ny⟩ := h e he
      exact ⟨z,⟨u,fun _ => ny⟩,outer_open e nx ⟨u,fun _ => ny⟩⟩)
  convert! w using 3

end GreenForms
end

/- # Avoiding exceptional points on the two projections at once -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

def excludes (D : Plan A m) (a : P) (p : Form) (R : ℝ) (S : Finset P) :=
  D.holes ⊆ S ∧ ∀ e : P × ℝ, applyAt p e=0 → active a p R e → project a e ∈ D.holes → e.1 ∈ S

lemma wall_protected (g : G ∈ D.W) (ex : excludes D a p R S) {Q : Curve}
    (cut : ∀ x ∈ piece S D.W G, value Q x=0) :
    protects D G (rest D.W G*Q) a p R := by
  intro e z nz v w
  have b : value (rest D.W G) e.1 ≠ 0 ∧ value Q e.1 ≠ 0 := by
    simpa only [OrchardRoots.Motion.value,map_mul,mul_ne_zero_iff] using nz
  have ne : e.1 ∉ S := fun u => b.2 (cut _ (mem_filter.mpr ⟨u,z,b.1⟩))
  refine ⟨fun h => ne (ex.1 h), fun h => ne (ex.2 _ v w.1 h), ?_⟩
  exact Eventually.of_forall fun s h =>
    iff_of_true ((D.cov.locus _).mpr ⟨_,g,h⟩) ((D.cov.locus _).mpr ⟨_,g,z⟩)

def sheetCost (d k : ℕ) := (2*d+1)*(barrierCost d+65)+3*d+2*k

def weight (D : Plan A m) (S : Finset P) (G : Curve) :=
  G.totalDegree*(D.cells.poly.totalDegree+1)+G.totalDegree^2+(piece S D.W G).card+1

lemma cut_price (D : Plan A m) (G : Curve) (S : Finset P) {Q : Curve} (d k : ℕ)
    (b : H.totalDegree ≤ barrierCost d*(D.cells.poly.totalDegree+1))
    (q : G.totalDegree*Q.totalDegree ≤ 64*(G.totalDegree^2+(piece S D.W G).card+1)) :
    let U := H*(rest D.W G*Q)
    (G.totalDegree*(2*U.totalDegree+2)+G.totalDegree^2)*d + G.totalDegree*U.totalDegree ≤
      sheetCost d k*weight D S G := by
  intro U
  have v : U.totalDegree ≤ barrierCost d*(D.cells.poly.totalDegree+1)+
      (D.cells.poly.totalDegree+Q.totalDegree) :=
    (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add b
      ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add_right (D.cov.rest_degree G) _)))
  have l : G.totalDegree*U.totalDegree ≤ (barrierCost d+65)*weight D S G := by
    apply (Nat.mul_le_mul_left _ v).trans
    unfold weight
    linarith only [q,Nat.zero_le (G.totalDegree*D.cells.poly.totalDegree),
      Nat.zero_le G.totalDegree,Nat.zero_le (barrierCost d*G.totalDegree^2),
      Nat.zero_le (barrierCost d*(piece S D.W G).card),Nat.zero_le (barrierCost d),
      Nat.zero_le (piece S D.W G).card,Nat.zero_le (G.totalDegree^2)]
  have t : 2*G.totalDegree+G.totalDegree^2 ≤ 3*weight D S G := by
    unfold weight
    linarith only [Nat.zero_le (G.totalDegree*D.cells.poly.totalDegree),Nat.zero_le G.totalDegree,
      Nat.zero_le (G.totalDegree^2),Nat.zero_le (piece S D.W G).card]
  unfold sheetCost
  linarith only [Nat.mul_le_mul_left (2*d+1) l,Nat.mul_le_mul_right d t,
    Nat.zero_le (k*weight D S G)]


end GreenForms
end

/- # Counting all pairs above one component -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

lemma inject_count {I : Type} {T : Finset I} {f : I → P}
    (i : Set.InjOn f (↑T : Set I)) (h : ∀ s ∈ T, f s ∈ A ∧ value G (f s)=0) :
    T.card ≤ (GreenRect.zerosIn A G).card := by
  rw [← card_image_of_injOn i]
  apply card_le_card
  intro x hx
  obtain ⟨s,a,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr (h _ a)

theorem component (cap : Capped A k) (g : G ∈ D.W) (ex : excludes D a p R S)
    (b : bounded p d) (pos : 0 < p.natDegree)
    (inj : Set.InjOn Prod.fst (↑L : Set (P × ℝ)))
    (ok : ∀ e ∈ L, e.1 ∈ A ∧ value G e.1=0 ∧ applyAt p e=0 ∧ active a p R e) :
    (L.image (key D a)).card ≤ sheetCost d k*weight D S G := by
  have ir := D.cov.ir G g
  rcases L.eq_empty_or_nonempty with h|⟨e,he⟩
  · simp [h]
  by_cases high : 2 ≤ G.totalDegree
  · have lc : ¬G ∣ p.leadingCoeff := fun dv =>
      (ok e he).2.2.2.1 (vanishes_mono dv (ok e he).2.1)
    obtain ⟨H,n,c,t⟩ := barrier (.inr ir) a R D.cells.poly b pos lc
    obtain ⟨Q,w,q,v⟩ := punctures ir (piece S D.W G)
    have nd := factors_avoid (.inr ir) n (factors_avoid (.inr ir) (D.cov.rest_ne g) w)
    apply le_trans _ (cut_price D G S d k c q)
    have l := (make_branch b t (wall_protected g ex v)).restricted_bound ir high nd L inj
      (fun r hr => by
        obtain ⟨_,u,f,s⟩ := ok r hr
        exact ⟨u,f,s,fun h => (ir.ne_zero h).elim⟩)
    convert! l using 3
  apply card_image_le.trans
  apply (inject_count (G:=G) (A:=A) inj (fun r h => ⟨(ok r h).1,(ok r h).2.1⟩)).trans
  apply (line_cost cap ir.ne_zero (by omega)).trans
  exact (show 2*k ≤ sheetCost d k from Nat.le_add_left ..).trans
    (Nat.le_mul_of_pos_right _ (by unfold weight;omega))


end GreenForms
end

/- # Sum over components of the partition curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

def wallCost (d k : ℕ) := sheetCost d k*(4096+140000*(3*d+1))

lemma weight_sum (D : Plan A m) (d k : ℕ) (s : S.card ≤ 140000*(A.card/m+1)*(3*d+1)) :
    ∑ G ∈ D.W, sheetCost d k*weight D S G ≤ wallCost d k*(A.card/m+1) := by
  rw [← mul_sum,wallCost,mul_assoc]
  apply Nat.mul_le_mul_left
  unfold weight
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,mul_one]
  have f := D.size
  have t := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans f
  have z := Nat.mul_le_mul_right (D.cells.poly.totalDegree+1) D.cov.cost
  linarith only [s, f,t,z,D.cov.sum_sq,D.num,pieces_sum S D.W]

theorem on_wall (D : Plan A m) (a : P) (R : ℝ) (cap : Capped A k) (mp : 0 < m)
    (b : bounded p d) (pos : 0 < p.natDegree)
    (inj : Set.InjOn Prod.fst (↑L : Set (P × ℝ)))
    (ok : ∀ e ∈ L, e.1 ∈ A ∧ value D.cells.poly e.1=0 ∧ applyAt p e=0 ∧ active a p R e) :
    (L.image (key D a)).card ≤ wallCost d k*(A.card/m+1) := by
  obtain ⟨S,sz,q⟩ := preimages a R D.holes b
  have bs := sz.trans (Nat.mul_le_mul_right _ (D.holes_size mp))
  let V (G : Curve) := L.filter fun e => value G e.1=0
  let U (G : Curve) := (V G).image (key D a)
  have sub : L.image (key D a) ⊆ D.W.biUnion U := by
    intro x hx
    obtain ⟨e,h,rfl⟩ := mem_image.mp hx
    obtain ⟨G,g,y⟩ := (D.cov.locus _).mp (ok e h).2.1
    exact mem_biUnion.mpr ⟨G,g,mem_image.mpr ⟨e,mem_filter.mpr ⟨h,y⟩,rfl⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le ..).trans
  apply le_trans _ (weight_sum D d k bs)
  apply sum_le_sum
  intro G g
  apply component cap g (show excludes D a p R S from q) b pos
    (inj.mono (show (↑(V G) : Set (P × ℝ)) ⊆ ↑L from filter_subset ..))
  intro e h
  obtain ⟨l,y⟩ := mem_filter.mp h
  exact ⟨(ok e l).1,y,(ok e l).2.2⟩


end GreenForms
end

/- # The oriented count on simple bounded roots -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

lemma key_split (L : Finset (P × ℝ)) (f : P × ℝ → ℕ × ℕ) (u : P × ℝ → Prop)
    (l r : ℕ)
    (h : ∀ T ⊆ L, (∀ e ∈ T, u e) → (T.image f).card ≤ l)
    (g : ∀ T ⊆ L, (∀ e ∈ T, ¬u e) → (T.image f).card ≤ r) :
    (L.image f).card ≤ l+r := by
  have t := h (L.filter u) (filter_subset ..) (fun _ a => (mem_filter.mp a).2)
  have w := g (L.filter (fun e => ¬u e)) (filter_subset ..) (fun _ a => (mem_filter.mp a).2)
  apply le_trans _ (Nat.add_le_add t w)
  apply le_trans _ (card_union_le ..)
  rw [← image_union,filter_union_filter_not_eq]

def forward (D : Plan A m) (a : P) (e : P × ℝ) :=
  value D.cells.poly e.1=0 ∨ value D.cells.poly (project a e) ≠ 0

def simpleCost (d k : ℕ) := wallCost d k + outerCost d

theorem simple_count (D : Plan A m) (a : P) (R : ℝ) (cap : Capped A k) (mp : 0 < m)
    (b : bounded p d) (pos : 0 < p.natDegree)
    (inj : Set.InjOn Prod.fst (↑L : Set (P × ℝ)))
    (ok : ∀ e ∈ L, e.1 ∈ A ∧ forward D a e ∧ applyAt p e=0 ∧ active a p R e) :
    (L.image (key D a)).card ≤ simpleCost d k*(A.card/m+1) := by
  rw [simpleCost,add_mul]
  apply key_split _ _ (fun e => value D.cells.poly e.1=0)
  · intro T sub g
    apply on_wall D a R cap mp b pos (inj.mono (show (↑T : Set (P × ℝ)) ⊆ ↑L from sub))
    intro e h
    exact ⟨(ok e (sub h)).1,g e h,(ok e (sub h)).2.2⟩
  intro T sub g
  apply outside D a R b pos
  intro e h
  obtain ⟨_,u,f,v⟩ := ok e (sub h)
  exact ⟨f,v,g e h,u.resolve_left (g e h)⟩


end GreenForms
end

/- # Rows and the exceptions from leading coefficients -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

structure Row (A : Finset P) (a : P) (L : Finset (P × ℝ)) : Prop where
  left : Set.InjOn Prod.fst (↑L : Set (P × ℝ))
  right : Set.InjOn (project a) (↑L : Set (P × ℝ))
  marks : ∀ e ∈ L, e.1 ∈ A ∧ project a e ∈ A ∧ e.2 ≠ 0

def Sparse (A : Finset P) (d m : ℕ) :=
  ∀ F : Curve, F ≠ 0 → F.totalDegree ≤ d → (GreenRect.zerosIn A F).card ≤ A.card/m+1

lemma Row.sub (h : Row A a L) {T} (s : T ⊆ L) : Row A a T :=
  ⟨h.left.mono (show (↑T : Set (P × ℝ)) ⊆ ↑L from s),
   h.right.mono (show (↑T : Set (P × ℝ)) ⊆ ↑L from s),fun _ x => h.marks _ (s x)⟩

lemma Sparse.mono (h : Sparse A d m) (t : r ≤ d) : Sparse A r m :=
  fun _ n g => h _ n (g.trans t)

lemma Row.left_count (h : Row A a L) (s : Sparse A d m) (n : p ≠ 0)
    (b : bounded p d) (ok : ∀ e ∈ L, value p.leadingCoeff e.1=0) :
    L.card ≤ A.card/m+1 :=
  (inject_count h.left (fun e he => ⟨(h.marks e he).1,ok e he⟩)).trans
    (s _ (Polynomial.leadingCoeff_ne_zero.mpr n) b.2.leading)

lemma Row.right_count (h : Row A a L) (s : Sparse A (3*d) m) (n : p ≠ 0)
    (b : bounded p d) (ok : ∀ e ∈ L, value (dual a p).leadingCoeff (project a e)=0) :
    L.card ≤ A.card/m+1 :=
  (inject_count h.right (fun e he => ⟨(h.marks e he).2.1,ok e he⟩)).trans
    (s _ (Polynomial.leadingCoeff_ne_zero.mpr (dual_ne _ n)) (dual_bound a b).2.leading)

lemma height_bound (L : Finset (P × ℝ)) : ∃ R : ℝ, ∀ e ∈ L, |e.2| < R := by
  obtain ⟨R,u⟩ := (L.finite_toSet.image (fun e => |e.2|)).bddAbove
  exact ⟨R+1,fun e h => lt_of_le_of_lt (u ⟨e,h,rfl⟩) (lt_add_one R)⟩

def rowCost (d k : ℕ) := 1+(1+simpleCost d k)

theorem regular_count (D : Plan A m) (cap : Capped A k) (mp : 0 < m)
    (s : Sparse A (3*d) m) (h : Row A a L) (n : p ≠ 0) (b : bounded p d)
    (pos : 0 < p.natDegree)
    (ok : ∀ e ∈ L, applyAt p e=0 ∧ forward D a e ∧ applyAt p.derivative e ≠ 0) :
    (L.image (key D a)).card ≤ rowCost d k*(A.card/m+1) := by
  rw [rowCost,add_mul,add_mul,one_mul]
  apply key_split _ _ (fun e => value p.leadingCoeff e.1=0)
  · intro T sub g
    exact card_image_le.trans ((h.sub sub).left_count (s.mono (by omega)) n b g)
  intro T sub g
  apply key_split _ _ (fun e => value (dual a p).leadingCoeff (project a e)=0)
  · intro U u v
    exact card_image_le.trans ((h.sub (u.trans sub)).right_count s n b v)
  intro U u v
  obtain ⟨R,r⟩ := height_bound U
  have t := h.sub (u.trans sub)
  apply simple_count D a R cap mp b pos t.left
  intro e he
  obtain ⟨z,f,q⟩ := ok e (sub (u he))
  obtain ⟨x,_,w⟩ := t.marks e he
  exact ⟨x,f,z,g e (u he),q,w,v e he,r e he⟩


end GreenForms
end

/- # Remove repeated roots by descending in the univariate degree -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

lemma constant_root (z : p.natDegree=0) (h : applyAt p e=0) :
    value p.leadingCoeff e.1=0 := by
  rw [Polynomial.leadingCoeff,z,← subst_C,← Polynomial.eq_C_of_natDegree_eq_zero z]
  exact h

lemma bounded_rows (D : Plan A m) (cap : Capped A k) (mp : 0 < m)
    (s : Sparse A (3*d) m) (h : Row A a L) (n : p ≠ 0) (b : bounded p d)
    (ok : ∀ e ∈ L, applyAt p e=0 ∧ forward D a e) :
    (L.image (key D a)).card ≤ (p.natDegree+1)*(rowCost d k*(A.card/m+1)) := by
  generalize eq : p.natDegree=r
  induction r using Nat.strong_induction_on generalizing p L with
  | h r ih =>
    rcases Nat.eq_zero_or_pos p.natDegree with z|pos
    · have c := h.left_count (s.mono (by omega)) n b (fun e he => constant_root z (ok e he).1)
      apply card_image_le.trans (c.trans _)
      exact (Nat.le_mul_of_pos_left _ (show 0 < rowCost d k by unfold rowCost;omega)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
    rw [add_mul,one_mul]
    apply key_split _ _ (fun e => applyAt p.derivative e=0)
    · intro T sub g
      have l := Polynomial.natDegree_derivative_lt pos.ne'
      apply le_trans _ (Nat.mul_le_mul_right _ (show p.derivative.natDegree+1 ≤ r by omega))
      exact ih _ (by omega) (h.sub sub) (Polynomial.derivative_ne_zero.mpr pos.ne')
        b.derivative (fun e he => ⟨g e he,(ok e (sub he)).2⟩) rfl
    intro T sub g
    exact regular_count D cap mp s (h.sub sub) n b pos (fun e he =>
      ⟨(ok e (sub he)).1,(ok e (sub he)).2,g e he⟩)

def orientedCost (d k : ℕ) := (d+1)*rowCost d k

theorem oriented (D : Plan A m) (cap : Capped A k) (mp : 0 < m)
    (s : Sparse A (3*d) m) (h : Row A a L) (n : p ≠ 0) (b : bounded p d)
    (ok : ∀ e ∈ L, applyAt p e=0 ∧ forward D a e) :
    (L.image (key D a)).card ≤ orientedCost d k*(A.card/m+1) := by
  rw [orientedCost,mul_assoc]
  exact (bounded_rows D cap mp s h n b ok).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right b.1 _))


end GreenForms
end

/- # The label bound for one radial algebraic relation -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open GreenTrace GreenGrid
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {R : ℝ} {D : Plan A m} {L : Finset (P × ℝ)}

lemma Row.back (h : Row A a L) : Row A a (L.image (reverse a)) := by
  constructor
  · intro x hx y hy e
    obtain ⟨s,u,rfl⟩ := mem_image.mp hx
    obtain ⟨t,v,rfl⟩ := mem_image.mp hy
    exact congrArg (reverse a) (h.right u v e)
  · intro x hx y hy e
    obtain ⟨s,u,rfl⟩ := mem_image.mp hx
    obtain ⟨t,v,rfl⟩ := mem_image.mp hy
    rw [project_reverse a (h.marks s u).2.2,project_reverse a (h.marks t v).2.2] at e
    exact congrArg (reverse a) (h.left u v e)
  intro x hx
  obtain ⟨s,u,rfl⟩ := mem_image.mp hx
  obtain ⟨m,n,q⟩ := h.marks _ u
  rw [project_reverse a q]
  exact ⟨n,m,inv_ne_zero q⟩

lemma reversed_keys (D : Plan A m) (h : Row A a L) :
    (L.image (key D a)).card ≤ ((L.image (reverse a)).image (key D a)).card := by
  apply le_trans _ (card_image_le (f:=Prod.swap))
  apply card_le_card
  intro x hx
  obtain ⟨e,u,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem _ u),?_⟩
  simp only [key,project_reverse a (h.marks _ u).2.2,Prod.swap_prod_mk]
  rfl

def traceCost (d k : ℕ) := orientedCost d k + orientedCost (3*d) k

/-- Each endpoint occurs at most once in its own role. The equation may
depend on the center. The partition depends only on the common set A. -/
theorem row_bound (D : Plan A m) (cap : Capped A k) (mp : 0 < m)
    (s : Sparse A (9*d) m) (h : Row A a L) (n : p ≠ 0) (b : bounded p d)
    (ok : ∀ e ∈ L, applyAt p e=0) :
    (L.image (key D a)).card ≤ traceCost d k*(A.card/m+1) := by
  rw [traceCost,add_mul]
  apply key_split _ _ (forward D a)
  · intro T sub g
    exact oriented D cap mp (s.mono (by omega)) (h.sub sub) n b
      (fun e he => ⟨ok e (sub he),g e he⟩)
  intro T sub g
  apply (reversed_keys D (h.sub sub)).trans
  apply oriented D cap mp (s.mono (by omega)) (h.sub sub).back (dual_ne _ n) (dual_bound a b)
  intro x hx
  obtain ⟨e,u,rfl⟩ := mem_image.mp hx
  refine ⟨dual_zero _ (h.marks e (sub u)).2.2 (ok e (sub u)),Or.inl ?_⟩
  exact by_contra fun w => g _ u (Or.inr w)


end GreenForms
end
