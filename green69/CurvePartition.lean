import Bisection

/-! # Polynomial bisection on the plane and on a prescribed irreducible curve

Use OMA.OddZero, OMA.odd_zero and OMA.polynomial_bisection_of_odd_zero
from the credited Bisection prerequisite. We select rectangular
monomial subspaces containing no nonzero multiple of the given curve.
The degree budgets are squared degree for the whole plane, and the
product of the two degrees when restricted to a curve.

See plane_split, curve_split and punctures.
-/

/- # Rectangular families of monomials modulo a curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}

lemma total_le_sum (F : Curve) : F.totalDegree ≤ F.degreeOf 0 + F.degreeOf 1 := by
  apply Finset.sup_le
  intro s h
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  exact Nat.add_le_add (monomial_le_degreeOf _ h) (monomial_le_degreeOf _ h)

lemma high_coord (F : Curve) : ∃ i : Fin 2, F.totalDegree ≤ 2*F.degreeOf i := by
  have := total_le_sum F
  rcases le_total (F.degreeOf 1) (F.degreeOf 0) with a|a
  · exact ⟨0,by omega⟩
  exact ⟨1,by omega⟩

lemma avoid_factor (h : G.degreeOf i < F.degreeOf i) (nz : G ≠ 0) : ¬F ∣ G := by
  rintro ⟨H,rfl⟩
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp nz
  rw [degreeOf_mul_eq p q] at h
  omega

def index (i : Fin 2) (p : Fin r × Fin d) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if i=j then p.1.val else p.2.val

lemma index_apply (i : Fin 2) (p : Fin r × Fin d) (j : Fin 2) :
    index i p j=if i=j then p.1.val else p.2.val := by simp [index]

lemma index_inj (i : Fin 2) : Function.Injective (index (r:=r) (d:=d) i) := by
  intro a b eq
  have u := congrArg (fun t : Fin 2 →₀ ℕ => t i) eq
  obtain ⟨j,hj⟩ := exists_ne i
  have v := congrArg (fun t : Fin 2 →₀ ℕ => t j) eq
  simp only [index_apply,if_true,hj.symm,if_false] at u v
  exact Prod.ext (Fin.ext u) (Fin.ext v)

def entry (i : Fin 2) (p : Fin r × Fin d) : Curve := basisMonomials (Fin 2) ℝ (index i p)

lemma entry_coord (i : Fin 2) (p : Fin r × Fin d) (j : Fin 2) :
    (entry i p).degreeOf j=if i=j then p.1.val else p.2.val := by
  rw [entry,coe_basisMonomials,degreeOf_monomial_eq _ _ one_ne_zero,index_apply]

lemma entry_degree (i : Fin 2) (p : Fin r × Fin d) (le : r ≤ d) :
    (entry i p).totalDegree ≤ 2*d := by
  apply (total_le_sum _).trans
  rw [entry_coord,entry_coord]
  split <;> split <;> omega

end GreenDivide
end

/- # A ham sandwich avoiding a prescribed factor -/

noncomputable section
open scoped Classical
open Finset

namespace GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}

def halves (F : Curve) (A : Finset P) :=
  2*(A.filter (fun x => 0 < value F x)).card ≤ A.card ∧
  2*(A.filter (fun x => value F x < 0)).card ≤ A.card

lemma at_inj : Function.Injective atPt := by
  intro x y e
  exact Prod.ext (congrFun e 0) (congrFun e 1)

lemma sum_coord (i : Fin 2) (u : Fin (m+1) → Fin r × Fin d)
    (v : Fin (m+1) → ℝ) :
    (∑ j, v j • entry i (u j)).degreeOf i < r := by
  have p := (u 0).1.isLt
  have h : (∑ j, v j • entry i (u j)).degreeOf i ≤ r-1 := by
    apply (degreeOf_sum_le ..).trans
    apply Finset.sup_le
    intro j _
    rw [smul_eq_C_mul]
    apply (degreeOf_C_mul_le ..).trans
    rw [entry_coord,if_pos rfl]
    have := (u j).1.isLt
    omega
  omega

lemma divide (F : Curve) (i : Fin 2) (S : Fin m → Finset P)
    (len : m < r*d) (le : r ≤ d) (avoid : F=0 ∨ r ≤ F.degreeOf i) :
    ∃ G : Curve, G ≠ 0 ∧ ¬F ∣ G ∧ G.totalDegree ≤ 2*d ∧ ∀ j, halves G (S j) := by
  obtain ⟨u⟩ : Nonempty (Fin (m+1) ↪ Fin r × Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using len)
  let b := entry i ∘ u
  have ind : LinearIndependent ℝ b :=
    (basisMonomials _ _).linearIndependent.comp (index i ∘ u) ((index_inj i).comp u.injective)
  obtain ⟨v,nz,h⟩ := OMA.polynomial_bisection_of_odd_zero (OMA.odd_zero m)
    (fun j => (S j).image atPt) b ind
  refine ⟨_,nz,?_,?_,?_⟩
  · rcases avoid with h|h
    · simpa only [h,zero_dvd_iff] using nz
    exact avoid_factor ((sum_coord i u v).trans_le h) nz
  · apply totalDegree_finsetSum_le
    exact fun j _ => (totalDegree_smul_le ..).trans (entry_degree i (u j) le)
  intro j
  have q := h j
  simp only [filter_image,card_image_of_injective _ at_inj] at q
  exact q

end GreenDivide
end

/- # Degree budgets for the plane and for a restricted family on one curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}

def sideLen (q j : ℕ) := 2*2^j + 2*(4^j/q+1)
def capDeg (q j : ℕ) := 16*2^j + 4*(4^j/q)

lemma side_sq (q j : ℕ) : 2*4^j < sideLen q j*sideLen q j := by
  have one : 0 < (2:ℕ)^j := by positivity
  have e : (4:ℕ)^j=(2^j)^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
  have low : 2*2^j ≤ sideLen q j := Nat.le_add_right ..
  rw [e]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul low low)
  nlinarith only [sq_pos_of_pos one]

lemma side_box (p : 0 < q) (j : ℕ) : 2*4^j < q*sideLen q j := by
  have t := Nat.lt_mul_div_succ (4^j) p
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left t (by decide : 0 < 2))
  unfold sideLen
  linarith only [Nat.zero_le (q*2^j)]

lemma next_cap (q j : ℕ) : capDeg q j + 4*sideLen q j ≤ capDeg q (j+1) := by
  have e : 4*(4^j/q) ≤ 4^(j+1)/q := by
    by_cases h : q=0
    · simp [h]
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)).mpr
    rw [mul_assoc,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have := show 0 < (2:ℕ)^j by positivity
  unfold capDeg sideLen
  rw [pow_succ 2]
  omega

lemma divide_step (h : F=0 ∨ Irreducible F) (e : F.totalDegree ≤ 2*F.degreeOf i)
    (j : ℕ) (size : m ≤ 2*4^j) (S : Fin m → Finset P) :
    ∃ G : Curve, G ≠ 0 ∧ ¬F ∣ G ∧ G.totalDegree ≤ 2*sideLen (F.degreeOf i) j ∧
      ∀ a, halves G (S a) := by
  let d := sideLen (F.degreeOf i) j
  by_cases a : F=0 ∨ d ≤ F.degreeOf i
  · exact divide F i S (size.trans_lt (side_sq ..)) le_rfl a
  push Not at a
  have ir := h.resolve_left a.1
  have p : 0 < F.degreeOf i := by
    have := GreenRecords.degree_pos ir.ne_zero ir.not_isUnit
    omega
  exact divide F i S (size.trans_lt (side_box p j)) a.2.le (.inr le_rfl)

end GreenDivide
end

/- # Iterated bisection into disjoint open sets -/

noncomputable section
open scoped Classical
open Finset

namespace GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos1087.erdos_1087.R2.H1.lean#L428-L503 (via LTS Wiki)
-- Adapted to disjoint subsets of the plane, tracking a forbidden factor.
def zones (S : Finset P) (n : ℕ) (G : Curve) :=
  ∃ U : Fin n → Set P, (∀ i, IsOpen (U i)) ∧ (∀ i k, i ≠ k → Disjoint (U i) (U k)) ∧
    (∀ x, value G x ≠ 0 ↔ ∃ i, x ∈ U i) ∧ ∀ i, n*(S.filter fun x => x ∈ U i).card ≤ S.card

lemma zone_step (part : zones S n G) (f : F=0 ∨ Irreducible F)
    (e : F.totalDegree ≤ 2*F.degreeOf i) (j : ℕ) (size : n ≤ 2*4^j) :
    ∃ Q : Curve, Q ≠ 0 ∧ ¬F ∣ Q ∧ Q.totalDegree ≤ 2*sideLen (F.degreeOf i) j ∧
      zones S (n*2) (G*Q) := by
  classical
  obtain ⟨U,ho,hd,hcov,hs⟩ := part
  let T (i : Fin n) := S.filter (fun x ↦ x ∈ U i)
  obtain ⟨Q,hQ,nf,hdeg,hbis⟩ := divide_step f e j size T
  refine ⟨Q,hQ,nf,hdeg,?_⟩
  let e : Fin n × Fin 2 ≃ Fin (n*2) := finProdFinEquiv
  let V (i : Fin n) (k : Fin 2) := U i ∩
    (if k = 0 then {x : P | 0 < value Q x} else {x | value Q x < 0})
  refine ⟨fun t ↦ V (e.symm t).1 (e.symm t).2,?_,?_,?_,?_⟩
  · intro t
    apply (ho _).inter
    split
    · exact isOpen_lt continuous_const (GreenGrid.value_cont Q)
    · exact isOpen_lt (GreenGrid.value_cont Q) continuous_const
  · intro t u htu
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    obtain ⟨⟨i',k'⟩,rfl⟩ := e.surjective u
    simp only [Equiv.symm_apply_apply]
    by_cases h : i = i'
    · subst i'
      have hkk : k ≠ k' := by rintro rfl; exact htu rfl
      fin_cases k <;> fin_cases k' <;>
        simp_all [V, Set.disjoint_left]
      all_goals intros; linarith
    · exact (hd i i' h).mono Set.inter_subset_left Set.inter_subset_left
  · intro x
    rw [show value (G*Q) x=value G x*value Q x from map_mul ..,mul_ne_zero_iff,hcov]
    constructor
    · rintro ⟨⟨i,hi⟩,hx⟩
      rcases lt_or_gt_of_ne hx with hn|hp
      · exact ⟨e (i,1), by simp [V,hi,hn]⟩
      · exact ⟨e (i,0), by simp [V,hi,hp]⟩
    · rintro ⟨t,ht⟩
      obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
      simp only [Equiv.symm_apply_apply] at ht
      refine ⟨⟨i,ht.1⟩,?_⟩
      fin_cases k
      · exact ne_of_gt (by simpa [V] using ht.2)
      · exact ne_of_lt (by simpa [V] using ht.2)
  · intro t
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply, Nat.mul_assoc]
    apply le_trans _ (hs i)
    apply Nat.mul_le_mul_left
    fin_cases k
    · simpa [V,T,filter_filter] using (hbis i).1
    · simpa [V,T,filter_filter] using (hbis i).2

end GreenDivide
end

/- # Product degrees and cardinality at a chosen scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}

lemma factors_avoid (h : F=0 ∨ Irreducible F) (a : ¬F ∣ G) (b : ¬F ∣ H) :
    ¬F ∣ G*H := by
  rcases h with rfl|ir
  · simp only [zero_dvd_iff] at a b ⊢
    exact mul_ne_zero a b
  intro e
  exact (ir.prime.dvd_or_dvd e).elim a b

lemma iterate (f : F=0 ∨ Irreducible F) (e : F.totalDegree ≤ 2*F.degreeOf i)
    (S : Finset P) (j : ℕ) :
    ∃ G : Curve, G ≠ 0 ∧ ¬F ∣ G ∧ G.totalDegree ≤ capDeg (F.degreeOf i) j ∧ zones S (4^j) G := by
  induction j with
  | zero =>
    have u : ¬F ∣ 1 := by
      rcases f with rfl|r
      · simp
      exact fun q => r.not_isUnit (isUnit_iff_dvd_one.mpr q)
    refine ⟨1,one_ne_zero,u,by simp,fun _ => Set.univ,fun _ => isOpen_univ,?_,?_,?_⟩
    · simp
    · simp [value]
    simp
  | succ j ih =>
    obtain ⟨P,np,v,d,p⟩ := ih
    obtain ⟨Q,nq,w,t,r⟩ := zone_step p f e j (by omega)
    obtain ⟨R,nr,u,l,s⟩ := zone_step r f e j (by omega)
    refine ⟨P*Q*R,mul_ne_zero (mul_ne_zero np nq) nr,
      factors_avoid f (factors_avoid f v w) u,?_,?_⟩
    · apply (totalDegree_mul ..).trans
      have := totalDegree_mul P Q
      have := next_cap (F.degreeOf i) j
      omega
    rwa [pow_succ,show 4^j*4=4^j*2*2 by omega]

/-- Number of cells requested at size m. -/
def depth (n m : ℕ) := Nat.clog 4 (n/m+1)

lemma depth_le (n m : ℕ) : 4^depth n m ≤ 4*(n/m+1) := by
  unfold depth
  generalize he : n/m+1 = a
  have p : 0 < a := by rw [← he];exact Nat.succ_pos _
  by_cases h : Nat.clog 4 a=0
  · rw [h,pow_zero];omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
  have z : 4^j < a := lt_of_not_ge (fun g => by
    have := Nat.clog_le_of_le_pow g
    omega)
  rw [hj,pow_succ']
  exact Nat.mul_le_mul_left _ z.le

lemma depth_size (mp : 0 < m) (h : 4^depth n m*l ≤ n) : l ≤ m := by
  have p := Nat.le_pow_clog (by decide : 1 < 4) (n/m+1)
  have a : (n/m+1)*l ≤ n := (Nat.mul_le_mul_right l p).trans h
  have b := Nat.lt_mul_div_succ n mp
  rw [mul_comm] at b
  exact (Nat.lt_of_mul_lt_mul_left (a.trans_lt b)).le

end GreenDivide
end

/- # Labels constant locally away from the partition polynomial -/

noncomputable section
open scoped Classical
open Finset

namespace GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}

structure Splitter (S : Finset P) (m : ℕ) where
  poly : Curve
  nz : poly ≠ 0
  label : P → ℕ
  budget : ∀ x : P, label x < 4*(S.card/m+1)
  stable : ∀ x : P, value poly x ≠ 0 → ∀ᶠ y in 𝓝 x, label y=label x
  count : ∀ j, (S.filter fun x => value poly x ≠ 0 ∧ label x=j).card ≤ m

lemma make_splitter (mp : 0 < m) (nz : F ≠ 0) (z : zones S (4^depth S.card m) F) :
    ∃ B : Splitter S m, B.poly=F := by
  let n := 4^depth S.card m
  have p : 0 < n := by unfold n;positivity
  obtain ⟨U,op,dis,cov,sz⟩ := z
  let pick (x : P) : Fin n := if h : value F x ≠ 0 then ((cov x).mp h).choose else ⟨0,p⟩
  have mem (x) (hx : value F x ≠ 0) : x ∈ U (pick x) := by
    rw [show pick x=((cov x).mp hx).choose by unfold pick;rw [dif_pos hx]]
    exact ((cov x).mp hx).choose_spec
  have inv (x) (i) (hx : x ∈ U i) : pick x=i := by
    by_contra ne
    have e := mem x ((cov x).mpr ⟨i,hx⟩)
    exact Set.disjoint_left.mp (dis _ _ ne) e hx
  refine ⟨⟨F,nz,fun x => (pick x).val,fun x => (pick x).isLt.trans_le (depth_le ..),?_,?_⟩,rfl⟩
  · intro x hx
    filter_upwards [(op _).mem_nhds (mem _ hx)] with y hy
    exact congrArg Fin.val (inv _ _ hy)
  intro j
  by_cases q : j < n
  · apply le_trans _ (depth_size mp (sz ⟨j,q⟩))
    apply card_le_card
    intro x hx
    obtain ⟨t,a,b⟩ := mem_filter.mp hx
    have e : pick x=⟨j,q⟩ := Fin.ext b
    exact mem_filter.mpr ⟨t,e ▸ mem _ a⟩
  have empty : (S.filter fun x => value F x ≠ 0 ∧ (pick x).val=j)=∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    exact q (((mem_filter.mp h).2.2 : (pick x).val=j) ▸ (pick x).isLt)
  rw [empty,card_empty]
  exact Nat.zero_le _

lemma plane_split (S : Finset P) (mp : 0 < m) :
    ∃ B : Splitter S m, B.poly.totalDegree^2 ≤ 1024*(S.card/m+1) := by
  let j := depth S.card m
  obtain ⟨G,ng,_,dg,z⟩ :=
    iterate (F:=0) (i:=0) (Or.inl rfl) (by simp) S j
  obtain ⟨B,h⟩ := make_splitter mp ng z
  refine ⟨B,?_⟩
  rw [h]
  simp only [degreeOf_zero,capDeg,Nat.div_zero,mul_zero,add_zero] at dg
  apply (Nat.pow_le_pow_left dg 2).trans
  rw [mul_pow,← pow_mul,mul_comm j, pow_mul]
  exact (Nat.mul_le_mul_left 256 (depth_le S.card m)).trans (le_of_eq (by ring))

end GreenDivide
end

/- # Partitioning on a curve and interpolating finitely many punctures -/

noncomputable section
open scoped Classical
open Finset

namespace GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}

lemma deg_bound (h : r ≤ 2*q) (n m : ℕ) :
    r*capDeg q (depth n m) ≤ 64*(r^2 + n/m + 1) := by
  let j := depth n m
  have t : r*(4^j/q) ≤ 2*4^j :=
    (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
  have p : (2^j)^2=(4:ℕ)^j := by rw [← pow_mul,mul_comm,pow_mul];rfl
  have l : (4:ℕ)^j ≤ 4*(n/m+1) := depth_le ..
  change r*(16*2^j+4*(4^j/q)) ≤ _
  nlinarith only [t,l,p,sq_nonneg ((r:ℤ)-(2:ℤ)^j),Nat.zero_le (r^2)]

theorem curve_split (ir : Irreducible F) (S : Finset P) (mp : 0 < m) :
    ∃ B : Splitter S m, ¬F ∣ B.poly ∧
      F.totalDegree*B.poly.totalDegree ≤ 64*(F.totalDegree^2 + S.card/m + 1) := by
  obtain ⟨i,e⟩ := high_coord F
  obtain ⟨G,ng,nd,dg,z⟩ := iterate (Or.inr ir) e S (depth S.card m)
  obtain ⟨B,h⟩ := make_splitter mp ng z
  exact ⟨B,by rw [h];exact nd,by rw [h];exact (Nat.mul_le_mul_left _ dg).trans (deg_bound e ..)⟩

/-- A new polynomial vanishing at all the indicated punctures can be
chosen without vanishing identically on the irreducible curve. -/
theorem punctures (ir : Irreducible F) (S : Finset P) :
    ∃ G : Curve, ¬F ∣ G ∧ F.totalDegree*G.totalDegree ≤
      64*(F.totalDegree^2 + S.card + 1) ∧ ∀ x ∈ S, value G x=0 := by
  obtain ⟨i,e⟩ := high_coord F
  obtain ⟨G,_,nd,dg,z⟩ := iterate (Or.inr ir) e S (depth S.card 1)
  have bd := (Nat.mul_le_mul_left _ dg).trans (deg_bound e ..)
  rw [Nat.div_one] at bd
  refine ⟨G,nd,bd,?_⟩
  intro x hx
  by_contra v
  obtain ⟨U,_,_,cov,sz⟩ := z
  obtain ⟨j,hj⟩ := (cov x).mp v
  have a : 0 < (S.filter fun x => x ∈ U j).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hj⟩⟩
  have c := (Nat.le_mul_of_pos_right _ a).trans (sz j)
  have t : S.card/1+1 ≤ 4^depth S.card 1 := Nat.le_pow_clog (by decide) _
  omega


end GreenDivide
end
