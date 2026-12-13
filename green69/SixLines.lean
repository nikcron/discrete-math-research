import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-!
# A rational exception in Green 69

This file gives an infinite family of configurations at density 5/8
and line cap six. The main results are OrchardSix.six_lines and
OrchardSix.infinite_exception. Their statements use the original
Green 69 definitions. There is no assumption of a qualitative inverse
theorem or a general result on torsion points of bounded degree.

A set of 4g+3 marks has exactly 3g on its largest cubic, for every
positive multiple g of twelve. This is strictly below 3n/4 - 3/2.
The construction uses two nodal cubics containing 3g and g marks
and three additional points. The sixth roots and higher roots of
unity are used in a real affine chart. A cyclotomic substitution rules
out a seventh point on a line. Each lower bound on rich pairs is by
injection or by an explicit count with bounded multiplicities.

The algebraic description of a general polynomial of degree at most
three in section 15 is reused from the companion file SixtyNine.lean.
See Six-lines.pdf for the geometry and the rational rounding question.
-/

/- ## 1. Two sets of roots of unity and the three extra directions -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

open Polynomial

/-- The order on the smaller curve is a positive multiple of twelve. -/
structure Size where
  g : ℕ
  pos : 0 < g
  dvd : 12 ∣ g

def axes := nthRootsFinset 3 (-1:ℂ)

lemma axes_card : axes.card=3 := by
  have hp := isPrimitiveRoot_exp 3 (by decide)
  have ex : ∃ t : ℂ, t^3 = -1 := ⟨-1,by norm_num⟩
  rw [axes,nthRootsFinset,Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup (by simp)),
    hp.card_nthRoots,if_pos ex]

lemma axis_pow {c : ℂ} (h : c ∈ axes) : c^3 = -1 :=
  (mem_nthRootsFinset (by decide : 0 < 3) (-1:ℂ)).mp h

lemma axis_ne {c : ℂ} (h : c ∈ axes) : c ≠ 0 :=
  ne_zero_of_mem_nthRootsFinset (by simp : (-1:ℂ) ≠ 0) h

lemma higher_pow {t : ℂ} {n m : ℕ} (d : n ∣ m) (h : t^n=1) : t^m=1 := by
  obtain ⟨k,rfl⟩ := d
  rw [pow_mul,h,one_pow]

namespace Size
variable (D : Size) {c t u : ℂ}

def ξ := cexp (2 * ↑Real.pi * I / (↑(3*D.g:ℕ) : ℂ))
def ζ := D.ξ^D.g
def H := nthRootsFinset (3*D.g) (1:ℂ)
def T := nthRootsFinset D.g D.ζ

lemma twelve : 12 ≤ D.g := Nat.le_of_dvd D.pos D.dvd
lemma triple_pos : 0 < 3*D.g := Nat.mul_pos (by decide) D.pos
lemma primitive : IsPrimitiveRoot D.ξ (3*D.g) :=
  isPrimitiveRoot_exp (3*D.g) D.triple_pos.ne'
lemma cube_root : IsPrimitiveRoot D.ζ 3 :=
  D.primitive.pow D.triple_pos (Nat.mul_comm _ _)
lemma cube_one : D.ζ^3=1 := D.cube_root.pow_eq_one
lemma cube_ne : D.ζ≠1 := D.cube_root.ne_one (by decide)
lemma cube_nz : D.ζ≠0 := D.cube_root.ne_zero (by decide)

lemma h_card : D.H.card = 3*D.g := D.primitive.card_nthRootsFinset

lemma t_card : D.T.card = D.g := by
  have hp := isPrimitiveRoot_exp D.g D.pos.ne'
  have ex : ∃ t : ℂ, t^D.g = D.ζ := ⟨D.ξ,rfl⟩
  rw [T,nthRootsFinset,Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup D.cube_nz),
    hp.card_nthRoots,if_pos ex]

lemma mem_H : t ∈ D.H ↔ t^(3*D.g)=1 := mem_nthRootsFinset D.triple_pos _
lemma mem_T : t ∈ D.T ↔ t^D.g=D.ζ := mem_nthRootsFinset D.pos _

lemma t_sub : D.T ⊆ D.H := by
  intro t ht
  rw [D.mem_H,mul_comm,pow_mul,D.mem_T.mp ht,D.cube_one]

lemma from_H (ht : t ∈ D.H) : t ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero ht
lemma from_T (ht : t ∈ D.T) : t ≠ 0 := D.from_H (D.t_sub ht)

lemma circle (ht : t ∈ D.H) : t*conj t=1 := by
  have h : ‖t‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg t) zero_le_one D.triple_pos.ne').mp
    rw [← norm_pow,D.mem_H.mp ht,norm_one,one_pow]
  rw [mul_conj,normSq_eq_norm_sq,h]
  norm_num

lemma axis_fixed (hc : c ∈ axes) : c^D.g=1 := by
  apply higher_pow D.dvd
  rw [show 12=3*4 by rfl,pow_mul,axis_pow hc]
  norm_num

lemma axis_sub : axes ⊆ D.H := by
  intro c hc
  rw [D.mem_H,mul_comm,pow_mul,D.axis_fixed hc,one_pow]

lemma not_short (ht : t ∈ D.T) : t^12≠1 := by
  intro he
  exact D.cube_ne ((D.mem_T.mp ht).symm.trans (higher_pow D.dvd he))

lemma no_flex (ht : t ∈ D.T) : t^3≠1 :=
  fun h => D.not_short ht (higher_pow (by decide : 3 ∣ 12) h)

lemma i_fixed : I^D.g=1 :=
  higher_pow (dvd_trans (by decide : 4 ∣ 12) D.dvd) I_pow_four

lemma minus_fixed : (-1:ℂ)^D.g=1 :=
  higher_pow (dvd_trans (by decide : 2 ∣ 12) D.dvd) (by norm_num)

lemma neg_mem (ht : t ∈ D.T) : -t ∈ D.T := by
  rw [D.mem_T,← neg_one_mul t,mul_pow,D.minus_fixed,one_mul,D.mem_T.mp ht]

lemma rotate_mem (ht : t ∈ D.T) : I*t ∈ D.T := by
  rw [D.mem_T,mul_pow,D.i_fixed,one_mul,D.mem_T.mp ht]

lemma complete_H (ht : t ∈ D.H) (hu : u ∈ D.H) : (t*u)⁻¹ ∈ D.H := by
  rw [D.mem_H,inv_pow,mul_pow,D.mem_H.mp ht,D.mem_H.mp hu,one_mul,inv_one]

lemma complete_T (ht : t ∈ D.T) (hu : u ∈ D.T) : (t*u)⁻¹ ∈ D.T := by
  rw [D.mem_T,inv_pow,mul_pow,D.mem_T.mp ht,D.mem_T.mp hu]
  apply inv_eq_of_mul_eq_one_right
  simpa [pow_succ] using D.cube_one

lemma square_mem (ht : t ∈ D.T) : (t^2)⁻¹ ∈ D.T := by
  rw [sq]
  exact D.complete_T ht ht

lemma opposite_mem (hc : c ∈ axes) (ht : t ∈ D.T) : -(c*t)⁻¹ ∈ D.H := by
  rw [D.mem_H,← neg_one_mul, mul_pow]
  have z : (-1:ℂ)^(3*D.g)=1 := higher_pow (dvd_mul_left _ _) D.minus_fixed
  rw [z,one_mul]
  exact D.mem_H.mp (D.complete_H (D.axis_sub hc) (D.t_sub ht))

lemma coprime : Nat.Coprime (D.g+1) (3*D.g) := by
  apply Nat.Coprime.mul_right _ (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  apply Nat.Coprime.symm
  obtain ⟨k,h⟩ := dvd_trans (by decide : 3 ∣ 12) D.dvd
  rw [h,add_comm,Nat.coprime_add_mul_left_right]
  decide

end Size

end OrchardSix
end

/- ## 2. The obstruction to a seventh point on a line -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

open Polynomial

def pairEq {R : Type} [CommRing R] (t u c : R) :=
  (u-c)*(t^3-1)*u-(t-c)*(u^3-1)*t

namespace Size
variable (D : Size) {c t u : ℂ}

/-- Send a primitive 3g-th root to its (g+1)-st power. This fixes
the three axis directions and rotates the second group by a cube root. -/
lemma move_equation (ht : t ∈ D.T) (hu : u ∈ D.T) (hc : c ∈ axes)
    (h : pairEq t u c = 0) : pairEq (D.ζ*t) (D.ζ*u) c = 0 := by
  let _ : NeZero (3*D.g) := ⟨D.triple_pos.ne'⟩
  obtain ⟨i,_,ei⟩ := D.primitive.eq_pow_of_pow_eq_one (D.mem_H.mp (D.t_sub ht))
  obtain ⟨j,_,ej⟩ := D.primitive.eq_pow_of_pow_eq_one (D.mem_H.mp (D.t_sub hu))
  obtain ⟨k,_,ek⟩ := D.primitive.eq_pow_of_pow_eq_one (D.mem_H.mp (D.axis_sub hc))
  let p : ℚ[X] := pairEq (X^i) (X^j) (X^k)
  have hz : aeval D.ξ p = 0 := by
    simpa [p,pairEq,ei,ej,ek] using h
  have moved : aeval (D.ξ^(D.g+1)) p = 0 := by
    rw [← minpoly.dvd_iff,← cyclotomic_eq_minpoly_rat
      (D.primitive.pow_of_coprime _ D.coprime) D.triple_pos,
      cyclotomic_eq_minpoly_rat D.primitive D.triple_pos,minpoly.dvd_iff]
    exact hz
  have rr {y : ℂ} {a : ℕ} (e : D.ξ^a=y) : (D.ξ^(D.g+1))^a=y^D.g*y := by
    rw [← pow_mul,mul_comm,pow_mul,e,pow_succ]
  simpa [p,pairEq,rr ei,rr ej,rr ek,D.mem_T.mp ht,D.mem_T.mp hu,D.axis_fixed hc] using moved

lemma no_axis_pair (ht : t ∈ D.T) (hu : u ∈ D.T) (hc : c ∈ axes)
    (h : pairEq t u c = 0) : t = u := by
  have k := D.move_equation ht hu hc h
  unfold pairEq at h k
  rw [mul_pow,mul_pow,D.cube_one,one_mul,one_mul] at k
  have e : D.ζ*c*(D.ζ-1)*((t^3-1)*u-(u^3-1)*t)=0 := by
    linear_combination k - D.ζ^2*h
  have nz := mul_ne_zero (mul_ne_zero D.cube_nz (axis_ne hc)) (sub_ne_zero.mpr D.cube_ne)
  have f := (mul_eq_zero.mp e).resolve_left nz
  have goal : (u-t)*((t^3-1)*u)=0 := by
    linear_combination h - (t-c)*f
  exact (sub_eq_zero.mp ((mul_eq_zero.mp goal).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr (D.no_flex ht)) (D.from_T hu)))).symm

end Size

end OrchardSix
end

/- ## 3. A real affine chart for the complex coordinates -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

abbrev Pt := ℝ × ℝ

def ordinate (t : ℂ) := t^2-t⁻¹
def form (a : ℝ) (t : ℂ) := 1-t+I*a*(1+t)

def draw (a : ℝ) (t z : ℂ) : Pt :=
  (((1-t)/form a t).re,(z/form a t).re)

structure Chart (D : Size) where
  a : ℝ
  ne : a≠0
  good : ∀ t ∈ D.H, form a t ≠ 0

/-- All points of the finite configuration can be drawn in one real chart. -/
theorem has_chart (D : Size) : Nonempty (Chart D) := by
  let bad (t : ℂ) := ((t-1)/(I*(1+t))).re
  obtain ⟨a,ha⟩ := (insert 0 (D.H.image bad)).exists_notMem
  simp only [mem_insert,not_or] at ha
  refine ⟨⟨a,ha.1,?_⟩⟩
  intro t ht eq
  have n : 1+t ≠ 0 := by
    intro e
    unfold form at eq
    rw [e,mul_zero,add_zero] at eq
    have := sub_eq_zero.mp eq
    rw [← this] at e
    norm_num at e
  have e : (t-1)/(I*(1+t))=a := by
    apply (div_eq_iff (mul_ne_zero I_ne_zero n)).mpr
    unfold form at eq
    linear_combination -eq
  apply ha.2
  exact mem_image.mpr ⟨t,ht,by simp [bad,e]⟩

/-- Affine coordinates of [1 : t : z] in a chart avoiding its pole. -/
structure Shows (a : ℝ) (p : Pt) (t z : ℂ) : Prop where
  ne : a ≠ 0
  den : form a t ≠ 0
  x : (p.1:ℂ) = (1-t)/form a t
  y : (p.2:ℂ) = z/form a t

lemma ordinate_eq {t : ℂ} (ht : t≠0) : t*ordinate t=t^3-1 := by
  unfold ordinate
  rw [mul_sub,mul_inv_cancel₀ ht]
  ring

lemma ordinate_ne {t : ℂ} (ht : t≠0) (e : t^3≠1) : ordinate t ≠ 0 := by
  intro h
  have f := ordinate_eq ht
  rw [h,mul_zero] at f
  exact e (sub_eq_zero.mp f.symm)

lemma ordinate_star {t : ℂ} (h : t*conj t=1) :
    t*conj (ordinate t) = -ordinate t := by
  have p := inv_eq_of_mul_eq_one_right h
  have q := inv_eq_of_mul_eq_one_left h
  unfold ordinate
  rw [map_sub,map_pow,map_inv₀,q,p]
  linear_combination (conj t)*h

namespace Chart

variable {D : Size} (R : Chart D) {t z : ℂ}

def red (t : ℂ) := draw R.a t (ordinate t)
def blue (t : ℂ) := draw R.a t (-ordinate t)
def white (t : ℂ) := draw R.a t 0

lemma show_point (ht : t ∈ D.H) (hz : t*conj z = -z) :
    Shows R.a (draw R.a t z) t z := by
  have h := D.circle ht
  have cases : t*conj (1-t) = -(1-t) := by
    rw [map_sub,map_one]
    linear_combination -h
  have dt : t*conj (form R.a t) = -form R.a t := by
    unfold form
    rw [map_add,mul_add]
    simp only [map_add,map_one,map_mul,conj_I,conj_ofReal]
    linear_combination cases - I*R.a*h
  have real (u : ℂ) (e : t*conj u = -u) :
      (((u/form R.a t).re):ℂ) = u/form R.a t := by
    apply conj_eq_iff_re.mp
    rw [map_div₀,← mul_div_mul_left _ _ (D.from_H ht),e,dt,neg_div_neg_eq]
  exact ⟨R.ne,R.good _ ht,real _ cases,real _ hz⟩

lemma red_shows (ht : t ∈ D.H) : Shows R.a (R.red t) t (ordinate t) :=
  R.show_point ht (ordinate_star (D.circle ht))

lemma blue_shows (ht : t ∈ D.T) : Shows R.a (R.blue t) t (-ordinate t) := by
  apply R.show_point (D.t_sub ht)
  rw [map_neg,mul_neg,ordinate_star (D.circle (D.t_sub ht))]

lemma white_shows (ht : t ∈ axes) : Shows R.a (R.white t) t 0 :=
  R.show_point (D.axis_sub ht) (by simp)

end Chart

namespace Shows

variable {a : ℝ} {p q : Pt} {t u z w : ℂ}

lemma first (h : Shows a p t z) (k : Shows a q u w) (e : p.1=q.1) : t=u := by
  have f : (1-t)*form a u = (1-u)*form a t :=
    (div_eq_div_iff h.den k.den).mp (by rw [← h.x,← k.x,e])
  have i : (2:ℂ)*I*a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (ofReal_ne_zero.mpr h.ne)
  apply mul_left_cancel₀ i
  unfold form at f
  linear_combination -f

lemma equal (h : Shows a p t z) (k : Shows a q u w) (e : p=q) :
    t=u ∧ z=w := by
  have f := h.first k (congrArg Prod.fst e)
  subst u
  refine ⟨rfl,?_⟩
  apply (div_left_inj' h.den).mp
  rw [← h.y,← k.y,e]

end Shows

end OrchardSix
end

/- ## 4. Collinearity in the affine chart -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

def area (p q r : Pt) :=
  (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

lemma on_line {p q r : Pt} (ne : p ≠ q) :
    r ∈ line[ℝ,p,q] ↔ area p q r=0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [area,AffineMap.lineMap_apply_module]
    ring
  intro h
  unfold area at h
  by_cases hx : q.1-p.1=0
  · have hy : q.2-p.2≠0 := by
      intro e
      exact ne (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp e).symm)
    refine ⟨(r.2-p.2)/(q.2-p.2),?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp
    · linear_combination h
    · ring
  · refine ⟨(r.1-p.1)/(q.1-p.1),?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp
    · ring
    · linear_combination -h

/-- Twice the signed area before changing chart. -/
def test (t z u w v h : ℂ) := (u-t)*(h-z)-(v-t)*(w-z)

namespace Shows

variable {a : ℝ} {p q r : Pt} {t z u w v h : ℂ}

lemma determinant (P : Shows a p t z) (Q : Shows a q u w) (R : Shows a r v h) :
    (area p q r:ℂ)*(form a t*form a u*form a v) =
    -(2*I*a)*test t z u w v h := by
  have dt := P.den
  have du := Q.den
  have dv := R.den
  unfold area test
  push_cast
  rw [P.x,P.y,Q.x,Q.y,R.x,R.y]
  field_simp
  unfold form
  ring

lemma area_iff (P : Shows a p t z) (Q : Shows a q u w) (R : Shows a r v h) :
    area p q r=0 ↔ test t z u w v h=0 := by
  have n : -(2*I*(a:ℂ)) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr P.ne))
  rw [← Complex.ofReal_eq_zero,← mul_eq_zero_iff_right
    (mul_ne_zero (mul_ne_zero P.den Q.den) R.den),P.determinant Q R,
    mul_eq_zero_iff_left n]

lemma line_iff (P : Shows a p t z) (Q : Shows a q u w) (R : Shows a r v h)
    (pq : p ≠ q) : r ∈ line[ℝ,p,q] ↔ test t z u w v h=0 :=
  (on_line pq).trans (P.area_iff Q R)

end Shows

lemma chord (t u v : ℂ) (ht : t≠0) (hu : u≠0) (hv : v≠0) :
    t*u*v*test t (ordinate t) u (ordinate u) v (ordinate v) =
      (u-t)*(v-t)*(v-u)*(t*u*v-1) := by
  unfold test ordinate
  field_simp
  ring

lemma chord_iff {t u v : ℂ} (ht : t≠0) (hu : u≠0) (hv : v≠0)
    (tu : t≠u) (tv : t≠v) (uv : u≠v) :
    test t (ordinate t) u (ordinate u) v (ordinate v)=0 ↔ t*u*v=1 := by
  have a := mul_ne_zero (mul_ne_zero ht hu) hv
  have b := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr tu.symm) (sub_ne_zero.mpr tv.symm))
    (sub_ne_zero.mpr uv.symm)
  rw [← mul_eq_zero_iff_left a,chord _ _ _ ht hu hv,mul_eq_zero_iff_left b,sub_eq_zero]

lemma chord_flip (t u v : ℂ) :
    test t (-ordinate t) u (-ordinate u) v (-ordinate v) =
      -test t (ordinate t) u (ordinate u) v (ordinate v) := by
  unfold test
  ring

lemma against_axis (c t u : ℂ) (ht : t≠0) (hu : u≠0) :
    t*u*test c 0 t (-ordinate t) u (-ordinate u) = pairEq t u c := by
  unfold test ordinate pairEq
  field_simp
  ring

end OrchardSix
end

/- ## 5. The three disjoint sets of points -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

namespace Chart
variable {D : Size} (R : Chart D) {t u c : ℂ}

def A := D.H.image R.red
def B := D.T.image R.blue
def W := axes.image R.white
def marks := (R.A ∪ R.B) ∪ R.W

lemma red_mem (ht : t ∈ D.H) : R.red t ∈ R.A := mem_image_of_mem _ ht
lemma blue_mem (ht : t ∈ D.T) : R.blue t ∈ R.B := mem_image_of_mem _ ht
lemma white_mem (hc : c ∈ axes) : R.white c ∈ R.W := mem_image_of_mem _ hc

lemma a_sub : R.A ⊆ R.marks := subset_union_left.trans subset_union_left
lemma b_sub : R.B ⊆ R.marks := subset_union_right.trans subset_union_left
lemma w_sub : R.W ⊆ R.marks := subset_union_right

lemma red_inj : Set.InjOn R.red D.H :=
  fun _ ht _ hu e => ((R.red_shows ht).equal (R.red_shows hu) e).1

lemma blue_inj : Set.InjOn R.blue D.T :=
  fun _ ht _ hu e => ((R.blue_shows ht).equal (R.blue_shows hu) e).1

lemma white_inj : Set.InjOn R.white axes :=
  fun _ ht _ hu e => ((R.white_shows ht).equal (R.white_shows hu) e).1

lemma red_coord {p q : Pt} (hp : p ∈ R.A) (hq : q ∈ R.A) (e : p.1=q.1) : p=q := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  rw [(R.red_shows ht).first (R.red_shows hu) e]

lemma size_A : R.A.card=3*D.g := (card_image_of_injOn R.red_inj).trans D.h_card
lemma size_B : R.B.card=D.g := (card_image_of_injOn R.blue_inj).trans D.t_card
lemma size_W : R.W.card=3 := (card_image_of_injOn R.white_inj).trans axes_card

lemma red_blue (ht : t ∈ D.H) (hu : u ∈ D.T) : R.red t ≠ R.blue u := by
  intro eq
  obtain ⟨rfl,z⟩ := (R.red_shows ht).equal (R.blue_shows hu) eq
  have nh := ordinate_ne (D.from_T hu) (D.no_flex hu)
  exact nh (by linear_combination z/2)

lemma white_red (hc : c ∈ axes) (ht : t ∈ D.H) : R.white c ≠ R.red t := by
  intro eq
  obtain ⟨rfl,z⟩ := (R.white_shows hc).equal (R.red_shows ht) eq
  have h := ordinate_ne (axis_ne hc) (by rw [axis_pow hc]; norm_num)
  exact h z.symm

lemma white_blue (hc : c ∈ axes) (ht : t ∈ D.T) : R.white c ≠ R.blue t := by
  intro eq
  obtain ⟨_,z⟩ := (R.white_shows hc).equal (R.blue_shows ht) eq
  exact ordinate_ne (D.from_T ht) (D.no_flex ht) (neg_eq_zero.mp z.symm)

lemma AB : Disjoint R.A R.B := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨u,hu,e⟩ := mem_image.mp hq
  exact R.red_blue ht hu e.symm

lemma AW : Disjoint R.A R.W := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨c,hc,e⟩ := mem_image.mp hq
  exact R.white_red hc ht e

lemma BW : Disjoint R.B R.W := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨c,hc,e⟩ := mem_image.mp hq
  exact R.white_blue hc ht e

lemma marks_card : R.marks.card=4*D.g+3 := by
  rw [marks,card_union_of_disjoint (disjoint_union_left.mpr ⟨R.AW,R.BW⟩),
    card_union_of_disjoint R.AB,R.size_A,R.size_B,R.size_W]
  omega

end Chart

end OrchardSix
end

/- ## 6. The cap of six marks per line -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

/-- Chords on one of the two nodal cubics. -/
def Chords (U : Finset ℂ) (f : ℂ → Pt) : Prop :=
  ∀ t ∈ U, ∀ u ∈ U, ∀ v ∈ U, t ≠ u → t ≠ v → u ≠ v →
    (f v ∈ line[ℝ,f t,f u] ↔ t*u*v=1)

lemma Chords.cap {U : Finset ℂ} {f : ℂ → Pt} (h : Chords U f)
    {S : Finset Pt} (sub : S ⊆ U.image f) (col : Collinear ℝ (S : Set Pt)) :
    S.card ≤ 3 := by
  by_contra! hx
  obtain ⟨p,hp,q,hq,r,hr,s,hs,pq,pr,ps,qr,qs,rs⟩ := three_lt_card.mp hx
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hp)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hq)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub hr)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (sub hs)
  have f1 := (h x hx y hy z hz (ne_of_apply_ne f pq) (ne_of_apply_ne f pr)
    (ne_of_apply_ne f qr)).mp (col.mem_affineSpan_of_mem_of_ne hp hq hr pq)
  have f2 := (h x hx y hy w hw (ne_of_apply_ne f pq) (ne_of_apply_ne f ps)
    (ne_of_apply_ne f qs)).mp (col.mem_affineSpan_of_mem_of_ne hp hq hs pq)
  exact rs (congrArg f (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one f1) (f1.trans f2.symm)))

namespace Chart
variable {D : Size} (R : Chart D) {t u v c b : ℂ}

lemma red_chords : Chords D.H R.red := by
  intro t ht u hu v hv tu tv uv
  have ne : R.red t ≠ R.red u := fun h => tu (R.red_inj ht hu h)
  rw [(R.red_shows ht).line_iff (R.red_shows hu) (R.red_shows hv) ne]
  exact chord_iff (D.from_H ht) (D.from_H hu) (D.from_H hv) tu tv uv

lemma blue_chords : Chords D.T R.blue := by
  intro t ht u hu v hv tu tv uv
  have ne : R.blue t ≠ R.blue u := fun h => tu (R.blue_inj ht hu h)
  rw [(R.blue_shows ht).line_iff (R.blue_shows hu) (R.blue_shows hv) ne,
    chord_flip,neg_eq_zero]
  exact chord_iff (D.from_T ht) (D.from_T hu) (D.from_T hv) tu tv uv

lemma one_blue (hc : c ∈ axes) (ht : t ∈ D.T) (hu : u ∈ D.T)
    (e : R.blue u ∈ line[ℝ,R.white c,R.blue t]) : t=u := by
  rw [(R.white_shows hc).line_iff (R.blue_shows ht) (R.blue_shows hu)
    (R.white_blue hc ht)] at e
  apply D.no_axis_pair ht hu hc
  rw [← against_axis c t u (D.from_T ht) (D.from_T hu),e,mul_zero]

lemma one_white (hc : c ∈ axes) (hb : b ∈ axes) (ht : t ∈ D.T)
    (e : R.white b ∈ line[ℝ,R.white c,R.blue t]) : c=b := by
  rw [(R.white_shows hc).line_iff (R.blue_shows ht) (R.white_shows hb)
    (R.white_blue hc ht)] at e
  have z : ordinate t ≠ 0 := ordinate_ne (D.from_T ht) (D.no_flex ht)
  unfold test at e
  have f : (b-c)*ordinate t=0 := by linear_combination e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right z)).symm

lemma white_line (hc : c ∈ axes) (hb : b ∈ axes) (ht : t ∈ axes) (ne : c≠b) :
    R.white t ∈ line[ℝ,R.white c,R.white b] := by
  have n : R.white c ≠ R.white b := fun h => ne (R.white_inj hc hb h)
  rw [(R.white_shows hc).line_iff (R.white_shows hb) (R.white_shows ht) n]
  simp [test]

lemma cap_small {S : Finset Pt} (col : Collinear ℝ (S : Set Pt)) :
    (S ∩ R.B).card+(S ∩ R.W).card ≤ 3 := by
  have a : (S ∩ R.B).card ≤ 3 :=
    R.blue_chords.cap inter_subset_right
      (col.subset (coe_subset.mpr inter_subset_left))
  have b : (S ∩ R.W).card ≤ 3 :=
    (card_le_card inter_subset_right).trans R.size_W.le
  by_cases f : (S ∩ R.B).Nonempty
  · by_cases g : (S ∩ R.W).Nonempty
    · obtain ⟨p,hp⟩ := f
      obtain ⟨q,hq⟩ := g
      obtain ⟨h0,h1⟩ := mem_inter.mp hp
      obtain ⟨k0,k1⟩ := mem_inter.mp hq
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h1
      obtain ⟨c,hc,rfl⟩ := mem_image.mp k1
      have uni {z : Pt} (hz : z ∈ S) : z ∈ line[ℝ,R.white c,R.blue t] :=
        col.mem_affineSpan_of_mem_of_ne k0 h0 hz (R.white_blue hc ht)
      have sm1 : S ∩ R.B ⊆ {R.blue t} := by
        intro z hz
        obtain ⟨hs,hb⟩ := mem_inter.mp hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
        exact mem_singleton.mpr (congrArg R.blue (R.one_blue hc ht hu (uni hs)).symm)
      have sm2 : S ∩ R.W ⊆ {R.white c} := by
        intro z hz
        obtain ⟨hs,hw⟩ := mem_inter.mp hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
        exact mem_singleton.mpr (congrArg R.white (R.one_white hc hu ht (uni hs)).symm)
      have u := card_le_card sm1
      have w := card_le_card sm2
      rw [card_singleton] at u w
      omega
    · simpa [not_nonempty_iff_eq_empty.mp g] using a
  · simpa [not_nonempty_iff_eq_empty.mp f] using b

theorem cap_six {S : Finset Pt} (sub : S ⊆ R.marks) (col : Collinear ℝ (S : Set Pt)) :
    S.card ≤ 6 := by
  have a : (S ∩ R.A).card ≤ 3 :=
    R.red_chords.cap inter_subset_right
      (col.subset (coe_subset.mpr inter_subset_left))
  have b := R.cap_small col
  have e : S = (S ∩ R.A ∪ S ∩ R.B) ∪ S ∩ R.W := by
    rw [← inter_union_distrib_left,← inter_union_distrib_left]
    exact (inter_eq_left.mpr sub).symm
  have h := card_union_le (S ∩ R.A ∪ S ∩ R.B) (S ∩ R.W)
  rw [← e] at h
  have k := card_union_le (S ∩ R.A) (S ∩ R.B)
  omega

end Chart

end OrchardSix
end

/- ## 7. Counting internal rich pairs -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

def Rich (K : Finset Pt) (p q : Pt) : Prop :=
  p ≠ q ∧ ∃ r ∈ K, r ≠ p ∧ r ≠ q ∧ r ∈ line[ℝ,p,q]

def edges (K A B : Finset Pt) :=
  (A ×ˢ B).filter (fun p => Rich K p.1 p.2)

variable {K A B W : Finset Pt} {p q r : Pt}

lemma edge {z : Pt × Pt} :
    z ∈ edges K A B ↔ z.1 ∈ A ∧ z.2 ∈ B ∧ Rich K z.1 z.2 := by
  simp [edges,and_assoc]

lemma Rich.symm (h : Rich K p q) : Rich K q p := by
  obtain ⟨pq,r,hr,rp,rq,e⟩ := h
  exact ⟨pq.symm,r,hr,rq,rp,by rwa [Set.pair_comm]⟩

lemma swap_edges (K A B : Finset Pt) : (edges K A B).card=(edges K B A).card := by
  have eq : (edges K A B).image Prod.swap=edges K B A := by
    ext ⟨p,q⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp h
      obtain ⟨ha,hb,hc⟩ := edge.mp hab
      rw [← e]
      exact edge.mpr ⟨hb,ha,hc.symm⟩
    · intro h
      obtain ⟨hp,hq,e⟩ := edge.mp h
      exact mem_image.mpr ⟨(q,p),edge.mpr ⟨hq,hp,e.symm⟩,rfl⟩
  rw [← eq,card_image_of_injective _ Prod.swap_injective]

lemma split_edges (K W : Finset Pt) (d : Disjoint A B) :
    (edges K (A ∪ B) W).card=(edges K A W).card+(edges K B W).card := by
  have eq : edges K (A ∪ B) W=edges K A W ∪ edges K B W := by
    ext ⟨p,q⟩
    simp only [edge,mem_union]
    tauto
  rw [eq]
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h k => disjoint_left.mp d (edge.mp h).1 (edge.mp k).1

lemma partition_edges (K : Finset Pt) (d : Disjoint A B) :
    (edges K (A ∪ B) (A ∪ B)).card=
      (edges K A A).card+(edges K B B).card+2*(edges K A B).card := by
  rw [split_edges K _ d,swap_edges K A,swap_edges K B,split_edges K _ d,
    split_edges K _ d,swap_edges K B A]
  omega

lemma sum_edges (K : Finset Pt) (ab : Disjoint A B) (aw : Disjoint A W)
    (bw : Disjoint B W) :
    (edges K (A ∪ B ∪ W) (A ∪ B ∪ W)).card=
      (edges K A A).card+(edges K B B).card+(edges K W W).card+
      2*((edges K A B).card+(edges K W A).card+(edges K W B).card) := by
  rw [partition_edges K (disjoint_union_left.mpr ⟨aw,bw⟩),partition_edges K ab,
    split_edges K W ab,swap_edges K A W,swap_edges K B W]
  omega

lemma small_image {α β : Type} {S : Finset α} {U : Finset β} (f : α → β)
    (hinj : Set.InjOn f (↑S:Set α)) (sub : ∀ t ∈ S, f t ∈ U) :
    S.card ≤ U.card := by
  rw [← card_image_of_injOn hinj]
  exact card_le_card (image_subset_iff.mpr sub)

/-- Discard the diagonal and the pairs whose completion coincides
with one of the endpoints. At each flex all three exclusions coincide. -/
theorem inside {U : Finset ℂ} {f : ℂ → Pt} (inj : Set.InjOn f (↑U:Set ℂ))
    (law : Chords U f) (nz : ∀ t ∈ U, t ≠ 0)
    (close : ∀ t ∈ U, ∀ u ∈ U, (t*u)⁻¹ ∈ U) (sub : U.image f ⊆ K)
    (X : Finset ℂ) (subX : X ⊆ U) (flex : ∀ t ∈ X, t^3=1) :
    U.card^2+2*X.card ≤ (edges K (U.image f) (U.image f)).card + 3*U.card := by
  let V := U ×ˢ U
  let C := U.image (fun t => (t,t))
  let D := U.image (fun t => (t,(t^2)⁻¹))
  let E := U.image (fun t => ((t^2)⁻¹,t))
  let bad := C ∪ D ∪ E
  let G := V \ bad
  have bad_count : bad.card+2*X.card ≤ 3*U.card := by
    have hc : C.card ≤ U.card := card_image_le
    have hd : D.card ≤ U.card := card_image_le
    have he : E.card ≤ U.card := card_image_le
    have d : 2*X.card ≤ (C ∩ D).card + ((C ∪ D) ∩ E).card := by
      let F := X.image (fun t => (t,t))
      have count : F.card = X.card :=
        card_image_of_injective X (fun _ _ h => congrArg Prod.fst h)
      have common : F ⊆ C ∩ D ∩ E := by
        intro z h
        obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        have hn := subX ht
        have e : (t^2)⁻¹=t := inv_eq_of_mul_eq_one_right (by rw [← pow_succ];exact flex t ht)
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ hn,
          mem_image.mpr ⟨t,hn,by simp [e]⟩⟩,mem_image.mpr ⟨t,hn,by simp [e]⟩⟩
      have m1 := card_le_card (common.trans inter_subset_left)
      have m2 : F.card ≤ ((C ∪ D) ∩ E).card := by
        apply card_le_card
        intro z hz
        obtain ⟨a,b⟩ := mem_inter.mp (common hz)
        exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp a).1,b⟩
      omega
    unfold bad
    have := card_union_add_card_inter C D
    have := card_union_add_card_inter (C ∪ D) E
    omega
  have main : G.card ≤ (edges K (U.image f) (U.image f)).card := by
    apply small_image (fun z : ℂ × ℂ => (f z.1,f z.2))
    · intro z hz w hw h
      obtain ⟨za,zb⟩ := mem_product.mp (mem_sdiff.mp hz).1
      obtain ⟨wa,wb⟩ := mem_product.mp (mem_sdiff.mp hw).1
      exact Prod.ext (inj za wa (congrArg Prod.fst h)) (inj zb wb (congrArg Prod.snd h))
    rintro ⟨t,u⟩ h
    obtain ⟨h0,h1⟩ := mem_sdiff.mp h
    obtain ⟨ht,hu⟩ := mem_product.mp h0
    change t ∈ U at ht
    change u ∈ U at hu
    change (t,u) ∉ bad at h1
    have tu : t ≠ u := by
      rintro rfl
      exact h1 (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ht)))
    let v := (t*u)⁻¹
    have hv : v ∈ U := close t ht u hu
    have tv : t ≠ v := by
      intro e
      have z : t^2*u=1 := by
        calc
          _ = v*(t*u) := by rw [← e]; ring
          _ = 1 := inv_mul_cancel₀ (mul_ne_zero (nz _ ht) (nz _ hu))
      have y : u=(t^2)⁻¹ := (inv_eq_of_mul_eq_one_right z).symm
      exact h1 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨t,ht,by simp [← y]⟩)))
    have uv : u ≠ v := by
      intro e
      have z : u^2*t=1 := by
        calc
          _ = v*(t*u) := by rw [← e]; ring
          _ = 1 := inv_mul_cancel₀ (mul_ne_zero (nz _ ht) (nz _ hu))
      have y : t=(u^2)⁻¹ := (inv_eq_of_mul_eq_one_right z).symm
      exact h1 (mem_union_right _ (mem_image.mpr ⟨u,hu,by simp [← y]⟩))
    refine edge.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ hu,?_,f v,
      sub (mem_image_of_mem _ hv),?_,?_,?_⟩
    · exact fun eq => tu (inj ht hu eq)
    · exact fun eq => tv (inj ht hv eq.symm)
    · exact fun eq => uv (inj hu hv eq.symm)
    · apply (law t ht u hu v hv tu tv uv).mpr
      exact mul_inv_cancel₀ (mul_ne_zero (nz _ ht) (nz _ hu))
  have vs : V ⊆ G ∪ bad := by
    intro x h
    by_cases hn : x ∈ bad
    · exact mem_union_right _ hn
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)
  have f1 := (card_le_card vs).trans (card_union_le G bad)
  have f2 : V.card=U.card^2 := by rw [show V=U ×ˢ U from rfl,card_product,sq]
  omega

end OrchardSix
end

/- ## 8. Six-point lines indexed by the squares in the smaller group -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

/-- Equation w²U − V + wW = 0 at [1:t:z]. -/
def Through (w t z : ℂ) : Prop := w^2-t+w*z=0

lemma through_test {w t u v a b c : ℂ} (ht : Through w t a)
    (hu : Through w u b) (hv : Through w v c) : test t a u b v c=0 := by
  unfold Through at *
  unfold test
  linear_combination (c-b)*ht-(c-a)*hu+(b-a)*hv

lemma through_unique {w s t u : ℂ} (nw : ordinate u ≠ 0)
    (ht : Through w t (ordinate t)) (hu : Through w u (-ordinate u))
    (kt : Through s t (ordinate t)) (ku : Through s u (-ordinate u)) : w=s := by
  by_contra ne
  unfold Through at *
  have e : (w-s)*(ordinate t+ordinate u)=0 := by linear_combination ht-hu-kt+ku
  have f := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  have et : t=u := by linear_combination hu-ht+w*f
  rw [et] at f
  exact nw (by linear_combination f/2)

lemma through_red {t w : ℂ} (ht : t≠0) :
    Through w t (ordinate t) ↔ (t^2+w)*(w*t-1)=0 := by
  unfold Through
  rw [← mul_eq_zero_iff_left ht]
  have z : t*(w^2-t+w*ordinate t) = (t^2+w)*(w*t-1) := by
    linear_combination w*(ordinate_eq ht)
  rw [z]

lemma through_blue {t w : ℂ} (ht : t≠0) :
    Through w t (-ordinate t) ↔ (w-t^2)*(w*t+1)=0 := by
  unfold Through
  rw [← mul_eq_zero_iff_left ht]
  have z : t*(w^2-t+w*(-ordinate t)) = (w-t^2)*(w*t+1) := by
    linear_combination -w*(ordinate_eq ht)
  rw [z]

lemma card_three_of_pair {s : Finset ℂ} {p q : ℂ} (hp : p ∈ s) (hn : -p ∈ s)
    (hq : q ∈ s) (nz : p ≠ 0) (h : p^4 ≠ q^4) : 3 ≤ s.card := by
  have e : p ≠ -p := by
    intro w
    exact nz (by linear_combination w/2)
  have f : p ≠ q := by rintro rfl; exact h rfl
  have g : -p ≠ q := by rintro rfl; exact h (by ring)
  exact two_lt_card.mpr ⟨p,hp,-p,hn,q,hq,e,f,g⟩

namespace Size
variable (D : Size) {t w : ℂ}

def squares := D.T.image (·^2)
def firstRow (w : ℂ) := D.T.filter (fun t => Through w t (ordinate t))
def secondRow (w : ℂ) := D.T.filter (fun t => Through w t (-ordinate t))

lemma power_gap (ht : t ∈ D.T) : t^4 ≠ ((t^2)⁻¹)^4 := by
  intro eq
  have nz := D.from_T ht
  apply D.not_short ht
  rw [inv_pow] at eq
  calc
    t^12 = t^4*(t^2)^4 := by ring
    _ = 1 := by rw [eq,inv_mul_cancel₀ (by positivity)]

lemma first_size (hw : w ∈ D.squares) : 3 ≤ (D.firstRow w).card := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
  have f := D.rotate_mem ht
  have h := D.square_mem ht
  have sq : (I*t)^2+t^2=0 := by rw [mul_pow,I_sq];ring
  apply card_three_of_pair (p:=I*t) (q:=(t^2)⁻¹)
  · exact mem_filter.mpr ⟨f,(through_red (D.from_T f)).mpr (by rw [sq,zero_mul])⟩
  · have u := D.neg_mem f
    exact mem_filter.mpr ⟨u,(through_red (D.from_T u)).mpr (by rw [neg_sq,sq,zero_mul])⟩
  · have nz := D.from_T ht
    exact mem_filter.mpr ⟨h,(through_red (D.from_T h)).mpr
      (by rw [mul_inv_cancel₀ (pow_ne_zero 2 nz),sub_self,mul_zero])⟩
  · exact D.from_T f
  · rw [mul_pow,I_pow_four,one_mul]
    exact D.power_gap ht

lemma second_size (hw : w ∈ D.squares) : 3 ≤ (D.secondRow w).card := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
  have f := D.neg_mem ht
  have h := D.neg_mem (D.square_mem ht)
  apply card_three_of_pair (p:=t) (q:=-(t^2)⁻¹)
  · exact mem_filter.mpr ⟨ht,(through_blue (D.from_T ht)).mpr (by rw [sub_self,zero_mul])⟩
  · exact mem_filter.mpr ⟨f,(through_blue (D.from_T f)).mpr (by rw [neg_sq,sub_self,zero_mul])⟩
  · have nz := D.from_T ht
    exact mem_filter.mpr ⟨h,(through_blue (D.from_T h)).mpr (by
      rw [mul_neg,mul_inv_cancel₀ (pow_ne_zero 2 nz),neg_add_cancel,mul_zero])⟩
  · exact D.from_T ht
  · have v : (-(t^2)⁻¹)^4 = ((t^2)⁻¹)^4 := by ring
    rw [v]
    exact D.power_gap ht

lemma square_count : D.g ≤ 2*D.squares.card := by
  have b : D.T ⊆ D.squares.biUnion (fun w => Polynomial.nthRootsFinset 2 w) := by
    intro t ht
    exact mem_biUnion.mpr ⟨t^2,mem_image_of_mem _ ht,
      (Polynomial.mem_nthRootsFinset (by decide : 0<2) _).mpr rfl⟩
  rw [← D.t_card]
  refine (card_le_card b).trans ((card_biUnion_le).trans ?_)
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w _
  rw [Polynomial.nthRootsFinset]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

end Size

end OrchardSix
end

/- ## 9. The long lines contribute nine times the smaller order -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

namespace Chart
variable {D : Size} (R : Chart D) {w v : ℂ}

def sectionPairs (w : ℂ) :=
  ((D.firstRow w).image R.red) ×ˢ ((D.secondRow w).image R.blue)

def longPairs := D.squares.biUnion R.sectionPairs

lemma section_mem {p q : Pt} (h : (p,q) ∈ R.sectionPairs w) :
    ∃ t ∈ D.T, ∃ u ∈ D.T, R.red t=p ∧ R.blue u=q ∧
      Through w t (ordinate t) ∧ Through w u (-ordinate u) := by
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨t,ht,ep⟩ := mem_image.mp hp
  obtain ⟨u,hu,eq⟩ := mem_image.mp hq
  exact ⟨t,(mem_filter.mp ht).1,u,(mem_filter.mp hu).1,ep,eq,
    (mem_filter.mp ht).2,(mem_filter.mp hu).2⟩

lemma section_size (hw : w ∈ D.squares) : 9 ≤ (R.sectionPairs w).card := by
  have a : D.firstRow w ⊆ D.H := (filter_subset _ _).trans D.t_sub
  have b : D.secondRow w ⊆ D.T := filter_subset _ _
  rw [sectionPairs,card_product,card_image_of_injOn (R.red_inj.mono (coe_subset.mpr a)),
    card_image_of_injOn (R.blue_inj.mono (coe_subset.mpr b))]
  exact Nat.mul_le_mul (D.first_size hw) (D.second_size hw)

lemma long_rich : R.longPairs ⊆ edges R.marks R.A R.B := by
  rintro ⟨p,q⟩ h
  obtain ⟨w,hw,hpq⟩ := mem_biUnion.mp h
  obtain ⟨t,ht,u,hu,rfl,rfl,tw,uw⟩ := R.section_mem hpq
  obtain ⟨v,hv,vu⟩ := exists_mem_ne (lt_of_lt_of_le (by decide : 1<3) (D.second_size hw)) u
  obtain ⟨hv',vw⟩ := mem_filter.mp hv
  have x := D.t_sub ht
  have e := R.red_blue x hu
  refine edge.mpr ⟨R.red_mem x,R.blue_mem hu,e,R.blue v,
    R.b_sub (R.blue_mem hv'),(R.red_blue x hv').symm,fun eq => vu (R.blue_inj hv' hu eq),?_⟩
  apply ((R.red_shows x).line_iff (R.blue_shows hu) (R.blue_shows hv') e).mpr
  exact through_test tw uw vw

lemma sections_disjoint (ne : w ≠ v) : Disjoint (R.sectionPairs w) (R.sectionPairs v) := by
  rw [disjoint_left]
  rintro ⟨p,q⟩ hw hv
  obtain ⟨t,ht,u,hu,rfl,rfl,tw,uw⟩ := R.section_mem hw
  obtain ⟨x,hx,y,hy,ep,eq,xv,yv⟩ := R.section_mem hv
  have er := R.red_inj (D.t_sub hx) (D.t_sub ht) ep
  have eb := R.blue_inj hy hu eq
  subst x y
  exact ne (through_unique (ordinate_ne (D.from_T hu) (D.no_flex hu)) tw uw xv yv)

lemma long_size : 9*D.g ≤ 2*R.longPairs.card := by
  have eq : R.longPairs.card = ∑ w ∈ D.squares, (R.sectionPairs w).card :=
    card_biUnion (fun _ _ _ _ ne => R.sections_disjoint ne)
  have f : ∑ _w ∈ D.squares, (9:ℕ) ≤ ∑ w ∈ D.squares, (R.sectionPairs w).card :=
    sum_le_sum (fun _ hw => R.section_size hw)
  rw [sum_const,smul_eq_mul] at f
  have := D.square_count
  omega

end Chart

end OrchardSix
end

/- ## 10. Three more families of rich pairs through the extra marks -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

def partner (c t : ℂ) := -(c*t)⁻¹

lemma partner_line {c t : ℂ} (hc : c ∈ axes) (ht : t≠0) :
    test c 0 t (-ordinate t) (partner c t) (ordinate (partner c t))=0 := by
  have n := axis_ne hc
  have h : c^2*t*test c 0 t (-ordinate t) (partner c t) (ordinate (partner c t)) =
      (1-c*t^2)*(c^3+1) := by
    unfold test partner ordinate
    field_simp
    ring
  rw [axis_pow hc,neg_add_cancel,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero 2 n) ht)

lemma partner_not {D : Size} {c t : ℂ} (hc : c ∈ axes) (ht : t ∈ D.T) :
    partner c t ∉ D.T := by
  intro h
  obtain h' := D.mem_T.mp h
  unfold partner at h'
  rw [← neg_one_mul,mul_pow,inv_pow,mul_pow,D.minus_fixed,D.axis_fixed hc,
    D.mem_T.mp ht,one_mul,one_mul] at h'
  have e : D.ζ^2=1 := by
    have g := inv_mul_cancel₀ D.cube_nz
    rw [h'] at g
    rwa [sq]
  exact D.cube_root.pow_ne_one_of_pos_of_lt (by decide : 2≠0) (by decide) e

def flexes := Polynomial.nthRootsFinset 3 (1:ℂ)

lemma flex_count : flexes.card=3 := (isPrimitiveRoot_exp 3 (by decide)).card_nthRootsFinset

lemma flex_pow {t : ℂ} (ht : t ∈ flexes) : t^3=1 :=
  (Polynomial.mem_nthRootsFinset (by decide : 0<3) (1:ℂ)).mp ht

lemma flex_sub (D : Size) : flexes ⊆ D.H := by
  intro t ht
  rw [D.mem_H,pow_mul,flex_pow ht,one_pow]

lemma partner_nonflex {D : Size} {c t : ℂ} (hc : c ∈ axes) (ht : t ∈ D.T) :
    partner c t ∉ flexes := by
  intro h
  have e := flex_pow h
  unfold partner at e
  rw [show 3=2+1 by rfl,pow_succ,neg_sq] at e
  have eq : ((c*t)⁻¹)^3 = -1 := by rw [pow_succ]; linear_combination -e
  rw [inv_pow,mul_pow,axis_pow hc,neg_one_mul,inv_neg] at eq
  have h1 : (t^3)⁻¹=1 := neg_injective eq
  exact D.no_flex ht (inv_eq_one.mp h1)

lemma three_rich {K : Finset Pt} {p q r : Pt} (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K)
    (pq : p≠q) (pr : p≠r) (rq : r≠q) (e : area p q r=0) :
    Rich K p q ∧ Rich K p r ∧ Rich K r q := by
  refine ⟨⟨pq,r,hr,pr.symm,rq,(on_line pq).mpr e⟩,
    ⟨pr,q,hq,pq.symm,rq.symm,(on_line pr).mpr ?_⟩,
    ⟨rq,p,hp,pr,pq,(on_line rq).mpr ?_⟩⟩
  · unfold area at *
    linear_combination -e
  · unfold area at *
    linear_combination -e

namespace Chart
variable {D : Size} (R : Chart D) {t u c b : ℂ}

lemma mixed (hc : c ∈ axes) (ht : t ∈ D.T) :
    Rich R.marks (R.white c) (R.blue t) ∧
    Rich R.marks (R.white c) (R.red (partner c t)) ∧
    Rich R.marks (R.red (partner c t)) (R.blue t) := by
  have wh := R.white_shows hc
  have h : partner c t ∈ D.H := D.opposite_mem hc ht
  apply three_rich (R.w_sub (R.white_mem hc)) (R.b_sub (R.blue_mem ht))
    (R.a_sub (R.red_mem h)) (R.white_blue hc ht) (R.white_red hc h) (R.red_blue h ht)
  apply (wh.area_iff (R.blue_shows ht) (R.red_shows h)).mpr
  exact partner_line hc (D.from_T ht)

lemma WB_size : 3*D.g ≤ (edges R.marks R.W R.B).card := by
  rw [← R.size_B,← R.size_W,← card_product]
  apply card_le_card
  rintro ⟨p,q⟩ hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (show p ∈ R.W from hp)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (show q ∈ R.B from hq)
  exact edge.mpr ⟨hp,hq,(R.mixed hc ht).1⟩

lemma WA_size : 3*D.g+9 ≤ (edges R.marks R.W R.A).card := by
  let L := R.W ×ˢ (flexes.image R.red)
  have size : L.card=9 := by
    have inj := R.red_inj.mono (coe_subset.mpr (flex_sub D))
    rw [show L=R.W ×ˢ flexes.image R.red from rfl,card_product,
      card_image_of_injOn inj,R.size_W,flex_count]
  have sub : L ⊆ edges R.marks R.W R.A := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (show p ∈ R.W from hp)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show q ∈ flexes.image R.red from hq)
    have hT := flex_sub D ht
    have e : ordinate t=0 := by
      have g := ordinate_eq (D.from_H hT)
      rw [flex_pow ht,sub_self] at g
      exact (mul_eq_zero.mp g).resolve_left (D.from_H hT)
    obtain ⟨b,hb,bc⟩ := exists_mem_ne (show 1 < axes.card by rw [axes_card];decide) c
    have n := R.white_red hc hT
    refine edge.mpr ⟨hp,R.red_mem hT,n,R.white b,R.w_sub (R.white_mem hb),
      (fun he => bc (R.white_inj hb hc he)),R.white_red hb hT,?_⟩
    rw [(R.white_shows hc).line_iff (R.red_shows hT) (R.white_shows hb) n]
    simp [e,test]
  have left : 3*D.g ≤ ((edges R.marks R.W R.A) \ L).card := by
    rw [← D.t_card,← axes_card,← card_product]
    apply small_image (fun z : ℂ × ℂ => (R.white z.1,R.red (partner z.1 z.2)))
    · rintro ⟨c,t⟩ hct ⟨b,u⟩ hbu e
      change (R.white c,R.red (partner c t))=(R.white b,R.red (partner b u)) at e
      obtain ⟨hc,ht⟩ := mem_product.mp hct
      obtain ⟨hb,hu⟩ := mem_product.mp hbu
      have e1 : c=b := R.white_inj hc hb (congrArg Prod.fst e)
      have e2 : partner c t=partner b u :=
        R.red_inj (D.opposite_mem hc ht) (D.opposite_mem hb hu) (congrArg Prod.snd e)
      subst b
      have et : t=u := mul_left_cancel₀ (axis_ne hc) (inv_injective (neg_injective e2))
      rw [et]
    · rintro ⟨c,t⟩ hct
      obtain ⟨hc,ht⟩ := mem_product.mp hct
      refine mem_sdiff.mpr ⟨edge.mpr ⟨R.white_mem hc,
        R.red_mem (D.opposite_mem hc ht),(R.mixed hc ht).2.1⟩,?_⟩
      intro hx
      obtain ⟨u,hu,eu⟩ := mem_image.mp (mem_product.mp hx).2
      have e : u = partner c t := R.red_inj (flex_sub D hu) (D.opposite_mem hc ht) eu
      exact partner_nonflex hc ht (by rw [← e]; exact hu)
  have e := card_sdiff_add_card_eq_card sub
  omega

def shortPair (z : ℂ × ℂ) := (R.red (partner z.1 z.2),R.blue z.2)
def shortPairs := (axes ×ˢ D.T).image R.shortPair

lemma short_size : R.shortPairs.card=3*D.g := by
  have inj : Set.InjOn R.shortPair (↑(axes ×ˢ D.T) : Set (ℂ × ℂ)) := by
    rintro ⟨c,t⟩ hct ⟨b,u⟩ hbu e
    obtain ⟨hc,ht⟩ := mem_product.mp hct
    obtain ⟨hb,hu⟩ := mem_product.mp hbu
    have e1 : t=u := R.blue_inj ht hu (congrArg Prod.snd e)
    have e2 : partner c t=partner b u :=
      R.red_inj (D.opposite_mem hc ht) (D.opposite_mem hb hu) (congrArg Prod.fst e)
    subst u
    have et : c=b := mul_right_cancel₀ (D.from_T ht) (inv_injective (neg_injective e2))
    rw [et]
  rw [shortPairs,card_image_of_injOn inj,card_product,axes_card,D.t_card]

lemma short_rich : R.shortPairs ⊆ edges R.marks R.A R.B := by
  intro p h
  obtain ⟨⟨c,t⟩,hct,rfl⟩ := mem_image.mp h
  obtain ⟨hc,ht⟩ := mem_product.mp hct
  exact edge.mpr ⟨R.red_mem (D.opposite_mem hc ht),R.blue_mem ht,(R.mixed hc ht).2.2⟩

lemma separate : Disjoint R.shortPairs R.longPairs := by
  rw [disjoint_left]
  intro p h k
  obtain ⟨⟨c,t⟩,hct,rfl⟩ := mem_image.mp h
  obtain ⟨hc,ht⟩ := mem_product.mp hct
  obtain ⟨w,_,v⟩ := mem_biUnion.mp k
  obtain ⟨r,hr,_,_,e,_⟩ := R.section_mem v
  have f := R.red_inj (D.t_sub hr) (D.opposite_mem hc ht) e
  apply partner_not hc ht
  unfold partner
  rwa [← f]

lemma AB_size : 15*D.g ≤ 2*(edges R.marks R.A R.B).card := by
  have h := card_le_card (union_subset R.short_rich R.long_rich)
  rw [card_union_of_disjoint R.separate,R.short_size] at h
  have := R.long_size
  omega

end Chart

end OrchardSix
end

/- ## 11. The count of rich ordered pairs -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

namespace Chart
variable {D : Size} (R : Chart D)

lemma WW_size : 6 ≤ (edges R.marks R.W R.W).card := by
  have sm : R.W.offDiag ⊆ edges R.marks R.W R.W := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp h
    change p ∈ R.W at hp
    change q ∈ R.W at hq
    change p ≠ q at ne
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    have d : ({c,b} : Finset ℂ).card < axes.card :=
      card_le_two.trans_lt (by rw [axes_card]; decide)
    obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card d
    simp only [mem_insert,mem_singleton,not_or] at hn
    refine edge.mpr ⟨hp,hq,ne,R.white t,R.w_sub (R.white_mem ht),?_,?_,?_⟩
    · exact fun h => hn.1 (R.white_inj ht hc h)
    · exact fun h => hn.2 (R.white_inj ht hb h)
    · exact R.white_line hc hb ht (ne_of_apply_ne R.white ne)
  have e := card_le_card sm
  rwa [offDiag_card,R.size_W] at e

lemma AA_size : (3*D.g)^2+6 ≤ (edges R.marks R.A R.A).card+3*(3*D.g) := by
  have f := inside R.red_inj R.red_chords (fun _ => D.from_H)
    (fun _ a _ => D.complete_H a) R.a_sub flexes (flex_sub D) (fun _ => flex_pow)
  rw [D.h_card,flex_count] at f
  exact f

lemma BB_size : D.g^2 ≤ (edges R.marks R.B R.B).card+3*D.g := by
  have f := inside R.blue_inj R.blue_chords (fun _ => D.from_T)
    (fun _ a _ => D.complete_T a) R.b_sub ∅ (empty_subset _) (by simp)
  rw [D.t_card,card_empty,mul_zero,add_zero] at f
  exact f

/-- The constant term counts the six ordered pairs of W, their eighteen
ordered cross-pairs with the flexes and the six recovered from overlapping
exclusions on the larger group. -/
theorem total_rich : 10*D.g^2+15*D.g+30 ≤ (edges R.marks R.marks R.marks).card := by
  have h := sum_edges R.marks R.AB R.AW R.BW
  change 10*D.g^2+15*D.g+30 ≤
    (edges R.marks (R.A ∪ R.B ∪ R.W) (R.A ∪ R.B ∪ R.W)).card
  rw [h]
  nlinarith only [R.AA_size,R.BB_size,R.WW_size,R.WA_size,R.WB_size,R.AB_size]

end Chart

end OrchardSix
end

/- ## 12. The larger group as a rational graph -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

/-- The two polynomials defining the graph in the chosen chart. -/
def den {R : Type} [CommRing R] (k x : R) := 1-2*x+(k+1)*x^2
def num {R : Type} [CommRing R] (k x : R) := -3*x+6*x^2+(k-3)*x^3

def OnGraph (k : ℝ) (p : Pt) : Prop := num k p.1-den k p.1*p.2 = 0

lemma den_pos {k : ℝ} (hk : 0<k) (x : ℝ) : 0<den k x := by
  by_cases h : x=0
  · simp [den,h]
  unfold den
  nlinarith [sq_nonneg (1-x),mul_pos hk (sq_pos_of_ne_zero h)]

lemma Shows.on_graph {a : ℝ} {p : Pt} {t z : ℂ} (P : Shows a p t z) :
    OnGraph (a^2) p ↔ t*z=t^3-1 := by
  have n := P.den
  have e : (form a t)^3 * (num ((a:ℂ)^2) ((1-t)/form a t) -
      OrchardSix.den ((a:ℂ)^2) ((1-t)/form a t)*(z/form a t)) = 4*(a:ℂ)^2*(1-t^3+t*z) := by
    unfold num OrchardSix.den
    field_simp
    unfold form
    linear_combination -(3*(1-t)+z)*(a:ℂ)^2*(1+t)^2*I_sq
  have a0 : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr P.ne
  have k : 4*(a:ℂ)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 a0)
  unfold OnGraph num OrchardSix.den
  rw [← Complex.ofReal_eq_zero]
  push_cast
  rw [P.x,P.y]
  change num ((a:ℂ)^2) ((1-t)/form a t) -
    OrchardSix.den ((a:ℂ)^2) ((1-t)/form a t)*(z/form a t)=0 ↔ _
  rw [← mul_eq_zero_iff_left (pow_ne_zero 3 n),e,mul_eq_zero_iff_left k]
  constructor <;> intro f <;> linear_combination f

namespace Chart
variable {D : Size} (R : Chart D) {p : Pt}

lemma on_A (hp : p ∈ R.A) : OnGraph (R.a^2) p := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  exact (R.red_shows ht).on_graph.mpr (ordinate_eq (D.from_H ht))

lemma off_B (hp : p ∈ R.B) : ¬ OnGraph (R.a^2) p := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  rw [(R.blue_shows ht).on_graph,mul_neg,ordinate_eq (D.from_T ht)]
  intro h
  exact D.no_flex ht (by linear_combination -h/2)

lemma off_W (hp : p ∈ R.W) : ¬ OnGraph (R.a^2) p := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  rw [(R.white_shows ht).on_graph,axis_pow ht,mul_zero]
  norm_num

lemma graph_eq (hp : p ∈ R.marks) (e : OnGraph (R.a^2) p) : p ∈ R.A := by
  rcases mem_union.mp hp with g|h
  · exact (mem_union.mp g).resolve_right (fun k => R.off_B k e)
  · exact (R.off_W h e).elim

end Chart

end OrchardSix
end

/- ## 13. Clearing the denominator of a cubic -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

open Polynomial

lemma small_quotient {D B : ℝ[X]} (deg : D.natDegree=2) (sm : B.natDegree ≤ 2)
    (div : D ∣ B) : ∃ t : ℝ, B=D*C t := by
  obtain ⟨P,rfl⟩ := div
  by_cases z : P=0
  · exact ⟨0,by simp [z]⟩
  have n : D≠0 := by intro h; simp [h] at deg
  rw [natDegree_mul n z,deg] at sm
  exact ⟨P.coeff 0,congrArg (D*·) (eq_C_of_natDegree_eq_zero (by omega))⟩

lemma eliminate {D N A B F J : ℝ[X]} (deg : D.natDegree=2)
    (co : IsCoprime D N) (hb : B.natDegree ≤ 2)
    (hf : F.natDegree < 2) (hj : J.natDegree < 2)
    (id : A*D^3+B*N*D^2+F*N^2*D+J*N^3=0) :
    ∃ t : ℝ, J=0 ∧ F=0 ∧ B=D*C t ∧ A=-(N*C t) := by
  have d0 : D≠0 := by intro e; simp [e] at deg
  have dj : D ∣ J := by
    apply (co.pow_right (n:=3)).dvd_of_dvd_mul_right
    refine ⟨-(A*D^2+B*N*D+F*N^2),?_⟩
    linear_combination id
  have ej : J = 0 := by
    by_contra n
    have := natDegree_le_of_dvd dj n
    omega
  have id' : A*D^2+B*N*D+F*N^2=0 := by
    apply mul_right_cancel₀ d0
    rw [ej] at id
    linear_combination id
  have df : D ∣ F := by
    apply (co.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨-(A*D+B*N),?_⟩
    linear_combination id'
  have ef : F=0 := by
    by_contra n
    have := natDegree_le_of_dvd df n
    omega
  have id'' : A*D+B*N=0 := by
    apply mul_right_cancel₀ d0
    rw [ef] at id'
    linear_combination id'
  have db : D ∣ B := by
    apply co.dvd_of_dvd_mul_right
    refine ⟨-A,?_⟩
    linear_combination id''
  obtain ⟨t,et⟩ := small_quotient deg hb db
  refine ⟨t,ej,ef,et,?_⟩
  apply mul_right_cancel₀ d0
  rw [et] at id''
  linear_combination id''

end OrchardSix
end

/- ## 14. Restriction to the rational graph -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

open Polynomial

lemma den_degree {k : ℝ} (hk : 0<k) : (den (C k) X).natDegree=2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold den
    compute_degree!
  · have eq : den (C k) X = C 1 - C 2*X + C (k+1)*X^2 := by
      simp [den,map_ofNat]
    rw [eq,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    simp [coeff_X,coeff_one]
    linarith

lemma coprime {k : ℝ} (hk : 0<k) : IsCoprime (den (C k) X) (num (C k) X) := by
  have x : IsCoprime (den (C k) X) X :=
    ⟨1,2-(C k+1)*X,by unfold den;ring⟩
  have y : IsCoprime (den (C k) X) (C (4*k)) := by
    refine ⟨0,C ((4*k)⁻¹),?_⟩
    rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ (by positivity),map_one]
  have z := (y.mul_right (x.pow_right (n:=3))).add_mul_right_right (-3*X)
  have f : num (C k) X = C (4*k)*X^3 + (-3*X)*den (C k) X := by
    simp only [map_mul,map_ofNat,num,den]
    ring
  rwa [f]

def along (k : ℝ) (A B F J : ℝ[X]) :=
  let D := den (C k) X
  let N := num (C k) X
  A*D^3+B*N*D^2+F*N^2*D+J*N^3

lemma along_degree (k : ℝ) (A B F J : ℝ[X])
    (a : A.natDegree ≤ 3) (b : B.natDegree ≤ 2)
    (f : F.natDegree ≤ 1) (j : J.natDegree ≤ 0) : (along k A B F J).natDegree ≤ 9 := by
  let D := den (C k) X
  let N := num (C k) X
  have hd : D.natDegree ≤ 2 := by unfold D den; compute_degree!
  have hn : N.natDegree ≤ 3 := by unfold N num; compute_degree!
  have power (P : ℝ[X]) (i : ℕ) : (P^i).natDegree ≤ i*P.natDegree :=
    (natDegree_pow ..).le
  have u : (A*D^3).natDegree ≤ 9 := by
    refine (natDegree_mul_le ..).trans ?_
    have := power D 3
    omega
  have v : (B*N*D^2).natDegree ≤ 9 := by
    refine (natDegree_mul_le ..).trans ?_
    have := natDegree_mul_le (p:=B) (q:=N)
    have := power D 2
    omega
  have w : (F*N^2*D).natDegree ≤ 9 := by
    refine (natDegree_mul_le ..).trans ?_
    have := natDegree_mul_le (p:=F) (q:=N^2)
    have := power N 2
    omega
  have z : (J*N^3).natDegree ≤ 9 := by
    refine (natDegree_mul_le ..).trans ?_
    have := power N 3
    omega
  have sum9 {p q : ℝ[X]} (f : p.natDegree ≤ 9) (g : q.natDegree ≤ 9) :
      (p+q).natDegree ≤ 9 := (natDegree_add_le ..).trans (max_le f g)
  exact sum9 (sum9 (sum9 u v) w) z

lemma along_zero {k : ℝ} (A B F J : ℝ[X]) {p : Pt} (hx : OnGraph k p)
    (h : A.eval p.1 + B.eval p.1*p.2 + F.eval p.1*p.2^2 + J.eval p.1*p.2^3 = 0) :
    (along k A B F J).eval p.1=0 := by
  have n : (num (C k) X).eval p.1=num k p.1 := by simp [num]
  have d : (den (C k) X).eval p.1=den k p.1 := by simp [den]
  have e := sub_eq_zero.mp hx
  simp only [along,eval_add,eval_mul,eval_pow,n,d,e]
  linear_combination (den k p.1)^3*h

lemma along_rigidity {k : ℝ} (hk : 0<k) (A B F J : ℝ[X])
    (b : B.natDegree ≤ 2)
    (f : F.natDegree ≤ 1) (j : J.natDegree ≤ 0)
    (hz : along k A B F J=0) :
    ∃ t : ℝ, ∀ x y, A.eval x+B.eval x*y+F.eval x*y^2+J.eval x*y^3 =
      t*(num k x-den k x*y) := by
  obtain ⟨z,ej,ef,eb,ea⟩ := eliminate (den_degree hk) (coprime hk) b
    (by omega : F.natDegree<2) (by omega : J.natDegree<2) hz
  refine ⟨-z,?_⟩
  intro x y
  rw [ea,eb,ef,ej]
  simp [num,den]
  ring

end OrchardSix
end

/- ## 15. A plane cubic as a polynomial of degree three in y -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

open Polynomial

abbrev PlanePoly := MvPolynomial (Fin 2) ℝ

def evP (p : PlanePoly) (x y : ℝ) := MvPolynomial.eval ![x,y] p

def Ten (p : PlanePoly) : Prop :=
  ∃ a b c d e f g h i j : ℝ, ∀ x y, evP p x y =
      a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3

lemma Ten.add {p q : PlanePoly} (hp : Ten p) (hq : Ten q) : Ten (p+q) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,u⟩ := hp
  obtain ⟨a',b',c',d',e',f',g',h',i',j',w⟩ := hq
  refine ⟨a+a',b+b',c+c',d+d',e+e',f+f',g+g',h+h',i+i',j+j',?_⟩
  intro x y
  rw [show evP (p+q) x y = evP p x y + evP q x y from map_add ..,u,w]
  ring

lemma Ten.mono (v : Fin 2 →₀ ℕ) (c : ℝ) (d : v 0 + v 1 ≤ 3) :
    Ten (MvPolynomial.monomial v c) := by
  have ev (x y : ℝ) : evP (MvPolynomial.monomial v c) x y = c*(x^(v 0)*y^(v 1)) := by
    rw [evP,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    rfl
  have opts : (v 0 = 0 ∧ v 1 = 0) ∨
      (v 0 = 1 ∧ v 1 = 0) ∨
      (v 0 = 0 ∧ v 1 = 1) ∨
      (v 0 = 2 ∧ v 1 = 0) ∨
      (v 0 = 1 ∧ v 1 = 1) ∨
      (v 0 = 0 ∧ v 1 = 2) ∨
      (v 0 = 3 ∧ v 1 = 0) ∨
      (v 0 = 2 ∧ v 1 = 1) ∨
      (v 0 = 1 ∧ v 1 = 2) ∨
      (v 0 = 0 ∧ v 1 = 3) := by omega
  rcases opts with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
  · refine ⟨c,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,c,0,0,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,c,0,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,c,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,c,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,c,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,c,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,0,c,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,0,0,c,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,0,0,0,c,?_⟩
    intro x y; rw [ev,r,s]; ring

lemma ten {p : PlanePoly} (h : p.totalDegree ≤ 3) : Ten p := by
  have claim (s : Finset (Fin 2 →₀ ℕ)) (sub : s ⊆ p.support) :
      Ten (∑ v ∈ s, MvPolynomial.monomial v (MvPolynomial.coeff v p)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      refine ⟨0,0,0,0,0,0,0,0,0,0,?_⟩
      simp [evP]
    | @insert a s ne ih =>
      rw [sum_insert ne]
      refine Ten.add (Ten.mono _ _ ?_) (ih (subset_insert _ _ |>.trans sub))
      have t := (MvPolynomial.le_totalDegree (sub (mem_insert_self a s))).trans h
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at t
      exact t
  exact p.as_sum.symm ▸ claim p.support Subset.rfl

theorem repr_cubic {p : PlanePoly} (h : p.totalDegree ≤ 3) :
    ∃ A B F J : ℝ[X], A.natDegree ≤ 3 ∧ B.natDegree ≤ 2 ∧ F.natDegree ≤ 1 ∧
      J.natDegree ≤ 0 ∧ ∀ x y, evP p x y = A.eval x+B.eval x*y+F.eval x*y^2+J.eval x*y^3 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,u⟩ := ten h
  refine ⟨C a+C b*X+C d*X^2+C g*X^3,C c+C e*X+C h*X^2,C f+C i*X,C j,?_,?_,?_,?_,?_⟩
  · compute_degree!
  · compute_degree!
  · compute_degree!
  · simp
  intro x y
  rw [u]
  simp
  ring

end OrchardSix
end

/- ## 16. Ten points determine the graph cubic -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

open Polynomial

theorem cubic_rigidity {p : PlanePoly} {k : ℝ} (hk : 0<k) (pn : p ≠ 0)
    (deg : p.totalDegree ≤ 3) {S : Finset Pt} (ne : 9 < S.card)
    (onE : ∀ q ∈ S, OnGraph k q) (onP : ∀ q ∈ S, evP p q.1 q.2=0) :
    ∀ q : Pt, evP p q.1 q.2=0 → OnGraph k q := by
  obtain ⟨A,B,F,J,a,b,f,j,hp⟩ := repr_cubic deg
  have inj : Set.InjOn Prod.fst (S:Set Pt) := by
    intro m hm n hn e
    change m.1=n.1 at e
    have H (q : Pt) (h : q ∈ S) : q.2=num k q.1/den k q.1 := by
      rw [eq_div_iff (den_pos hk _).ne',mul_comm,eq_comm]
      exact sub_eq_zero.mp (onE _ h)
    exact Prod.ext e (by rw [H _ hm,H _ hn,e])
  have z : along k A B F J=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image Prod.fst)
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      apply along_zero _ _ _ _ (onE q hq)
      rw [← hp,onP _ hq]
    rw [card_image_of_injOn inj]
    exact (along_degree k A B F J a b f j).trans_lt ne
  obtain ⟨t,force⟩ := along_rigidity hk A B F J b f j z
  have u (x y) : evP p x y = t*(num k x-den k x*y) := (hp x y).trans (force x y)
  have tn : t ≠ 0 := by
    intro eq
    apply pn
    apply MvPolynomial.funext
    intro v
    have two : v = ![v 0,v 1] := by ext r; fin_cases r <;> rfl
    rw [two,map_zero]
    exact (u _ _).trans (by rw [eq,zero_mul])
  intro q hq
  rw [u] at hq
  exact (mul_eq_zero.mp hq).resolve_left tn

section

open MvPolynomial

def equation (k : ℝ) : PlanePoly :=
  let x : PlanePoly := MvPolynomial.X 0
  let y : PlanePoly := MvPolynomial.X 1
  (MvPolynomial.C (-3)*x+MvPolynomial.C 6*x^2+MvPolynomial.C (k-3)*x^3) -
    (1+MvPolynomial.C (-2)*x+MvPolynomial.C (k+1)*x^2)*y

lemma equation_deg (k : ℝ) : (equation k).totalDegree ≤ 3 := by
  let x : PlanePoly := MvPolynomial.X 0
  have sm (r : ℝ) (i : ℕ) :
      (MvPolynomial.C r*x^i).totalDegree ≤ i :=
    (totalDegree_mul ..).trans (by simp [x,totalDegree_X_pow])
  have s (r : ℝ) : (MvPolynomial.C r*x).totalDegree ≤ 1 := by simpa using sm r 1
  have a : (MvPolynomial.C (-3)*x+MvPolynomial.C 6*x^2).totalDegree ≤ 2 :=
    (totalDegree_add ..).trans (max_le ((s _).trans (by decide)) (sm ..))
  have b : (1+MvPolynomial.C (-2)*x+MvPolynomial.C (k+1)*x^2).totalDegree ≤ 2 :=
    (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
      (max_le (by simp) ((s _).trans (by decide)))) (sm ..))
  unfold equation
  apply (totalDegree_sub ..).trans
  refine max_le ((totalDegree_add ..).trans (max_le (a.trans (by decide)) (sm ..))) ?_
  exact (totalDegree_mul ..).trans (by rw [totalDegree_X];exact Nat.add_le_add_right b 1)

lemma equation_eval (k : ℝ) (p : Pt) :
    evP (equation k) p.1 p.2 = num k p.1-den k p.1*p.2 := by
  simp [evP,equation,num,den,map_ofNat]
  ring_nf
  exact Or.inl True.intro

lemma equation_ne (k : ℝ) : equation k ≠ 0 := by
  intro h
  have e := equation_eval k (0,1)
  rw [h] at e
  norm_num [evP,num,den] at e

end

end OrchardSix
end

/- ## 17. An infinite exception at density five eighths -/

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace OrchardSix

namespace Chart
variable {D : Size} (R : Chart D)

lemma cubic_A : Green69.OnCubic R.A := by
  refine ⟨equation (R.a^2),equation_ne _,equation_deg _,?_⟩
  intro p h
  exact (equation_eval _ p).trans (R.on_A h)

lemma cubic_cap {S : Finset Pt} (hs : S ⊆ R.marks) (hc : Green69.OnCubic S) :
    S.card ≤ 3*D.g := by
  by_contra! h
  have large : 9 < (S ∩ R.A).card := by
    have le := card_le_card (union_subset hs R.a_sub)
    have eq := card_union_add_card_inter S R.A
    have := D.twelve
    rw [R.marks_card] at le
    rw [R.size_A] at eq
    omega
  obtain ⟨p,hp,deg,z⟩ := hc
  have rigid := cubic_rigidity (sq_pos_of_ne_zero R.ne) hp deg large
    (fun q hq => R.on_A (mem_inter.mp hq).2)
    (fun q hq => z _ (mem_inter.mp hq).1)
  have incl : S ⊆ R.A := fun q hq => R.graph_eq (hs hq) (rigid q (z _ hq))
  exact h.not_ge ((card_le_card incl).trans R.size_A.le)

lemma rich_bound :
    10*D.g^2+15*D.g+30 ≤ Green69.numPairsWithThird R.marks := by
  have e : edges R.marks R.marks R.marks = (R.marks ×ˢ R.marks).filter
      (fun p => p.1 ≠ p.2 ∧ ∃ z ∈ R.marks,
        z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2]) := by
    ext x
    rw [edges,mem_filter,mem_filter]
    rfl
  unfold Green69.numPairsWithThird
  rw [← e]
  exact R.total_rich

lemma line_bound : Green69.AtMostOnLine 6 R.marks := by
  exact fun _ h col => R.cap_six h col

end Chart

/-- Two nodal cubics and three extra marks. For every positive multiple
g of twelve we get 4g+3 points, a line cap of six, the stated lower
bound on rich ordered pairs, and maximum cubic size exactly 3g. -/
theorem six_lines (g : ℕ) (gp : 0 < g) (gd : 12 ∣ g) :
    ∃ S : Finset (ℝ × ℝ), S.card = 4*g+3 ∧ Green69.AtMostOnLine 6 S ∧
      10*g^2+15*g+30 ≤ Green69.numPairsWithThird S ∧
      (∃ A ⊆ S, A.card=3*g ∧ Green69.OnCubic A) ∧
      ∀ A ⊆ S, Green69.OnCubic A → A.card ≤ 3*g := by
  obtain ⟨R⟩ := has_chart ⟨g,gp,gd⟩
  exact ⟨R.marks,R.marks_card,R.line_bound,R.rich_bound,
    ⟨R.A,R.a_sub,R.size_A,R.cubic_A⟩,fun _ h c => R.cubic_cap h c⟩

/-- The ceiling of 3n/4 - 3/2 cannot give the optimal point guarantee
for every sufficiently large n at density 5/8 and line cap six. -/
theorem infinite_exception (N : ℕ) :
    ∃ S : Finset (ℝ × ℝ), N < S.card ∧ Green69.AtMostOnLine 6 S ∧
      (5/8:ℝ)*(S.card:ℝ)^2 < Green69.numPairsWithThird S ∧
      ∀ A ⊆ S, Green69.OnCubic A →
        (A.card:ℤ) < ⌈(3/4:ℝ)*S.card-3/2⌉ := by
  let g := 12*(N+1)
  obtain ⟨S,hs,hh,hr,_,h⟩ := six_lines g (by unfold g; omega) (dvd_mul_right _ _)
  refine ⟨S,by unfold g at hs; omega,hh,?_,?_⟩
  · have f : 10*(g:ℝ)^2+15*g+30 ≤ Green69.numPairsWithThird S := by exact_mod_cast hr
    rw [hs]
    push_cast
    linarith
  · intro A hA c
    have k : (A.card:ℝ) ≤ 3*g := by exact_mod_cast h A hA c
    rw [Int.lt_ceil,hs]
    push_cast
    linarith

end OrchardSix
end
