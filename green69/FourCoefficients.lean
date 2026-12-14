import FourMarks

/-!
# Mixed lines of the order-six construction

Write a line that misses the common node as z + b t + a = 0.
The mixed chord criterion puts it on ab = γ. Parity then gives the
line bound without any restriction on the prime divisors above three.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

open GreenMixing.Cycles
variable {x y a b z c u v : ℂ}

def redOn (a b x : ℂ) := f x+b*x+a=0
def blueOn (a b x : ℂ) := k x+b*x+a=0

lemma red_zero (hx : x≠0) : redOn a b x ↔ first γ a b x=0 := by
  unfold redOn first
  rw [←mul_eq_zero_iff_left hx]
  have e : x*(f x+b*x+a)=x^3+b*x^2+a*x+γ := by linear_combination tf hx
  rw [e]

lemma blue_zero (hx : x≠0) : blueOn a b x ↔ second γ a b x=0 := by
  unfold blueOn second
  rw [←mul_eq_zero_iff_left hx]
  have e : x*(k x+b*x+a)=γ*x^3+b*x^2+a*x+1 := by linear_combination tk hx
  rw [e]

lemma from_conic (h : a*b=γ) : -b ≠ 0 :=
  neg_ne_zero.mpr (right_ne_zero_of_mul (show a*b≠0 by rw [h]; exact gn))

lemma red_factors (hx : x≠0) (h : a*b=γ) :
    redOn a b x ↔ x= -b ∨ x^2*(-b)=γ := by
  rw [red_zero hx,← mul_eq_zero_iff_left (from_conic h)]
  have he : -b*first γ a b x = (x- -b)*(x^2*(-b)-γ) := by
    unfold first
    linear_combination -x*h
  rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

lemma blue_factors (hx : x≠0) (h : a*b=γ) :
    blueOn a b x ↔ γ*x= -b ∨ x^2*(-b)=1 := by
  rw [blue_zero hx,← mul_eq_zero_iff_left (from_conic h)]
  have he : -b*second γ a b x = (γ*x- -b)*(x^2*(-b)-1) := by
    unfold second
    linear_combination -x*h
  rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

namespace Scale
variable (D : Scale) {x y z c u v : ℂ}

lemma conic (hx : x ∈ D.H) (hy : y ∈ D.H) (hu : u ∈ D.G) (xy : x≠y)
    (ex : u^3≠1) (px : redOn a b x) (py : redOn a b y) (qu : blueOn a b u) :
    a*b=γ := by
  have p : Mixed D.m γ a b u x y :=
    ⟨D.pos_m,D.even_m,D.gamma_full,D.gamma_top,
      D.eq_m.symm ▸ D.mh.mp (D.gh hu),D.eq_m.symm ▸ D.mh.mp hx,D.eq_m.symm ▸ D.mh.mp hy,
      xy,ex,(red_zero (D.nz hx)).mp px,(red_zero (D.nz hy)).mp py,
      (blue_zero (D.nz (D.gh hu))).mp qu⟩
  exact p.conic gamma_cube (.inr ⟨_,D.small_odd,.inl (D.mg.mp hu)⟩)

lemma reverse_conic (hx : x ∈ D.G) (hy : y ∈ D.G) (hu : u ∈ D.H) (xy : x≠y)
    (ex : u^3≠1) (px : blueOn a b x) (py : blueOn a b y) (qu : redOn a b u) :
    a*b=γ := by
  have change_side (v) (hv : v ∈ D.G) (p : blueOn a b v) :
      first γ⁻¹ (a/γ) (b/γ) v=0 := by
    have e := (blue_zero (D.nz (D.gh hv))).mp p
    unfold second at e
    unfold first
    have hn := gn
    field_simp
    linear_combination e
  have other : second γ⁻¹ (a/γ) (b/γ) u=0 := by
    have e := (red_zero (D.nz hu)).mp qu
    unfold first at e
    unfold second
    have hn := gn
    field_simp
    linear_combination e
  have p : Mixed D.m γ⁻¹ (a/γ) (b/γ) u x y :=
    ⟨D.pos_m,D.even_m,by rw [inv_pow,D.gamma_full,inv_one],
      by rw [inv_pow,Ne,inv_eq_one]; exact D.gamma_top,
      D.eq_m.symm ▸ D.mh.mp hu,D.eq_m.symm ▸ D.mh.mp (D.gh hx),
      D.eq_m.symm ▸ D.mh.mp (D.gh hy),xy,ex,change_side x hx px,change_side y hy py,other⟩
  have h := p.conic (by rw [inv_pow,gamma_cube]; simp)
    (.inr ⟨_,D.small_odd,.inr ⟨D.mg.mp hx,D.mg.mp hy⟩⟩)
  have hn := gn
  field_simp at h
  exact h

lemma blue_unique (h : a*b=γ) (hx : x ∈ D.G) (hy : y ∈ D.G)
    (px : blueOn a b x) (py : blueOn a b y) : x=y := by
  have one (u : ℂ) (hu : u ∈ D.G) (eq : γ*u= -b) : (-b)^D.g= -1 := by
    rw [← eq,mul_pow,D.gamma_order,D.mg.mp hu,mul_one]
  have two (u : ℂ) (hu : u ∈ D.G) (eq : u^2*(-b)=1) : (-b)^D.g=1 := by
    have e := congrArg (·^D.g) eq
    rw [mul_pow,←pow_mul,mul_comm 2 D.g,pow_mul,D.mg.mp hu,one_pow,one_mul,one_pow] at e
    exact e
  rcases (blue_factors (D.nz (D.gh hx)) h).mp px with r|r <;>
    rcases (blue_factors (D.nz (D.gh hy)) h).mp py with s|s
  · exact mul_left_cancel₀ gn (r.trans s.symm)
  · have := (one _ hx r).symm.trans (two _ hy s)
    norm_num at this
  · have := (one _ hy s).symm.trans (two _ hx r)
    norm_num at this
  have e := mul_right_cancel₀ (from_conic h) (r.trans s.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with l|l
  · exact l
  have t := D.mg.mp hx
  rw [l,D.small_odd.neg_pow,D.mg.mp hy] at t
  norm_num at t

lemma no_white (h : a*b=γ) (hy : y ∈ D.G) (py : blueOn a b y) (hc : c ∈ axes)
    (wc : 0+b*c+a=0) : False := by
  have fixed : ((-b)^2)^D.g=1 := by
    rw [←pow_mul,mul_comm,pow_mul]
    rcases (blue_factors (D.nz (D.gh hy)) h).mp py with e|e
    · rw [← e,mul_pow,D.gamma_order,D.mg.mp hy]
      norm_num
    have t := congrArg (·^D.g) e
    rw [mul_pow,←pow_mul,mul_comm 2 D.g,pow_mul,D.mg.mp hy,one_pow,one_mul,one_pow] at t
    rw [t,one_pow]
  have e : (-b)^2*c= -γ := by linear_combination b*wc - h
  have t := congrArg (·^D.g) e
  have pow : c^D.g= -1 := by rw [g,pow_mul,axis_pow hc,D.odd.neg_pow,one_pow]
  rw [mul_pow,fixed,pow,D.small_odd.neg_pow,D.gamma_order] at t
  norm_num at t

end Scale
end OrchardFour
end
