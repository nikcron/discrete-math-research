import TriangleRays

/-!
# Off-conic chords coming from pentagons

Removing the common phase leaves the five fifth roots. The chord
coefficients are forced, including the cube of the opposite parameter.
-/

noncomputable section
namespace GreenMixing.Cycles

variable {m : ℕ} {a b c d t g u x y z s A B C E : ℂ}

structure Regular (A B C E : ℂ) : Prop where
  prod : A*B*C=1
  unit : E≠0
  five : Five A B C E E⁻¹

namespace Five

lemma scale {e : ℂ} (f : Five a b c d e) (h : s^2=1) :
    Five (s*a) (s*b) (s*c) (s*d) (s*e) := by
  intro q
  have eq (v : ℂ) : q-s*v=s*(s*q-v) := by linear_combination -q*h
  rw [eq,eq,eq,eq,eq]
  calc
    _ = s^5*((s*q-a)*(s*q-b)*(s*q-c)*(s*q-d)*(s*q-e)) := by ring
    _ = _ := by
      rw [f (s*q),mul_pow,mul_sub,← mul_assoc,← pow_add,show 5+5=2*5 from rfl,pow_mul,h]
      ring

lemma standard (f : Five a b c d d⁻¹) (nd : d≠0) :
    ∃ s A B C E : ℂ, s^2=1 ∧ Regular A B C E ∧
      a=s*A ∧ b=s*B ∧ c=s*C ∧ d=s*E := by
  let s := a*b*c
  obtain ⟨_,_,_,p,r⟩ := f.values
  have u : a*b*c*d*d⁻¹=s := by rw [mul_assoc,mul_inv_cancel₀ nd,mul_one]
  rw [u] at p r
  have h : s^2=1 := by
    calc
      _ = d^5*(d⁻¹)^5 := by rw [p,r,sq]
      _ = 1 := by rw [← mul_pow,mul_inv_cancel₀ nd,one_pow]
  have ns : s≠0 := nz (by decide : 0<2) h
  refine ⟨s,s*a,s*b,s*c,s*d,h,⟨?_,mul_ne_zero ns nd,?_⟩,?_,?_,?_,?_⟩
  · rw [show s*a*(s*b)*(s*c)=s^3*(a*b*c) by ring]
    change s^3*s=1
    rw [← pow_succ,show 3+1=2*2 from rfl,pow_mul,h,one_pow]
  · have eq : (s*d)⁻¹=s*d⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      rw [show s*d*(s*d⁻¹)=s^2*(d*d⁻¹) by ring,h,mul_inv_cancel₀ nd,one_mul]
    rw [eq]
    exact f.scale h
  all_goals rw [← mul_assoc,← sq,h,one_mul]
end Five

/-- All the parameters in this predicate are algebraic numbers of
small order, apart from the choice of a cube root for u. -/
def Exceptional (g u x y z : ℂ) : Prop :=
  ∃ t A B C E : ℂ, Third t ∧ Regular A B C E ∧ u^3= -E ∧
    g*t*E= -A^2 ∧ x*t*C*E=1 ∧ y*t*B*E=1 ∧ z= -t*A

namespace Coordinates
variable (p : Coordinates g u x y z a b c d)
include p

theorem regular (nd : d≠0) (ht : Third t)
    (f : Five (a/t) (b/t) (c/t) (-d) (-d⁻¹)) :
    Exceptional g u x y z := by
  rw [← inv_neg] at f
  obtain ⟨s,A,B,C,E,h,q,ha,hb,hc,hd⟩ := f.standard (neg_ne_zero.mpr nd)
  rw [div_eq_iff ht.nonzero] at ha hb hc
  rw [neg_eq_iff_eq_neg] at hd
  refine ⟨t,A,B,C,E,ht,q,?_,?_,?_,?_,?_⟩
  · rw [← p.prod,ha,hb,hc,hd]
    calc
      _ = -(s^2)^2*(A*B*C)*t^3*E := by ring
      _ = _ := by rw [h,q.prod,ht.cube]; ring
  · apply mul_left_cancel₀ (mul_ne_zero (nz (by decide : 0<2) h) ht.nonzero)
    have k := p.gamma
    rw [ha,hb,hc,hd] at k
    linear_combination -A*k - g*s*t^2*E*q.prod - g*s*t^2*E*(A*B*C)*h
  · have k := p.one
    rw [hc,hd] at k
    linear_combination -k - x*t*C*E*h
  · have k := p.two
    rw [hb,hd] at k
    linear_combination -k - y*t*B*E*h
  · apply mul_right_cancel₀ (mul_ne_zero (left_ne_zero_of_mul_eq_one
      (show B*(A*C)=1 by linear_combination q.prod)) (right_ne_zero_of_mul_eq_one q.prod))
    apply mul_right_cancel₀ (pow_ne_zero 2 ht.nonzero)
    have k := p.three
    rw [hb,hc] at k
    linear_combination k - z*t^2*B*C*h + t^3*q.prod + ht.cube

end Coordinates
namespace Regular
variable (h : Regular A B C E)
include h

lemma values : A^5=1 ∧ B^5=1 ∧ C^5=1 ∧ E^5=1 := by
  obtain ⟨a,b,c,e,_⟩ := h.five.values
  have p : A*B*C*E*E⁻¹=1 := by rw [h.prod,one_mul,mul_inv_cancel₀ h.unit]
  rw [p] at a b c e
  exact ⟨a,b,c,e⟩

lemma distinct : B≠C :=
  h.five.rotation.first (nz (by decide : 0<5) h.values.2.1)

lemma nontrivial : E≠1 := by
  intro e
  apply h.five.rotation.rotation.rotation.first h.unit
  rw [e,inv_one]

lemma determined (r : Regular A b c E) : B=b ∨ B=c := by
  have nb := nz (by decide : 0<5) h.values.2.1
  have ba : B ≠ A := (show Five B A C E E⁻¹ from by
    intro x; linear_combination h.five x).first nb
  have be : B ≠ E := (show Five B E A C E⁻¹ from by
    intro x; linear_combination h.five x).first nb
  have bi : B ≠ E⁻¹ := (show Five B E⁻¹ A C E from by
    intro x; linear_combination h.five x).first nb
  have k := r.five B
  rw [h.values.2.1,r.prod,one_mul,mul_inv_cancel₀ h.unit,sub_self] at k
  simpa only [mul_eq_zero,sub_eq_zero,ba,be,bi,false_or,or_false] using k

end Regular

theorem Coordinates.shape (p : Coordinates g u x y z a b c d)
    (h : Data m a b c d) (k : Shape m a b c d) :
    Simple g u x y z ∨ Exceptional g u x y z := by
  rcases k with l|⟨_,t,ht,_,f⟩
  · exact .inl (p.triangles h l)
  · exact .inr (p.regular (nz (by have := h.pos; omega) h.hd) ht f)

/-- Every off-conic ray is a triangle case or a pentagon case,
up to cyclic order of the three roots on the first cubic. -/
theorem Ray.classify (q : Ray m g u x y z) :
    (Simple g u x y z ∨ Exceptional g u x y z) ∨
    (Simple g u y z x ∨ Exceptional g u y z x) ∨
    (Simple g u z x y ∨ Exceptional g u z x y) := by
  obtain ⟨a,b,c,d,p,h⟩ := q.convert
  rcases h.classify with r|r|r
  · exact .inl (p.shape h r)
  · exact .inr (.inl (p.rot.shape h.rot r))
  · exact .inr (.inr (p.rot.rot.shape h.rot.rot r))

end GreenMixing.Cycles
end
