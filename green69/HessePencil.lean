import Mathlib

/-!
# Scalar identities for the reflection of a Hesse cubic

These are the polynomial steps in the expansion at a flex. The reduction
to this expansion uses algebraic geometry and real analysis outside Lean.
-/

namespace GreenMixing.Hesse

noncomputable def correction (x : ℝ) := 12/35*x-x^7/7+4/5*x^5-x^3

lemma reduce (x c : ℝ) (hx : x^3=x+c) :
    35*x*correction x = -5*c^2*x^2 + 6*c*x + 18*c^2 := by
  unfold correction
  linear_combination (-5*x^5+23*x^3-5*c*x^2-12*x+18*c)*hx

lemma correction_sum (x y z c : ℝ) (hx : x^3=x+c) (hy : y^3=y+c) (hz : z^3=z+c)
    (a : x+y+z=0) (b : x^2+y^2+z^2=2) :
    35*(x*correction x+y*correction y+z*correction z) = 44*c^2 := by
  linear_combination reduce x c hx + reduce y c hy + reduce z c hz + 6*c*a - 5*c^2*b

/-- Compatibility at the next order forces a fixed flex. -/
theorem fixed_flex (x y z : ℝ) (a : x+y+z=0) (b : x^2+y^2+z^2=2)
    (e : x*correction x+y*correction y+z*correction z=(x*y*z)^2) :
    x=0 ∨ y=0 ∨ z=0 := by
  have t : x*y+y*z+z*x = -1 := by
    linear_combination ((x+y+z)*a-b)/2
  have hx : x^3=x+x*y*z := by linear_combination x^2*a - x*t
  have hy : y^3=y+x*y*z := by linear_combination y^2*a - y*t
  have hz : z^3=z+x*y*z := by linear_combination z^2*a - z*t
  have h := correction_sum x y z _ hx hy hz a b
  have hh : x*y*z=0 := by nlinarith
  simpa only [mul_eq_zero,or_assoc] using hh

/-- The nonzero terms of the integrand in the local angle calculation.
s and d have weight one. -/
lemma angle_term (s d : ℝ) :
    ((s^3-d^2*s)/6)^2 - d^2/3*s*((s^3-d^2*s)/6)
      = (s^6-4*d^2*s^4+3*d^4*s^2)/36 := by ring

/-- The two translates of a common point, joined to [0:1:1]. -/
theorem flex_line (X Y Z u : ℂ) (ne : u^2 ≠ u)
    (h : X*(u^2*Y-u*Z) - X*(u*Y-u^2*Z) = 0) : X=0 ∨ Y+Z=0 := by
  have t : (u^2-u)*(X*(Y+Z))=0 := by linear_combination h
  exact mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne))

end GreenMixing.Hesse
