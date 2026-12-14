import Mathlib

/-!
# A rational pair of smooth cubics for the exceptional fractions

The integer table checks the nine common points, including all tangencies.
The polynomial identities verify the projectivities and their four centers.
The torsion and finiteness arguments for the larger groups are on paper.
-/

namespace GreenMixing.Nine

def cubic {K : Type*} [CommRing K] (x y z : K) :=
  9*x^3 + 2*y^3 - 3*x*y^2 - 9*x*z^2 - 18*y*z^2

def points : Fin 9 → ℤ × ℤ :=
  ![(0,0),(1,0),(2,3),(0,3),(-2,3),(2,-3),(0,-3),(-2,-3),(-1,0)]

def joins (p q r : ℤ × ℤ) :=
  (q.1-p.1)*(r.2-p.2) = (q.2-p.2)*(r.1-p.1)

def tangent (p q : ℤ × ℤ) :=
  (27*p.1^2-3*p.2^2-9)*(q.1-p.1)+(6*p.2^2-6*p.1*p.2-18)*(q.2-p.2) = 0

def flex (p : ℤ × ℤ) :=
  let u := 27*p.1^2-3*p.2^2-9
  let v := 6*p.2^2-6*p.1*p.2-18
  (u ≠ 0 ∨ v ≠ 0) ∧ 27*p.1*v^2+6*p.2*u*v+(6*p.2-3*p.1)*u^2=0

def incidence (p q r : ℤ × ℤ) : Prop :=
  if p=q then if p=r then flex p else tangent p r
  else if p=r then tangent p q
  else if q=r then tangent q p
  else joins p q r

instance (p q r : ℤ × ℤ) : Decidable (incidence p q r) := by
  unfold incidence tangent joins flex
  split_ifs <;> infer_instance

theorem point_table :
    (∀ i, cubic (points i).1 (points i).2 1 = 0 ∧
      cubic (-(points i).1) (points i).2 1 = 0) ∧
    (∀ i j, points i = points j → i=j) ∧
    (∀ i j k, incidence (points i) (points j) (points k) ↔ (i.val+j.val+k.val)%9=0) := by
  decide +kernel

theorem intersection {K : Type*} [Field K] [CharZero K] (x y z : K)
    (a : cubic x y z = 0) (b : cubic (-x) y z = 0) :
    (y=0 ∧ (x=0 ∨ x=z ∨ x= -z)) ∨
    ((y=3*z ∨ y= -(3*z)) ∧ (x=0 ∨ x=2*z ∨ x= -(2*z))) := by
  unfold cubic at a b
  have s : y*((y-3*z)*(y+3*z))=0 := by linear_combination (a+b)/4
  have t : x*(3*x^2-y^2-3*z^2) = 0 := by linear_combination (a-b)/6
  rcases mul_eq_zero.mp s with h|h
  · have u : x*((x-z)*(x+z))=0 := by rw [h] at t; linear_combination t/3
    exact .inl ⟨h,by simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] using u⟩
  · have u : x*((x-2*z)*(x+2*z))=0 := by linear_combination (t+x*h)/3
    exact .inr ⟨by simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] using h,
      by simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] using u⟩

theorem rotation {K : Type*} [CommRing K] (x y z : K) :
    cubic (2*x) (-y-3*z) (y-z) = 8*cubic x y z := by unfold cubic; ring

/-- Each row gives the image on the second cubic. In each row the
difference from the original point (doubled in the last two rows)
is a multiple of the corresponding center. -/
theorem centers {K : Type*} [CommRing K] (x y z : K) :
    cubic (-(-x)) y z = cubic x y z ∧
    cubic (-x) (-y) z = -cubic x y z ∧
    cubic (-2*x) (y+3*z) (y-z) = -8*cubic x y z ∧
    cubic (-2*x) (y-3*z) (-y-z) = -8*cubic x y z ∧
    (y+3*z)-2*y = -((y-z)-2*z) ∧
    (y-3*z)-2*y = (-y-z)-2*z := by
  unfold cubic
  constructor
  · ring
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩


/-- The three partial derivatives vanish simultaneously only at the
zero vector, also over the algebraic closure. -/
theorem smooth {K : Type*} [Field K] [CharZero K] (x y z : K)
    (u : 27*x^2-3*y^2-9*z^2=0) (v : 6*y^2-6*x*y-18*z^2=0)
    (w : -18*x*z-36*y*z=0) : x=0 ∧ y=0 ∧ z=0 := by
  have t : (x+2*y)*z=0 := by linear_combination -w/18
  rcases mul_eq_zero.mp t with h|rfl
  · have g : y^2=0 := by
      linear_combination (2*u-v-(54*x-102*y)*h)/192
    have e : y=0 := sq_eq_zero_iff.mp g
    subst y
    have a : x=0 := by simpa using h
    exact ⟨a,rfl,sq_eq_zero_iff.mp (by linear_combination -v/18)⟩
  · have k : y*(y-x)=0 := by linear_combination v/6
    rcases mul_eq_zero.mp k with rfl|e
    · exact ⟨sq_eq_zero_iff.mp (by linear_combination u/27),rfl,rfl⟩
    · obtain rfl := sub_eq_zero.mp e
      have a : y=0 := sq_eq_zero_iff.mp (by linear_combination u/24)
      exact ⟨a,a,rfl⟩

end GreenMixing.Nine
