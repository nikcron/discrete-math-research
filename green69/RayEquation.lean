import EightTerms

/-!
# The equation of a mixed chord on a pair of nodal cubics

Use the normalized cubics [t : t² : t³ + g] and [t : t² : g t³ + 1].
The roots on the first cubic are xu, yu, zu, counted with
multiplicity. The opposite point has parameter u. The character
condition on g expresses the absence of flexes in the chosen group.
-/

noncomputable section
namespace GreenMixing.Cycles

variable {m : ℕ} {x y z g u r a b c d : ℂ}

/-- All parameters are roots of unity of order dividing 3m. -/
structure Ray (m : ℕ) (g u x y z : ℂ) : Prop where
  pos : 0 < m
  hg : g^(3*m)=1
  top : g^m≠1
  hu : u^(3*m)=1
  hx : x^(3*m)=1
  hy : y^(3*m)=1
  hz : z^(3*m)=1
  off : u^3≠1
  prod : -(x*y*z)*u^3=g
  eq : g-x-y-z+y*z+x*z+x*y-x*y*z/g=0
  nx : x≠1
  ny : y≠1
  nz : z≠1
  ox : y+z≠0
  oy : z+x≠0
  oz : x+y≠0

/-- Conversion between a normalized chord and four reciprocal pairs. -/
structure Coordinates (g u x y z a b c d : ℂ) : Prop where
  prod : a*b*c*d=u^3
  gamma : g*(b*c*d)=a
  one : x*c*d= -1
  two : y*b*d= -1
  three : z*b*c= -1

namespace Coordinates

lemma rot (q : Coordinates g u x y z a b c d) : Coordinates g u y z x a c d b :=
  ⟨by linear_combination q.prod,by linear_combination q.gamma,
    by linear_combination q.two,by linear_combination q.three,by linear_combination q.one⟩

end Coordinates

namespace Ray

variable (q : Ray m g u x y z)
include q

lemma rot : Ray m g u y z x := by
  refine ⟨q.pos,q.hg,q.top,q.hu,q.hy,q.hz,q.hx,q.off,
    by linear_combination q.prod,?_,q.ny,q.nz,q.nx,q.oy,q.oz,q.ox⟩
  linear_combination q.eq

lemma npos : 0 < 3*m := by have := q.pos; omega
lemma gx : g≠0 := Cycles.nz q.npos q.hg
lemma ux : u≠0 := Cycles.nz q.npos q.hu
lemma xx : x≠0 := Cycles.nz q.npos q.hx

lemma separate (hr : r^2= -(x*y*z)) : Separate (g/r) (-x/r) := by
  have nr : r ≠ 0 := by
    intro e
    simp [e,q.xx,q.rot.xx,q.rot.rot.xx] at hr
  have ng := q.gx
  have h := q.eq
  field_simp at h
  have e : (x-1)*(y+z) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr q.nx) q.ox
  have h' : (g-x)*(g+y*z)= -g*((x-1)*(y+z)) := by linear_combination h
  have ne := h' ▸ (mul_ne_zero (neg_ne_zero.mpr ng) e)
  constructor
  · intro l
    apply ne
    field_simp at l
    linear_combination (g+y*z)*l
  · intro l
    have nx := q.xx
    apply ne
    apply mul_left_cancel₀ nx
    field_simp at l
    linear_combination (g-x)*(l+hr)

lemma coordinates (hr : r^2= -(x*y*z)) :
    Coordinates g u x y z (g/r) (-x/r) (-y/r) (-z/r) := by
  have nr : r ≠ 0 := by
    intro e
    simp [e,q.xx,q.rot.xx,q.rot.rot.xx] at hr
  constructor
  · field_simp
    linear_combination (x*y*z)*q.prod - u^3*(r^2-x*y*z)*hr
  · field_simp
    linear_combination -g*hr
  all_goals field_simp; linear_combination hr

lemma reciprocal (hr : r^2= -(x*y*z)) :
    Data (2*m) (g/r) (-x/r) (-y/r) (-z/r) := by
  have rel : r^2*u^3=g := by linear_combination q.prod + u^3*hr
  have nr : r ≠ 0 := by
    intro e
    simp [e,q.xx,q.rot.xx,q.rot.rot.xx] at hr
  have nr' : r^(3*(2*m))=1 := by
    rw [show 3*(2*m)=2*(3*m) by omega,pow_mul,
      show r^2=g/u^3 from (eq_div_iff (pow_ne_zero 3 q.ux)).mpr rel,div_pow,
      q.hg,← pow_mul,mul_comm 3,pow_mul,q.hu,one_pow,div_one]
  have neg (t : ℂ) (ht : t^(3*m)=1) : (-t/r)^(3*(2*m))=1 := by
    rw [div_pow,nr',div_one,(by exact ⟨3*m,by omega⟩ : Even (3*(2*m))).neg_pow,
      show 3*(2*m)=3*m*2 by omega,pow_mul,ht,one_pow]
  have h := q.coordinates hr
  have first : (g/r)^(2*m)=g^m := by
    have gl : (g/r)^2=g*u^3 := by
      field_simp
      linear_combination -g*rel
    rw [pow_mul,gl,mul_pow,← pow_mul,q.hu,mul_one]
  refine ⟨by have := q.pos; omega,even_two_mul _,?_,neg _ q.hx,neg _ q.hy,neg _ q.hz,
    by rw [first]; exact q.top,?_,q.separate hr,
    q.rot.separate (by linear_combination hr),q.rot.rot.separate (by linear_combination hr),?_⟩
  · rw [mul_comm 3,pow_mul,first,← pow_mul,mul_comm m 3,q.hg]
  · rw [← mul_pow,← mul_pow,← mul_pow,h.prod,← pow_mul,show 3*(2*m)=3*m*2 by omega,
      pow_mul,q.hu,one_pow]
  · have na := q.gx
    have nx := q.xx
    have ny := q.rot.xx
    have nz' := q.rot.rot.xx
    have h' := q.eq
    field_simp at h'
    unfold tr
    field_simp
    linear_combination x*y*z*h' + (x*y*z-g*(x*y+x*z+y*z))*hr

lemma convert :
    ∃ a b c d : ℂ, Coordinates g u x y z a b c d ∧ Data (2*m) a b c d := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(x*y*z)) (by decide : 0 < 2)
  exact ⟨_,_,_,_,q.coordinates hr,q.reciprocal hr⟩

end Ray
end GreenMixing.Cycles
end
