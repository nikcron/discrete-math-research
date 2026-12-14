import Mathlib

/-!
# Centers and a moving conic when the tangent pairs differ

The entries A,B,C,D,L,K are those of a projective equivalence
fixing the common node. A smooth projection graph has parameter
shift u and center parameter s. The hypotheses here are coefficient
identities of that graph and of the prescribed moving line.
-/

namespace GreenMixing.Nodal

noncomputable section

variable {A B C D s t u v f w : ℂ}

def Smooth (A B C D L s u : ℂ) : Prop :=
  u=D-s*B ∧ u*(A*s-C)=s ∧ L*s=u^2-A+s^2*C

/-- Two distinct smooth centers would force two quadratics in the
center parameter to have the same pair of roots. -/
theorem one_smooth (h : B*C=1)
    (na : A ≠ 0) (nd : D ≠ 0)
    (e : Smooth A B C D (-D*B) s u) (k : Smooth A B C D (-D*B) t v) :
    s=t := by
  obtain ⟨rfl,z,a⟩ := e
  obtain ⟨rfl,y,b⟩ := k
  by_contra hn
  have p : B*(s+t)=D := by
    apply mul_left_cancel₀ (mul_ne_zero na (sub_ne_zero.mpr hn))
    linear_combination y - z + (s-t)*h
  have q : (B^2+C)*(s+t)=D*B := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination b - a
  have : C*D=0 := by linear_combination B*q - (B^2+C)*p
  exact nd ((mul_eq_zero.mp this).resolve_left (by rintro rfl; simp at h))

lemma center_ratio {L : ℂ} (e : Smooth A B C D L s u)
    (rank : (A-1)*(D-1) = B*C) (ne : u≠1) : A*u=D := by
  obtain ⟨hu,he,_⟩ := e
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination (A*u-1)*hu - B*he + u*rank

/-- With two maps of the same sign the two shift formulae disagree. -/
theorem clear_of_pair {L L' : ℂ} (na : A ≠ 0) (nu : u ≠ 0)
    (e : Smooth A B C D L s u) (rank : (A-1)*(D-1)=B*C) (ne : u≠1)
    (k : Smooth (A*w) (B*w^2) (C*w) (D*w^2) L' s v)
    (rank' : (A*w-1)*(D*w^2-1)=B*w^2*(C*w)) (ne' : v≠1)
    (hw : w^3=1) (nw : w≠1) (he : u=w*v) : False := by
  have eq := center_ratio e rank ne
  have eq' := center_ratio k rank' ne'
  have nd : D ≠ 0 := eq ▸ mul_ne_zero na nu
  have w2 : w^2=1 := by
    apply mul_left_cancel₀ nd
    linear_combination eq - eq' - A*he
  apply nw
  linear_combination hw - w*w2

/-- For an exterior map, f is the ratio of the first to the second
column of the rank-one difference from the identity. -/
structure Exterior (A B C D f : ℂ) : Prop where
  na : A ≠ 0
  nb : B ≠ 0
  nd : D ≠ 0
  left : B*f=A-1
  right : (D-1)*f=C
  bottom : A*C*f= -D*B
  real : star A = D

namespace Exterior

variable (m : Exterior A B C D f)
include m

lemma rank : (A-1)*(D-1)=B*C := by
  linear_combination B*m.right - (D-1)*m.left

lemma scalar (hu : A*u=D) : f^3*(D-1)= -(A-1)*u := by
  have hc : f*C= -u*B := by
    apply mul_left_cancel₀ m.na
    linear_combination m.bottom + B*hu
  linear_combination f^2*m.right + f*hc - u*m.left

lemma unit_equation (same : B*C=1) : D*(A-1)=A := by
  linear_combination m.rank + same

/-- Two opposite exterior graphs in the presence of the moving
family would force f to be a cube root of unity. -/
theorem clear_of_reverse (same : B*C=1) (hw : w^3=1)
    (rev : (B*w+1)*f=A*w) : False := by
  have eq : f=w := by linear_combination rev - w*m.left
  have g : f^3=1 := by rw [eq,hw]
  have scalar := m.scalar (show A*(D/A)=D from mul_div_cancel₀ _ m.na)
  have he : (A-1)*(D/A)=1 := by
    rw [← mul_div_assoc,mul_comm (A-1),m.unit_equation same,div_self m.na]
  apply m.nd
  linear_combination scalar - he - (D-1)*g

lemma cubic (e : Smooth A B C D (-D*B) s u) (ne : u≠1) :
    (A-1)*u^3-(A^2-A+1)*u^2+A=0 := by
  have r := center_ratio e m.rank ne
  have hs : s=f*u := by
    apply mul_left_cancel₀ m.nb
    linear_combination e.1 - r - u*m.left
  obtain ⟨_,_,a⟩ := e
  rw [hs] at a
  linear_combination a + u^2*m.scalar r - u^2*f^2*m.right
    - B*f*u*r + A*u^2*m.left

lemma direct (same : B*C=1) (e : Smooth A B C D (-D*B) s u) (ne : u≠1) : False := by
  have a : u*(A-1)=1 := by
    apply mul_left_cancel₀ m.na
    linear_combination (A-1)*center_ratio e m.rank ne + m.unit_equation same
  have eq : A*(A-1)*(A-2)=0 := by
    linear_combination (A-1)^2 * m.cubic e ne -
      ((u*(A-1))^2+u*(A-1)+1-(A^2-A+1)*(u*(A-1)+1))*a
  have b : A ≠ 1 := by intro hl; rw [hl] at a; norm_num at a
  have c := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero m.na (sub_ne_zero.mpr b))
  apply ne
  linear_combination a - u*c

lemma swapped (opp : A*D=1) (e : Smooth A B C D (-D*B) s u) (ne : u≠1) : False := by
  have r := center_ratio e m.rank ne
  have a : A^2*u=1 := by linear_combination A*r + opp
  have eq : (A-1)*(A^6+A^5+A^4+A^2+1)=0 := by
    linear_combination A^6 * m.cubic e ne -
      ((A-1)*((A^2*u)^2+A^2*u+1)-(A^2-A+1)*A^2*(A^2*u+1))*a
  have b : A ≠ 1 := by intro hl; rw [hl] at a; exact ne (by simpa using a)
  have c := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr b)
  have g := congrArg (star : ℂ → ℂ) c
  simp only [star_add,star_pow,m.real,star_one,star_zero] at g
  have h : 1 + A + A^2 + A^4 + A^6=0 := by
    have d : D=A⁻¹ := eq_inv_of_mul_eq_one_right opp
    rw [d] at g
    have z := m.na
    field_simp at g
    linear_combination g
  have k : A^4=1 := by
    apply mul_left_cancel₀ m.na
    linear_combination c - h
  have e2 : A^2 ≠ 1 := by intro hi; rw [hi,one_mul] at a; exact ne a
  have f2 := (mul_eq_zero.mp (show (A^2-1)*(A^2+1)=0 by
    linear_combination k)).resolve_left (sub_ne_zero.mpr e2)
  apply m.na
  linear_combination c - (A^2+A+1)*k - 2*f2

theorem clear_of_smooth (motion : B*C=1 ∨ A*D=1)
    (e : Smooth A B C D (-D*B) s u) (ne : u≠1) : False :=
  motion.elim (fun h => m.direct h e ne) (fun h => m.swapped h e ne)

end Exterior
end
end GreenMixing.Nodal
