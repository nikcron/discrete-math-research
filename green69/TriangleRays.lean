import RayEquation

/-!
# Off-conic chords coming from triangles

Either the chord contains two common points or its three ratios
are prescribed, up to the choice of a primitive cube root.
-/

open scoped ComplexConjugate
noncomputable section
namespace GreenMixing.Cycles

variable {m : ℕ} {a b c d t g u x y z : ℂ}

def Prescribed (g u x y z : ℂ) : Prop :=
  ∃ w : ℂ, Third w ∧ x= -g*w ∧ y*g=1 ∧ z= -w ∧ u^3= -g*w

def Simple (g u x y z : ℂ) :=
  ((x*u)^3=1 ∧ (y*u)^3=1 ∧ x≠y ∧ g^3*u^3= -1) ∨ Prescribed g u x y z ∨ Prescribed g u y x z

lemma triangle_root (hm : 0 < m) (ha : a^m=1) (hb : b^m=1) (hc : c^m=1)
    (e : a+b+c=0) :
    ∃ w : ℂ, Third w ∧ b=a*w ∧ c=a*w^2 := by
  have E := congrArg (conj : ℂ → ℂ) e
  rw [map_add,map_add,map_zero,inv_conj hm ha,inv_conj hm hb,inv_conj hm hc] at E
  have na := nz hm ha
  have nb := nz hm hb
  have nc := nz hm hc
  field_simp at E
  let w := b/a
  have h : b=a*w := (mul_div_cancel₀ _ na).symm
  have q : w^2+w+1=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 na)
    linear_combination (a+b)*e - E - (a+b+a*w)*h
  have root : Third w := ⟨by linear_combination (w-1)*q,by
    intro i; rw [i] at q; norm_num at q⟩
  exact ⟨w,root,h,by linear_combination e - h - a*q⟩

lemma trace_zero (nd : d ≠ 0) (e : tr d=0) : d^2= -1 := by
  unfold tr at e
  field_simp at e
  linear_combination e

namespace Coordinates
variable (p : Coordinates g u x y z a b c d)
include p

lemma swap : Coordinates g u y x z a c b d :=
  ⟨by linear_combination p.prod,by linear_combination p.gamma,
    p.two,p.one,by linear_combination p.three⟩

lemma through (hm : 0 < m) (ha : a^m=1) (hb : b^m=1) (hc : c^m=1)
    (hd : d^m=1) (e : tr d=0) (k : a+b+c=0) :
    (x*u)^3=1 := by
  have nc := nz hm hc
  have nd := nz hm hd
  have d2 := trace_zero nd e
  obtain ⟨w,hw,hb',hc'⟩ := triangle_root hm ha hb hc k
  have eq : a*b*c=a^3 := by
    rw [hb',hc']
    linear_combination a^3*hw.cube
  have pc : c^3=a^3 := by rw [hc',mul_pow,← pow_mul,mul_comm 2,pow_mul,hw.cube,one_pow,mul_one]
  rw [mul_pow,← p.prod]
  apply mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero nc nd))
  calc
    _ = (x*c*d)^3*(a*b*c*d) := by ring
    _ = 1*(c*d)^3 := by
      rw [p.one,eq,mul_pow,pc]
      linear_combination -a^3*d*d2

lemma one_inverse (hm : 0 < m) (ha : a^m=1) (hb : b^m=1) (hc : c^m=1)
    (hd : d^m=1) (e : tr d=0) (k : a+b+c⁻¹=0) :
    Prescribed g u x y z := by
  have nc := nz hm hc
  have nd := nz hm hd
  have d2 := trace_zero nd e
  obtain ⟨w,hw,bw,cw⟩ := triangle_root hm ha hb (show (c⁻¹)^m=1 by
    rw [inv_pow,hc,inv_one]) k
  have pair : b*c=w^2 := by
    apply mul_right_cancel₀ hw.nonzero
    linear_combination c*w*bw - c*cw + inv_mul_cancel₀ nc - hw.cube
  have bind : g*d=b := by
    have r := p.gamma
    rw [pair] at r
    linear_combination w*r - bw - (g*d)*hw.cube
  refine ⟨w,hw,?_,?_,?_,?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero nc nd)
    linear_combination p.one + c*w*bind + w*pair + hw.cube
  · linear_combination -p.two - (y*d)*bind + (y*g)*d2
  · apply mul_right_cancel₀ (mul_ne_zero (nz hm hb) nc)
    linear_combination p.three + w*pair + hw.cube
  · have h := p.prod
    rw [mul_assoc a b c,pair] at h
    linear_combination -h + g*w*d2 - w^2*d*p.gamma
      + g*d^2*w^2*pair + g*d^2*w*hw.cube

lemma through_parameter (hm : 0 < m) (ha : a^m=1) (hb : b^m=1)
    (hc : c^m=1) (hd : d^m=1) (e : tr d=0) (k : a+b+c=0) :
    g^3*u^3= -1 := by
  have nd := nz hm hd
  have d2 := trace_zero nd e
  obtain ⟨w,hw,hb',hc'⟩ := triangle_root hm ha hb hc k
  have eq : a*b*c=a^3 := by
    rw [hb',hc']
    linear_combination a^3*hw.cube
  have p6 : u^3*u^3= -(a^2)^3 := by
    rw [← p.prod,eq,← sq,mul_pow,d2]
    ring
  have gs : g*u^3=a^2 := by
    rw [← p.prod]
    linear_combination a*p.gamma
  have nu : u^3≠0 := by
    rw [← p.prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (nz hm ha) (nz hm hb)) (nz hm hc)) nd
  apply mul_right_cancel₀ (mul_ne_zero nu nu)
  rw [show g^3*u^3*(u^3*u^3)=(g*u^3)^3 by ring,gs,p6]
  ring

lemma through_distinct (hm : 0 < m) (ha : a^m=1) (hb : b^m=1)
    (hc : c^m=1) (k : a+b+c=0) : x≠y := by
  obtain ⟨w,hw,hb',hc'⟩ := triangle_root hm ha hb hc k
  intro l
  have n : x*d≠0 := by
    intro z
    have q := p.one
    rw [mul_right_comm,z,zero_mul] at q
    norm_num at q
  have eq : b=c := by
    apply mul_left_cancel₀ n
    linear_combination p.two - p.one + b*d*l
  apply hw.diff
  apply mul_left_cancel₀ (nz hm ha)
  rw [← hb',← hc',eq]

theorem triangles (h : Data m a b c d) (k : Triangle a b c d) :
    Simple g u x y z := by
  have pos : 0 < 3*m := by have := h.pos; omega
  obtain ⟨ed,t|t|t⟩ := k
  · exact .inl ⟨p.through pos h.ha h.hb h.hc h.hd ed t,
      p.swap.through pos h.ha h.hc h.hb h.hd ed (by linear_combination t),
      p.through_distinct pos h.ha h.hb h.hc t,
      p.through_parameter pos h.ha h.hb h.hc h.hd ed t⟩
  · exact .inr (.inl (p.one_inverse pos h.ha h.hb h.hc h.hd ed t))
  · exact .inr (.inr (p.swap.one_inverse pos h.ha h.hc h.hb h.hd ed
      (by linear_combination t)))

end Coordinates
end GreenMixing.Cycles
end
