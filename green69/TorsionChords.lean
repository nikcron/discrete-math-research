import MixedRoots

/-!
# All mixed chords of the reflected nodal cubics on roots of unity

An ordinary line with equation aU + bV + W = 0 cuts the first cubic
[t : t² : t³−1] in the roots of t³+b t²+a t−1. On the reflected
cubic it gives the polynomial with the signs of a,b reversed.
The conic a b = −1 in the space of lines is the only possibility for a
mixed chord with two points on one cubic and a third off that cubic.
-/

noncomputable section
namespace GreenMixing

def chord (a b t : ℂ) := t^3 + b*t^2 + a*t - 1

variable {a b x y z r c : ℂ}

lemma root_ne (hx : IsOfFinOrder x) : x ≠ 0 := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  rintro rfl
  rw [zero_pow hn.ne'] at e
  exact zero_ne_one e

lemma root_inv (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [inv_pow,e,inv_one]⟩

lemma chord_data (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (d : x ≠ y)
    (e : chord a b x = 0) (f : chord a b y = 0) :
    ∃ r : ℂ, IsOfFinOrder r ∧ x*y*r=1 ∧ a=x*y+x*r+y*r ∧ b= -(x+y+r) := by
  let r := (x*y)⁻¹
  have p : x*y*r = 1 := mul_inv_cancel₀ (mul_ne_zero (root_ne hx) (root_ne hy))
  unfold chord at e f
  have k : b= -(x+y+r) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (root_ne hx) (root_ne hy)) (sub_ne_zero.mpr d))
    linear_combination y*e - x*f + (x-y)*p
  refine ⟨r,root_inv (hx.mul hy),p,?_,k⟩
  apply mul_left_cancel₀ (root_ne hx)
  linear_combination e - x^2*k - p

lemma factor (x y r z : ℂ) (p : x*y*r=1) :
    chord (x*y+x*r+y*r) (-(x+y+r)) z = (z-x)*(z-y)*(z-r) := by
  unfold chord
  linear_combination p

lemma conic (p : x*y*r=1) (op : Opposite x y r) :
    (x*y+x*r+y*r)*(-(x+y+r))= -1 := by
  have h : (x+y)*(x+r)*(y+r)=0 := by
    simpa only [Opposite,mul_eq_zero,or_assoc] using op
  linear_combination -h - p

theorem mixed_chord (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hz : IsOfFinOrder z)
    (d : x ≠ y) (off : z^3 ≠ 1)
    (e : chord a b x = 0) (f : chord a b y = 0) (w : chord (-a) (-b) z = 0) :
    a*b = -1 := by
  obtain ⟨r,hr,hp,rfl,rfl⟩ := chord_data hx hy d e f
  have zn := root_ne hz
  have eq : (1-x*z⁻¹)*(1-y*z⁻¹)*(1-r*z⁻¹) = 2*(1-x*z⁻¹*(y*z⁻¹)*(r*z⁻¹)) := by
    field_simp
    unfold chord at w
    linear_combination -w + hp
  have ne : x*z⁻¹*(y*z⁻¹)*(r*z⁻¹) ≠ 1 := by
    field_simp
    rw [hp]
    intro hl
    rw [div_eq_iff (pow_ne_zero 3 zn),one_mul] at hl
    exact off hl.symm
  have h := mixed_roots (hx.mul (root_inv hz)) (hy.mul (root_inv hz))
    (hr.mul (root_inv hz)) ne eq
  apply conic hp
  simpa only [Opposite,← add_mul,mul_eq_zero,inv_eq_zero,zn,or_false] using h

/-- A line of the conic cuts out one antipodal pair and a third point. -/
theorem conic_points (h : a*b = -1) (t : ℂ) :
    chord a b t = 0 ↔ t^2 = -a ∨ t = -b := by
  have e : chord a b t = (t^2+a)*(t+b) := by unfold chord; linear_combination -h
  rw [e,mul_eq_zero,add_eq_zero_iff_eq_neg,add_eq_zero_iff_eq_neg]


/-- The extra center [1:c:0] with c³=−1. Except for the flex line,
any chord of two torsion points through this center belongs to the same
conic of lines. -/
theorem center_chord (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (d : x ≠ y)
    (e : chord a b x = 0) (f : chord a b y = 0)
    (hc : c^3= -1) (hm : a+b*c=0) :
    (a=0 ∧ b=0) ∨ (a*b= -1 ∧ a^2=c) := by
  obtain ⟨r,hr,hp,ha,hb⟩ := chord_data hx hy d e f
  let t := c^2
  have ht : t^3=1 := by
    unfold t
    rw [← pow_mul,mul_comm,pow_mul,hc]
    norm_num
  have nt : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hu : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ⟨3,by decide,ht⟩
  have k : c*t= -1 := by simpa [t,← pow_succ'] using hc
  have z : a*t=b := by linear_combination t*hm - b*k
  have p : x*t*(y*t)*(r*t) = 1 := by linear_combination t^3*hp + ht
  have v : (1+x*t)*(1+y*t)*(1+r*t) = 2 := by
    linear_combination p + t*z - t^2*ha + t*hb
  rcases central_roots (hx.mul hu) (hy.mul hu) (hr.mul hu) p v with h | h
  · have ox := h.1
    have oy := h.2.1
    rw [mul_pow,ht,mul_one] at ox oy
    unfold chord at e f
    have u : a+b*x=0 := by
      apply mul_left_cancel₀ (root_ne hx)
      linear_combination e - ox
    have w : a+b*y=0 := by
      apply mul_left_cancel₀ (root_ne hy)
      linear_combination f - oy
    have n : b=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr d)
      linear_combination u - w
    exact .inl ⟨by simpa only [n,zero_mul,add_zero] using u,n⟩
  · have op : Opposite x y r := by
      simp only [← add_mul,mul_eq_zero,nt,or_false] at h
      unfold Opposite
      tauto
    have eq : a*b = -1 := by rw [ha,hb]; exact conic hp op
    exact .inr ⟨eq,by linear_combination a*hm - c*eq⟩

lemma reflection_identity (h : c^3= -1) (m : a+b*c=0) (t : ℂ) :
    t^3 * chord (-a) (-b) (c^2 / t) = - chord a b t ∨ t=0 := by
  by_cases z : t=0
  · exact .inr z
  left
  unfold chord
  field_simp
  linear_combination (c^3 - 1 - b*c*t + b*t^2)*h + (t-c^2*t^2)*m

end GreenMixing
end
