import FourGroups

/-!
# Drawing the two nodal groups in one real affine chart

The complex coordinates [1 : t : z] are normalized.
The actual input to the real chart of SixLines is [1 : ρt : ρ²z].
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

def f (t : ℂ) := t^2+γ*t⁻¹
def k (t : ℂ) := γ*t^2+t⁻¹

variable {x y z t u v w h : ℂ}

lemma tf (hx : x ≠ 0) : x*f x=x^3+γ := by
  unfold f
  field_simp

lemma tk (hx : x ≠ 0) : x*k x=γ*x^3+1 := by
  unfold k
  field_simp

lemma common (hx : x ≠ 0) : f x = k x ↔ x^3=1 := by
  rw [← mul_right_inj' hx,tf hx,tk hx]
  constructor
  · intro eq
    apply mul_left_cancel₀ (sub_ne_zero.mpr g1)
    linear_combination -eq
  intro eq
  rw [eq]
  ring

lemma red_chart (hx : x ≠ 0) : ρ^2*f x = ordinate (ρ*x) := by
  apply mul_left_cancel₀ (mul_ne_zero rn hx)
  rw [ordinate_eq (mul_ne_zero rn hx),mul_pow]
  have h : γ*ρ^3 = -1 := gk
  linear_combination ρ^3 * tf hx + h

lemma blue_chart (hx : x ≠ 0) : ρ^2*k x = -ρ^4 * ordinate (ρ^2*x) := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 rn) hx)
  rw [mul_left_comm _ (-ρ^4),ordinate_eq (mul_ne_zero (pow_ne_zero 2 rn) hx),mul_pow]
  have e := tk hx
  unfold γ κ at e
  linear_combination ρ^4 * e

lemma transformed_test (a b : ℂ) :
    test (a*t) (b*z) (a*u) (b*w) (a*v) (b*h) = a*b*test t z u w v h := by
  unfold test
  ring

structure Picture (D : Scale) where
  chart : Chart D.carrier

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

def mark (x z : ℂ) := draw C.chart.a (ρ*x) (ρ^2*z)
def red (x : ℂ) := C.mark x (f x)
def blue (x : ℂ) := C.mark x (k x)
def white (c : ℂ) := C.mark c 0

def Vis (p : Pt) (x z : ℂ) := Shows C.chart.a p (ρ*x) (ρ^2*z)

lemma red_show (hx : x ∈ D.H) : C.Vis (C.red x) x (f x) := by
  apply C.chart.show_point (D.framed hx)
  rw [red_chart (D.nz hx)]
  exact ordinate_star (D.carrier.circle (D.framed hx))

lemma blue_show (hx : x ∈ D.G) : C.Vis (C.blue x) x (k x) := by
  have hn := D.nz (D.gh hx)
  apply C.chart.show_point (D.framed (D.gh hx))
  rw [blue_chart hn,map_mul,map_neg,map_pow]
  have hr := D.carrier.circle D.frame_root
  have hu : ρ^2*x*conj (ρ^2*x)=1 := by
    rw [show ρ^2*x=ρ*(ρ*x) by ring,map_mul,mul_mul_mul_comm,hr,
      D.carrier.circle (D.framed (D.gh hx)),one_mul]
  have he := ordinate_star hu
  rw [show conj ρ = ρ⁻¹ from (inv_eq_of_mul_eq_one_right hr).symm]
  have inv : (ρ⁻¹)^4 = ρ^5 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [←pow_add]; exact root9.pow_eq_one)
  rw [inv]
  linear_combination -ρ^4 * he

lemma white_show (hc : c ∈ axes) : C.Vis (C.white c) c 0 :=
  C.chart.show_point (D.framed (D.wh hc)) (by simp)

variable {C}

lemma Vis.first (hp : C.Vis p x z) (hq : C.Vis q y w) (e : p.1=q.1) : x=y :=
  mul_left_cancel₀ rn (Shows.first hp hq e)

lemma Vis.equal (hp : C.Vis p x z) (hq : C.Vis q y w) (e : p=q) :
    x=y ∧ z=w := by
  have hi := Shows.equal hp hq e
  exact ⟨mul_left_cancel₀ rn hi.1,mul_left_cancel₀ (pow_ne_zero 2 rn) hi.2⟩

lemma Vis.line (hp : C.Vis p x z) (hq : C.Vis q y w) (hr : C.Vis r t u)
    (pq : p ≠ q) : r ∈ line[ℝ,p,q] ↔ test x z y w t u=0 := by
  rw [Shows.line_iff hp hq hr pq,transformed_test,
    mul_eq_zero_iff_left (mul_ne_zero rn (pow_ne_zero 2 rn))]

lemma Vis.on (hp : C.Vis p x z) (hx : x≠0) :
    OnGraph (C.chart.a^2) p ↔ z=f x := by
  rw [Shows.on_graph hp,←ordinate_eq (mul_ne_zero rn hx),← red_chart hx,
    mul_right_inj' (mul_ne_zero rn hx),mul_right_inj' (pow_ne_zero 2 rn)]

end Picture
end OrchardFour
end
