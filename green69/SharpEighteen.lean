import SevenEighths
import MixedRoots

/-!
# Sharpness of the eighteen-pair loss

Two lines through one shared point, rotated by the three cube roots
of unity, account for the six extra lines of size five. The remaining
lemmas concern the estimates under the explicit line decomposition.
-/

noncomputable section
namespace GreenMixing.Cycles

variable {g t x y : ℂ}

/-- For gamma=t⁵ the shared point has parameter 1. Each row records
the other two parameters on the first cubic followed by the other
two parameters on the second. -/
def fiveLine (g x y u v : ℂ) :=
  x*y= -g ∧ g*u*v= -1 ∧ 1+x+y=g*(1+u+v)

theorem pentagon_lines (h : t^15= -1) (h3 : t^3≠ -1) (h5 : t^5≠ -1) :
    fiveLine (t^5) t (t^19) (t^17) (t^23) ∧
    fiveLine (t^5) (t^7) (t^13) (t^11) (t^29) := by
  have r : t^8+t^7-t^5-t^4-t^3+t+1=0 := by
    apply mul_left_cancel₀ (mul_ne_zero
      (show t^3+1≠0 by exact mt add_eq_zero_iff_eq_neg.mp h3)
      (show t^5+1≠0 by exact mt add_eq_zero_iff_eq_neg.mp h5))
    linear_combination (t+1)*h
  have c : t^45= -1 := by rw [show 45=15*3 from rfl,pow_mul,h]; norm_num
  have a : t^20= -(t^5) := by linear_combination t^5*h
  have b : 1+t^7+t^13=t^5*(1+t^11+t^29) := by
    linear_combination (1+t^3-t^4+t^5)*r - t*h - t^4*(t^15-1)*h
  constructor
  · exact ⟨by linear_combination a,by linear_combination c,by
      linear_combination (1+t^3-t^4+t^5)*r + (t^4-t^7-t^13)*h⟩
  · exact ⟨by linear_combination a,by linear_combination c,b⟩

lemma fiveLine.all (g x y u v : ℂ) (h : fiveLine g x y u v) :
    let a := x+y+x*y
    let b := -(1+x+y)
    first g a b 1=0 ∧ first g a b x=0 ∧ first g a b y=0 ∧
      second g a b u=0 ∧ second g a b v=0 := by
  obtain ⟨p,q,r⟩ := h
  dsimp [first,second]
  exact ⟨by linear_combination p,by linear_combination p,by linear_combination p,
    by linear_combination u*p + (1-u)*q + (u-u^2)*r,
    by linear_combination v*p + (1-v)*q + (v-v^2)*r⟩

/-- At the shared point fixed by a center the sum of the two residual
roots would have to be a unit in the algebraic integers divided by two. -/
theorem no_fixed_secant (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (hg : g^3= -1) (ng : g≠ -1) (eq : 2*(x+y)=g-1) : False := by
  have k : g^2-g+1=0 := by
    apply mul_left_cancel₀ (show g+1≠0 by exact mt add_eq_zero_iff_eq_neg.mp ng)
    linear_combination hg
  have ho : IsOfFinOrder (g-1) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3,by decide,by linear_combination (g-2)*k⟩
  have val : (x+y)*(g-1)^2=1/2 := by
    linear_combination ((g-1)^2*eq + (g-2)*k)/2
  have z : IsIntegral ℤ ((1:ℚ)/2) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    rw [map_div₀,map_one,map_ofNat,← val]
    exact ((finite_integral hx).add (finite_integral hy)).mul ((finite_integral ho).pow _)
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp z
  have f : (w:ℚ)=1/2 := by simpa using hw
  have e : (w:ℚ)*2=1 := by rw [f]; norm_num
  have : w*2=1 := by exact_mod_cast e
  omega

/-- The order-six family. Here p is the number of five-point
lines outside the conic. -/
theorem sharp_count (g p I C M R : ℕ) (u : I+24*g=50*g^2)
    (v : C+36=6*g) (w : M+54=18*g)
    (t : R=I+C+M+6+18+8*p) :
    R+66=50*g^2+8*p ∧ (p=6 → R+18=50*g^2) := by omega

theorem stronger_loss {m g R common extra : ℕ} (A B : Records) (e : t^15 ≠ -1)
    (ha : ∀ i ∈ A, Label m t i.1 i.2.1 i.2.2 ∧ ¬PairOfCommon i.1 i.2.1 i.2.2)
    (hb : ∀ i ∈ B, Label m t⁻¹ i.1 i.2.1 i.2.2 ∧ ¬PairOfCommon i.1 i.2.1 i.2.2)
    (q : Accounting g (R+24) common extra)
    (hs : common ≤ 30) (he : extra ≤ 6*(A.card+B.card)) : R+42 ≤ 50*g^2 := by
  have := other_loss A B e ha hb q hs he
  omega

end GreenMixing.Cycles
end
