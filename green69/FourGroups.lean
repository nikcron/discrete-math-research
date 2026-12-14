import SixLines
import NormalizedChords

/-!
# Two nodal groups with orders in the ratio four to one

The small order is g = 3n with n odd and prime to 3.
We use a ninth root to put the two groups in one real chart.
The chart and the definitions of rich pairs come from SixLines.
The test for extra mixed incidences comes from NormalizedChords.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

open Polynomial

def ρ := cexp (2 * ↑Real.pi * I / (↑(9:ℕ) : ℂ))
def κ := ρ^3
def γ := -(κ^2)

lemma root9 : IsPrimitiveRoot ρ 9 := isPrimitiveRoot_exp 9 (by decide)
lemma root3 : IsPrimitiveRoot κ 3 := root9.pow (by decide) (by decide)
lemma rn : ρ ≠ 0 := root9.ne_zero (by decide)
lemma kn : κ ≠ 0 := root3.ne_zero (by decide)
lemma cube : κ^3 = 1 := root3.pow_eq_one
lemma k1 : κ ≠ 1 := root3.ne_one (by decide)
lemma gn : γ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ kn)

lemma gk : γ*κ = -1 := by rw [γ,neg_mul,←pow_succ,cube]
lemma gamma_sq : γ^2=κ := by unfold γ; linear_combination κ*cube
lemma gamma_cube : γ^3= -1 := by rw [pow_succ,gamma_sq,mul_comm,gk]
lemma gamma_inv : γ⁻¹= -κ := inv_eq_of_mul_eq_one_right (by rw [mul_neg,gk,neg_neg])
lemma ng1 : -γ≠1 := by
  intro h
  apply k1
  have e : -γ*κ=1 := by rw [neg_mul,gk,neg_neg]
  rwa [h,one_mul] at e
lemma g1 : γ ≠ 1 := by
  intro h
  have e := gamma_cube
  rw [h] at e
  norm_num at e

lemma common_iff {x : ℂ} : x ∈ flexes ↔ x^3=1 :=
  mem_nthRootsFinset (by decide : 0 < 3) _
lemma axis_iff {x : ℂ} : x ∈ axes ↔ x^3= -1 :=
  mem_nthRootsFinset (by decide : 0 < 3) _

structure Scale where
  n : ℕ
  odd : Odd n
  good : ¬ 3 ∣ n

namespace Scale
variable (D : Scale) {x y z c u v : ℂ}

def g := 3*D.n
def m := 4*D.n
def G := nthRootsFinset D.g (1:ℂ)
def H := nthRootsFinset (4*D.g) (1:ℂ)

lemma pos : 0 < D.g := by
  unfold g
  have := D.good
  omega
lemma triple : 3 ∣ D.g := dvd_mul_right ..
lemma small_odd : Odd D.g := Odd.mul (by decide : Odd 3) D.odd
lemma large : 0 < 4*D.g := by have := D.pos; omega
lemma eq_m : 3*D.m=4*D.g := by unfold m g; omega
lemma pos_m : 0 < D.m := by have := D.eq_m; have := D.large; omega
lemma even_m : Even D.m := by unfold m; exact (by decide : Even 4).mul_right _
lemma prime_m : ¬ 3 ∣ D.m := by unfold m; have := D.good; omega

lemma g_size : D.G.card=D.g := (isPrimitiveRoot_exp D.g D.pos.ne').card_nthRootsFinset
lemma h_size : D.H.card=4*D.g := (isPrimitiveRoot_exp (4*D.g) D.large.ne').card_nthRootsFinset
lemma mg : x ∈ D.G ↔ x^D.g=1 := mem_nthRootsFinset D.pos _
lemma mh : x ∈ D.H ↔ x^(4*D.g)=1 := mem_nthRootsFinset D.large _
lemma gh : D.G ⊆ D.H := fun _ h => D.mh.mpr (higher_pow (dvd_mul_left ..) (D.mg.mp h))
lemma sg : flexes ⊆ D.G := fun _ h => D.mg.mpr (higher_pow D.triple (flex_pow h))
lemma wh : axes ⊆ D.H := by
  intro t ht
  have e : t^D.g= -1 := by unfold g; rw [pow_mul,axis_pow ht,D.odd.neg_pow,one_pow]
  rw [D.mh,mul_comm,pow_mul,e]
  norm_num
lemma nz (h : x ∈ D.H) : x ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero h
lemma gamma_top : γ^D.m ≠ 1 := by
  rw [γ,D.even_m.neg_pow,←pow_mul]
  exact fun e => D.prime_m ((Nat.prime_three.dvd_mul.mp (root3.dvd_of_pow_eq_one _ e)).resolve_left
    (by decide))
lemma gamma_order : γ^D.g= -1 := by
  rw [g,pow_mul,gamma_cube,D.odd.neg_pow,one_pow]
lemma gamma_full : γ^(3*D.m)=1 := by
  rw [D.eq_m,mul_comm,pow_mul,D.gamma_order]
  norm_num

/-- Neither coset has a flex on the line through the three centers. -/
lemma no_cube (hx : x ∈ D.H) (hx3 : x^3 ∈ flexes) : x^3 = 1 := by
  apply GreenMixing.Cycles.cube_trivial D.prime_m (flex_pow hx3)
  rw [←pow_mul,D.eq_m,D.mh.mp hx]
lemma no_red (hx : x ∈ D.H) : x^3≠ -γ := by
  intro h
  refine ng1 (h ▸ D.no_cube hx ?_)
  rw [common_iff,h,neg_pow,gamma_cube]
  norm_num
lemma no_blue (hx : x ∈ D.H) : x^3≠κ := by
  intro h
  exact k1 (h.symm.trans (D.no_cube hx (common_iff.mpr (by rw [h,cube]))))

def carrier : Size := ⟨12*D.g,by have := D.pos; omega,dvd_mul_right ..⟩
lemma frame_root : ρ ∈ D.carrier.H := by
  rw [Size.mem_H]
  apply higher_pow _ root9.pow_eq_one
  change 9 ∣ 3*(12*D.g)
  omega
lemma framed (hx : x ∈ D.H) : ρ*x ∈ D.carrier.H := by
  rw [Size.mem_H,mul_pow,D.carrier.mem_H.mp D.frame_root,one_mul]
  apply higher_pow _ (D.mh.mp hx)
  change 4*D.g ∣ 3*(12*D.g)
  exact ⟨9,by ring⟩

end Scale
end OrchardFour
end
