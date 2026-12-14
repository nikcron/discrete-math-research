import FourCoefficients
import FourCenters

/-!
# Two four-point lines at every exclusive small-group label

Both use the conic of lines ab = γ. The three large-group labels
on each line are explicit, even at small group orders.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

open Polynomial
variable {x v y u c : ℂ}

def triple (v : ℂ) := insert v (nthRootsFinset 2 (γ/v))
lemma triple_iff (hv : v≠0) : x ∈ triple v ↔ x=v ∨ x^2*v=γ := by
  rw [triple,mem_insert,mem_nthRootsFinset (by decide : 0 < 2),eq_div_iff hv]

lemma triple_card (hv : v≠0) (hn : v^3≠γ) : (triple v).card=3 := by
  have ne : v ∉ nthRootsFinset 2 (γ/v) := by
    rw [mem_nthRootsFinset (by decide : 0 < 2),eq_div_iff hv,←pow_succ]
    exact hn
  have hp := isPrimitiveRoot_exp 2 (by decide)
  have ex := IsAlgClosed.exists_pow_nat_eq (γ/v) (by decide : 0 < 2)
  rw [triple,card_insert_of_notMem ne,nthRootsFinset,
    Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup (div_ne_zero gn hv)),
    hp.card_nthRoots,if_pos ex]

lemma triple_free (hv : v≠0) (p : v^3≠1) (q : v^3≠ -1) (hx : x ∈ triple v) : x^3≠1 := by
  rcases (triple_iff hv).mp hx with rfl|e
  · exact p
  intro h
  have f := congrArg (·^3) e
  rw [mul_pow,←pow_mul,mul_comm 2 3,pow_mul,h,one_pow,one_mul,gamma_cube] at f
  exact q f

structure Proper (D : Scale) (v : ℂ) : Prop where
  power : v^(2*D.g)=1
  plus : v^3≠1
  minus : v^3≠ -1

namespace Proper
variable {D : Scale} (h : Proper D v)
include h
lemma nz : v≠0 := GreenMixing.Cycles.nz (by have := D.pos; omega) h.power
lemma mem : v ∈ D.H := by
  rw [D.mh,show 4*D.g=2*D.g*2 by omega,pow_mul,h.power,one_pow]
lemma card : (triple v).card=3 := by
  refine triple_card h.nz fun hv => ?_
  have e : (-v)^3= -γ := by rw [neg_pow,hv]; norm_num
  have neg : -v ∈ D.H := by rw [D.mh,(even_iff_two_dvd.mpr (by omega : 2 ∣ 4*D.g)).neg_pow]; exact D.mh.mp h.mem
  exact D.no_red neg e
lemma free (hx : x ∈ triple v) : x^3≠1 := triple_free h.nz h.plus h.minus hx
lemma member (hx : x ∈ triple v) : x ∈ D.H := by
  rcases (triple_iff h.nz).mp hx with rfl|e
  · exact h.mem
  rw [D.mh,show 4*D.g=2*(2*D.g) by omega,pow_mul, (eq_div_iff h.nz).mpr e,div_pow,
    h.power,div_one,mul_comm 2 D.g,pow_mul,D.gamma_order]
  norm_num
end Proper

namespace Scale
variable (D : Scale) {x y z c u v : ℂ}

lemma odd_cube (hy : y ∈ D.G) : y^3≠ -1 := by
  intro e
  have t := congrArg (·^D.g) e
  rw [←pow_mul,mul_comm,pow_mul,D.mg.mp hy,D.small_odd.neg_pow] at t
  norm_num at t

lemma one (hy : y ∈ D.source) : Proper D (γ*y) := by
  have g := (mem_sdiff.mp hy).1
  constructor
  · rw [mul_comm 2 D.g,pow_mul,mul_pow,D.gamma_order,D.mg.mp g]
    norm_num
  · rw [mul_pow,gamma_cube,neg_one_mul]
    exact fun e => D.odd_cube g (neg_eq_iff_eq_neg.mp e)
  rw [mul_pow,gamma_cube,neg_one_mul]
  exact fun e => D.free_label hy (neg_injective e)

lemma two (hy : y ∈ D.source) : Proper D ((y^2)⁻¹) := by
  have g := (mem_sdiff.mp hy).1
  have even : ((y^2)⁻¹)^D.g=1 := by
    rw [inv_pow,←pow_mul,mul_comm,pow_mul,D.mg.mp g,one_pow,inv_one]
  refine ⟨by rw [mul_comm 2 D.g,pow_mul,even,one_pow],?_,D.odd_cube (D.mg.mpr even)⟩
  rw [inv_pow,Ne,inv_eq_one,←pow_mul,mul_comm 2 3,pow_mul]
  intro e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans (one_pow 2).symm) with a|a
  · exact D.free_label hy a
  exact D.odd_cube g a

end Scale

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

lemma across (good : Proper D v) (hy : y ∈ D.source) (eq : γ*y=v ∨ y^2*v=1)
    (hx : x ∈ triple v) : Rich C.K (C.red x) (C.blue y) := by
  have yg := (mem_sdiff.mp hy).1
  have yh := D.gh yg
  have xh := good.member hx
  obtain ⟨z,hz,nz⟩ := exists_mem_ne (show 1 < (triple v).card by rw [good.card]; decide) x
  have zh := good.member hz
  have apart (u : ℂ) (hu : u ∈ D.H) : C.red u ≠ C.blue y :=
    fun e => C.blue_off yg (D.free_label hy) (e ▸ C.red_mem hu)
  refine ⟨apart x xh,C.red z,C.a_sub (C.red_mem zh),fun e => nz (C.red_inj zh xh e),
    apart z zh,?_⟩
  rw [(C.red_show xh).line (C.blue_show yg) (C.red_show zh) (apart x xh)]
  let a := -(γ/v)
  let b := -v
  have ab : a*b=γ := by unfold a b; rw [neg_mul_neg,div_mul_cancel₀ _ good.nz]
  have r (t) (ht : t ∈ triple v) : redOn a b t := by
    rw [red_factors (D.nz (good.member ht)) ab,show -b=v by simp [b]]
    exact (triple_iff good.nz).mp ht
  have w : blueOn a b y := by
    rw [blue_factors (D.nz yh) ab,show -b=v by simp [b]]
    exact eq
  have m := r x hx
  have n := r z hz
  unfold redOn at m n
  unfold blueOn at w
  unfold test
  linear_combination (y-x)*(n-m)-(z-x)*(w-m)

end Picture
end OrchardFour
end
