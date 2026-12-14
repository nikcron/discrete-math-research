import ShortOrders

/-!
# A chord test for the normalized nodal cubics

This proves the passage from two actual marks on a cubic and an
opposite mark to the ratio equation, and a sufficient condition
that every such mixed line belongs to the common conic.
-/

noncomputable section
namespace GreenMixing.Cycles

variable {m n : ℕ} {a b g u x y z : ℂ}

def first (g a b x : ℂ) := x^3+b*x^2+a*x+g
def second (g a b x : ℂ) := g*x^3+b*x^2+a*x+1

structure Mixed (m : ℕ) (g a b u x y : ℂ) : Prop where
  pos : 0 < m
  ev : Even m
  hg : g^(3*m)=1
  top : g^m≠1
  hu : u^(3*m)=1
  hx : x^(3*m)=1
  hy : y^(3*m)=1
  diff : x≠y
  off : u^3≠1
  fx : first g a b x=0
  fy : first g a b y=0
  fu : second g a b u=0

namespace Mixed
variable (p : Mixed m g a b u x y)
include p

lemma third_root :
    ∃ z : ℂ, z^(3*m)=1 ∧ x*y*z= -g ∧ a=x*y+x*z+y*z ∧ b= -(x+y+z) := by
  let z := -g/(x*y)
  have hn : 0 < 3*m := by have := p.pos; omega
  have t := nz hn p.hx
  have l := nz hn p.hy
  have nxy := mul_ne_zero t l
  have pr : x*y*z= -g := mul_div_cancel₀ _ nxy
  have e := p.fx
  have f := p.fy
  unfold first at e f
  have k : b= -(x+y+z) := by
    apply mul_left_cancel₀ (mul_ne_zero nxy (sub_ne_zero.mpr p.diff))
    linear_combination y*e - x*f + (x-y)*pr
  refine ⟨z,?_,pr,?_,k⟩
  · rw [show z= -g/(x*y) from rfl,div_pow,(p.ev.mul_left 3).neg_pow,
      mul_pow,p.hx,p.hy,p.hg,mul_one,div_one]
  apply mul_left_cancel₀ t
  linear_combination e - x^2*k - pr

theorem toRay (not_conic : a*b≠g) :
    ∃ z : ℂ, z^(3*m)=1 ∧ x*y*z= -g ∧
      Ray m g u (x/u) (y/u) (z/u) := by
  obtain ⟨z,hz,pr,ha,hb⟩ := p.third_root
  have hn : 0 < 3*m := by have := p.pos; omega
  have h := p.fu
  unfold second at h
  have nu := nz hn p.hu
  have ng := nz hn p.hg
  have g1 : g≠1 := by intro hl; exact p.top (by rw [hl,one_pow])
  have ne : (u-x)*(u-y)*(u-z)≠0 := by
    have e : (u-x)*(u-y)*(u-z)=(1-g)*(u^3-1) := by
      linear_combination h - u*ha - u^2*hb - pr
    rw [e]
    exact mul_ne_zero (sub_ne_zero.mpr g1.symm) (sub_ne_zero.mpr p.off)
  have s : (y+z)*(z+x)*(x+y)≠0 := by
    intro k
    apply not_conic
    rw [ha,hb]
    linear_combination -k - pr
  simp only [mul_ne_zero_iff,sub_ne_zero] at ne s
  refine ⟨z,hz,pr,p.pos,p.hg,p.top,p.hu,?_,?_,?_,p.off,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [div_pow,p.hx,p.hu,div_one]
  · rw [div_pow,p.hy,p.hu,div_one]
  · rw [div_pow,hz,p.hu,div_one]
  · field_simp
    linear_combination -pr
  · field_simp
    linear_combination g*h - g*u*ha - g*u^2*hb - pr
  · exact fun e => ne.1.1 ((div_eq_one_iff_eq nu).mp e).symm
  · exact fun e => ne.1.2 ((div_eq_one_iff_eq nu).mp e).symm
  · exact fun e => ne.2 ((div_eq_one_iff_eq nu).mp e).symm
  · rw [← add_div]; exact div_ne_zero s.1.1 nu
  · rw [← add_div]; exact div_ne_zero s.1.2 nu
  · rw [← add_div]; exact div_ne_zero s.2 nu

end Mixed

lemma signed_fifteen (h : x^15= -1) (hx : x^n=1) (odd : Odd n) : False := by
  have eq : (x^15)^n=(x^n)^15 := by rw [← pow_mul,mul_comm,pow_mul]
  rw [h,hx,odd.neg_pow] at eq
  norm_num at eq

lemma order_five (q : Ray m g u x y z) (e : u^15= -1) (ne : u^3≠ -1) : 5 ∣ m := by
  by_contra hm
  let v := -(u^3)
  have h5 : v^5=1 := by unfold v; rw [neg_pow,← pow_mul,show 3*5=15 from rfl,e]; norm_num
  have h2 : v^(2*m)=1 := by
    unfold v
    rw [(even_two_mul _).neg_pow,← pow_mul,show 3*(2*m)=3*m*2 by omega,pow_mul,q.hu,one_pow]
  have co : Nat.Coprime 5 (2*m) := by
    exact (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
  have K := pow_gcd_eq_one.mpr ⟨h5,h2⟩
  rw [co.gcd_eq_one,pow_one] at K
  exact ne (by unfold v at K; linear_combination -K)

theorem Ray.six_orders (q : Ray m g u x y z) (ev : Even m) (six : g^3= -1) :
    5 ∣ m ∧ u^15= -1 ∧ ((x*u)^15= -1 ∨ (y*u)^15= -1) := by
  rcases q.six ev six with l|l|l
  · obtain ⟨e,ne,h,_⟩ := l.orders
    exact ⟨order_five q e ne,e,.inl h⟩
  · obtain ⟨e,ne,h,_⟩ := l.orders
    exact ⟨order_five q e ne,e,.inr h⟩
  · obtain ⟨e,ne,_,h,_⟩ := l.orders
    exact ⟨order_five q e ne,e,.inl h⟩

/-- Order-six coefficient. This covers either orientation in
the shifted examples of line cap four. -/
theorem Mixed.conic (p : Mixed m g a b u x y) (six : g^3= -1)
    (avoid : ¬ 5 ∣ m ∨ ∃ n : ℕ, Odd n ∧ (u^n=1 ∨ (x^n=1 ∧ y^n=1))) :
    a*b=g := by
  by_contra h
  obtain ⟨z,_,_,q⟩ := p.toRay h
  obtain ⟨d,e,k⟩ := q.six_orders p.ev six
  obtain ⟨n,o,r|⟨r,t⟩⟩ := avoid.resolve_left (not_not.mpr d)
  · exact signed_fifteen e r o
  have un := q.ux
  rw [div_mul_cancel₀ _ un,div_mul_cancel₀ _ un] at k
  exact k.elim (fun h => signed_fifteen h r o) (fun h => signed_fifteen h t o)

end GreenMixing.Cycles
end
