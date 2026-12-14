import PentagonRays

/-!
# Orders and special fibers of the chord classification

At order six only the pentagon case survives away from the conic.
The parameter at the opposite point determines all three roots.
At order thirty a single line already has seven marked points.
-/

noncomputable section
namespace GreenMixing.Cycles

variable {m : ℕ} {a b c d t g u x y z s A B C E : ℂ}

lemma fifth_square (ha : A^5=1) (hb : B^5=1) (eq : A^2=B^2) : A=B := by
  calc
    _ = (A^2)^3 := by linear_combination -A*ha
    _ = B := by rw [eq]; linear_combination B*hb

lemma cube_trivial (hm : ¬ 3 ∣ m) (ha : a^3=1) (eq : a^m=1) : a=1 := by
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr hm
  have h := pow_gcd_eq_one.mpr ⟨ha,eq⟩
  rwa [cop.gcd_eq_one,pow_one] at h

lemma Prescribed.key (ev : Even m) (tg : g^m≠1) (hu : u^(3*m)=1)
    (k : Prescribed g u x y z) : ¬ 3 ∣ m ∧ z= -u^3/(-g) := by
  obtain ⟨w,hw,_,_,rz,ru⟩ := k
  rw [pow_mul,ru,mul_pow,ev.neg_pow] at hu
  refine ⟨?_,?_⟩
  · rintro ⟨k,rfl⟩
    rw [pow_mul w,hw.cube,one_pow,mul_one] at hu
    exact tg hu
  have ng : g ≠ 0 := by
    intro e
    have mp : m≠0 := by intro h; rw [h,pow_zero] at tg; contradiction
    rw [e,zero_pow mp,zero_mul] at hu
    exact zero_ne_one hu
  rw [ru,rz]
  field_simp

lemma Prescribed.fixed (ev : Even m) (tg : g^m≠1) (hu : u^(3*m)=1)
    (k : Prescribed g u x y z) (u' x' y' z' : ℂ) (hu' : u'^(3*m)=1)
    (l : Prescribed g u' x' y' z') :
    x=x' ∧ y=y' ∧ z=z' ∧ u^3=u'^3 := by
  have hm := (k.key ev tg hu).1
  obtain ⟨w,hw,r1,r2,r3,r4⟩ := k
  obtain ⟨v,hv,s1,s2,s3,s4⟩ := l
  have ne := right_ne_zero_of_mul_eq_one r2
  have h3 : u^3=u'^3 := by
    have n : u'^3≠0 := by rw [s4]; exact mul_ne_zero (neg_ne_zero.mpr ne) hv.nonzero
    apply (div_eq_one_iff_eq n).mp
    apply cube_trivial hm
    · rw [div_pow,r4,s4,mul_pow,mul_pow,hw.cube,hv.cube,
        div_self (by exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr ne)) one_ne_zero)]
    · rw [div_pow,← pow_mul,← pow_mul,hu,hu',div_one]
  rw [r4,s4] at h3
  have e := mul_left_cancel₀ (neg_ne_zero.mpr ne) h3
  exact ⟨by rw [r1,s1,e],mul_right_cancel₀ ne (r2.trans s2.symm),
    by rw [r3,s3,e],by rw [r4,s4,e]⟩

lemma Simple.excluded (ev : Even m) (tg : g^m≠1) (hu : u^(3*m)=1)
    (off : u^3≠1) (six : g^3= -1) (k : Simple g u x y z) : False := by
  rcases k with ⟨_,_,_,p⟩|k|k
  · rw [six] at p
    exact off (by linear_combination -p)
  all_goals
    have hm := (Prescribed.key ev tg hu k).1
    obtain ⟨w,hw,_,_,_,ru⟩ := k
    exact off (cube_trivial hm
      (by rw [ru,mul_pow,neg_pow,six,hw.cube]; norm_num) (by rwa [← pow_mul]))

theorem Ray.six (q : Ray m g u x y z) (ev : Even m) (six : g^3= -1) :
    Exceptional g u x y z ∨ Exceptional g u y z x ∨ Exceptional g u z x y := by
  rcases q.classify with h|h|h
  · exact .inl (h.resolve_left (Simple.excluded ev q.top q.hu q.off six))
  · exact .inr (.inl (h.resolve_left (Simple.excluded ev q.top q.hu q.off six)))
  · exact .inr (.inr (h.resolve_left (Simple.excluded ev q.top q.hu q.off six)))

namespace Regular
variable (h : Regular A B C E)
include h

theorem orders (ht : Third t) (eq : g*t*E= -A^2) : (g*t)^5= -1 ∧ g^15= -1 := by
  have e := congrArg (· ^ 5) eq
  rw [mul_pow,h.values.2.2.2,mul_one,neg_pow,← pow_mul,mul_comm 2,pow_mul,h.values.1] at e
  norm_num at e
  refine ⟨e,?_⟩
  have r := congrArg (· ^ 3) e
  rw [← pow_mul,mul_pow,show 5*3=3*5 by decide,pow_mul t,ht.cube] at r
  norm_num at r
  exact r

theorem at_six (ht : Third t) (eq : g*t*E= -A^2) (six : g^3= -1) :
    t*g= -1 ∧ A^2=E := by
  have h3 : (g*t)^3= -1 := by rw [mul_pow,ht.cube,mul_one,six]
  have h5 := (h.orders ht eq).1
  have h2 : (g*t)^2=1 := by
    rw [show 5=3+2 by decide,pow_add,h3] at h5
    linear_combination -h5
  have h1 : g*t= -1 := by linear_combination h3 - g*t*h2
  exact ⟨by rwa [mul_comm],by linear_combination eq - E*h1⟩

end Regular
namespace Exceptional
variable (h : Exceptional g u x y z)
include h

lemma coefficient : g^15= -1 := by
  obtain ⟨_,_,_,_,_,ht,r,_,eq,_⟩ := h
  exact (r.orders ht eq).2

theorem orders :
    u^15= -1 ∧ u^3≠ -1 ∧ (x*u)^15= -1 ∧ (y*u)^15= -1 ∧ x≠y := by
  obtain ⟨t,A,B,C,E,ht,r,eu,_,ex,ey,_⟩ := h
  have vu : u^15= -1 := by
    rw [show 15=3*5 from rfl,pow_mul,eu,neg_pow,r.values.2.2.2]
    norm_num
  have tu : t^15=1 := by rw [show 15=3*5 from rfl,pow_mul,ht.cube,one_pow]
  have lift {v : ℂ} (e : v^5=1) : v^15=1 := by rw [show 15=5*3 from rfl,pow_mul,e,one_pow]
  have order (q v : ℂ) (i : v^5=1) (e : q*t*v*E=1) : (q*u)^15= -1 := by
    have l := congrArg (· ^ 15) e
    simp only [mul_pow,lift i,lift r.values.2.2.2,tu,mul_one,one_pow] at l
    rw [mul_pow,l,vu,one_mul]
  refine ⟨vu,by rw [eu]; exact fun a => r.nontrivial (neg_injective a),
    order x C r.values.2.2.1 ex,order y B r.values.2.1 ey,?_⟩
  rintro rfl
  exact r.distinct (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one
    (show (x*t*E)*C=1 by linear_combination ex)) (by linear_combination ey - ex))

lemma common (six : g^3= -1) : (z*u)^3=1 := by
  obtain ⟨t,A,B,C,E,ht,r,eu,eq,_,_,ez⟩ := h
  have h2 := (r.at_six ht eq six).2
  rw [mul_pow,eu,ez,mul_pow,neg_pow,ht.cube,← h2]
  linear_combination r.values.1

theorem fixed (six : g^3= -1) (x' y' z' : ℂ) (k : Exceptional g u x' y' z') :
    z=z' ∧ ((x=x' ∧ y=y') ∨ (x=y' ∧ y=x')) := by
  obtain ⟨t,A,B,C,E,ht,r,eu,eq,ex,ey,ez⟩ := h
  obtain ⟨t',A',B',C',E',ht',r',eu',eq',ex',ey',ez'⟩ := k
  obtain ⟨e,ea⟩ := r.at_six ht eq six
  obtain ⟨e',ea'⟩ := r'.at_six ht' eq' six
  have tk : t'=t := mul_right_cancel₀ (by intro l; rw [l] at six; norm_num at six)
    (e'.trans e.symm)
  have ek : E'=E := neg_injective (eu'.symm.trans eu)
  subst t'
  rw [ek] at r' ea' ex' ey'
  have ak := fifth_square r'.values.1 r.values.1 (ea'.trans ea.symm)
  subst A'
  have na := nz (by decide : 0<5) r.values.1
  have nb := nz (by decide : 0<5) r.values.2.1
  have same {v i j : ℂ} (h1 : i*t*v*E=1) (h2 : j*t*v*E=1) : i=j := by
    have nv := right_ne_zero_of_mul_eq_one (show i*(t*v*E)=1 by linear_combination h1)
    exact mul_right_cancel₀ nv (by linear_combination h1 - h2)
  refine ⟨ez.trans ez'.symm,?_⟩
  rcases r.determined r' with l | l
  · subst B'
    have cc : C=C' := mul_left_cancel₀ (mul_ne_zero na nb) (r.prod.trans r'.prod.symm)
    subst C'
    exact .inl ⟨same ex ex',same ey ey'⟩
  · subst C'
    have cb : C=B' := mul_left_cancel₀ (mul_ne_zero na nb)
      (by linear_combination r.prod - r'.prod)
    subst B'
    exact .inr ⟨same ex ey',same ey ex'⟩

end Exceptional

/-- At the other order the seven indicated powers are collinear.
The two cubic equations along the line have the indicated triples
of roots. The last identity places the center on the same line. -/
theorem seven_line (hg : g^15= -1) (h3 : g^3≠ -1) (h5 : g^5≠ -1) :
    g*g^7*g^8= -g ∧ g*(g^9*g^3*g^2)= -1 ∧
    g^8+g^9+g^15=g^5*(g+g^7+g^8) := by
  refine ⟨by linear_combination g*hg,by linear_combination hg,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (show g^3+1≠0 by exact mt add_eq_zero_iff_eq_neg.mp h3)
    (show g^5+1≠0 by exact mt add_eq_zero_iff_eq_neg.mp h5))
  linear_combination (g^7-g^6)*(g+1)*hg

end GreenMixing.Cycles
end
