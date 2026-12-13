import OMAStatements.S_oeis_a352356
import Mathlib

/-! # Smooth congruence solutions for A352356 -/

namespace SunLocal

lemma nonzero_component (p : ℕ) [Fact p.Prime] (s : ZMod p) (h : s ≠ 0) :
    ∃ a b : ZMod p, a^2+b^2=s ∧ a ≠ 0 := by
  obtain ⟨a,b,e⟩ := ZMod.sq_add_sq p s
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      simp only [ha,hb,zero_pow (by decide : 2 ≠ 0),add_zero] at e
      exact h e.symm
    exact ⟨b,a,by rw [add_comm,e],hb⟩
  exact ⟨a,b,e,ha⟩

lemma prime_large (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    ∃ x y z : ZMod p, 2*x^2+5*y^2+9*z^2+x*y*z=t ∧ 4*x+y*z ≠ 0 := by
  by_cases h : t = 324
  · have h36 : t - 36 ≠ 0 := by
      rw [h,show (324 : ZMod p)-36=2^5*3^2 by ring]
      exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
    obtain ⟨a,b,eq,ha⟩ := nonzero_component p _ (mul_ne_zero h2 h36)
    let y := b/3
    let x := (a-y)/2
    have X : 2*x+y=a := by
      rw [show 2*x=a-y from mul_div_cancel₀ _ h2]
      ring
    have Y : 3*y=b := mul_div_cancel₀ _ h3
    rw [← X,← Y] at eq
    refine ⟨x,y,2,?_,?_⟩
    · apply mul_left_cancel₀ h2
      linear_combination eq
    · rw [show 4*x+y*2=2*(2*x+y) by ring,X]
      exact mul_ne_zero h2 ha
  · obtain ⟨a,b,eq,ha⟩ := nonzero_component p _ (mul_ne_zero h2 (sub_ne_zero.mpr h))
    let x := (a-3*b)/2
    have X : 2*x+3*b=a := by
      rw [show 2*x=a-3*b from mul_div_cancel₀ _ h2]
      ring
    rw [← X] at eq
    refine ⟨x,b,6,?_,?_⟩
    · apply mul_left_cancel₀ h2
      linear_combination eq
    · rw [show 4*x+b*6=2*(2*x+3*b) by ring,X]
      exact mul_ne_zero h2 ha

theorem prime_simple (p n : ℕ) (hp : p.Prime) :
    ∃ x y z : ℕ, Nat.ModEq p (2*x^2+5*y^2+9*z^2+x*y*z) (12*n+5) ∧
      (4*(x:ZMod p)+y*z) ≠ 0 := by
  by_cases h : p=2
  · subst p
    exact ⟨1,1,1,by unfold Nat.ModEq; omega,by decide⟩
  by_cases h' : p=3
  · subst p
    exact ⟨1,0,2,by unfold Nat.ModEq; omega,by decide⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hpos := hp.two_le
    exact_mod_cast (show ((2:ℕ):ZMod p) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    have hpos := hp.two_le
    exact_mod_cast (show ((3:ℕ):ZMod p) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨x,y,z,eq,nonzero⟩ := prime_large p (12*n+5) h2 h3
  refine ⟨x.val,y.val,z.val,?_,?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using eq
  · simpa only [ZMod.natCast_zmod_val]

end SunLocal

namespace SunLocal

-- Adapted from the simple-root argument in lift_one, here for an arbitrary
-- quadratic with leading coefficient two, and arbitrary starting residue.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a401478.R1.H1.lean#L87-L137 (via LTS Wiki)
lemma lift_quadratic {p b c x n : ℕ} [Fact p.Prime]
    (hd : 4*(x : ZMod p)+b ≠ 0) (hbase : Nat.ModEq p (2*x^2+b*x+c) n) (k : ℕ) :
    ∃ a : ℕ, Nat.ModEq (p^k) (2*a^2+b*a+c) n ∧ 4*(a : ZMod p)+b ≠ 0 := by
  induction k with
  | zero => exact ⟨x, by simp [Nat.ModEq,Nat.mod_one],hd⟩
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      exact ⟨x,by simpa using hbase,hd⟩
    obtain ⟨a,ha,da⟩ := ih
    obtain ⟨v,hv⟩ := dvd_pow_self p hk
    have q : (p:ℤ)^k=(p:ℤ)*v := by exact_mod_cast hv
    obtain ⟨err,he⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ha)
    push_cast at he
    let j := ((err:ZMod p)/(4*(a:ZMod p)+b)).val
    have corr : ((err-(j:ℤ)*(4*a+b):ℤ):ZMod p)=0 := by
      push_cast
      rw [show (j:ZMod p)=(err:ZMod p)/(4*(a:ZMod p)+b) from ZMod.natCast_zmod_val _]
      rw [div_mul_cancel₀ _ da,sub_self]
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp corr
    refine ⟨a+p^k*j,?_,?_⟩
    · apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      refine ⟨r-2*(v:ℤ)*j^2,?_⟩
      push_cast
      rw [pow_succ]
      linear_combination he + (p:ℤ)^k*hr - 2*(p:ℤ)^k*(j:ℤ)^2*q
    · rw [hv]
      simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using da

end SunLocal

namespace SunLocal

theorem prime_power (n p k : ℕ) (hp : p.Prime) :
    ∃ x y z : ℕ, Nat.ModEq (p^k) (2*x^2+5*y^2+9*z^2+x*y*z) (12*n+5) ∧
      (4*x+y*z).Coprime (p^k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,z,eq,nonzero⟩ := prime_simple p n hp
  have E (w : ℕ) : 2*w^2+5*y^2+9*z^2+w*y*z = 2*w^2+y*z*w+(5*y^2+9*z^2) := by ring
  rw [E] at eq
  rw [← Nat.cast_mul] at nonzero
  obtain ⟨w,ew,hw⟩ := lift_quadratic nonzero eq k
  refine ⟨w,y,z,by rwa [E],Nat.Coprime.pow_right _ ?_⟩
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
  push_cast at hw ⊢
  exact hw

lemma transport {x y z a b c n m : ℕ}
    (hx : Nat.ModEq m x a) (hy : Nat.ModEq m y b) (hz : Nat.ModEq m z c)
    (e : Nat.ModEq m (2*a^2+5*b^2+9*c^2+a*b*c) (12*n+5))
    (h : (4*a+b*c).Coprime m) :
    Nat.ModEq m (2*x^2+5*y^2+9*z^2+x*y*z) (12*n+5) ∧ (4*x+y*z).Coprime m := by
  constructor
  · exact ((((hx.pow 2).mul_left 2).add ((hy.pow 2).mul_left 5)).add
      ((hz.pow 2).mul_left 9) |>.add ((hx.mul hy).mul hz)).trans e
  · rw [Nat.coprime_iff_gcd_eq_one,((hx.mul_left 4).add (hy.mul hz)).gcd_eq]
    exact h

theorem all_moduli (n m : ℕ) (hm : 0 < m) :
    ∃ x y z : ℕ, Nat.ModEq m (2*x^2+5*y^2+9*z^2+x*y*z) (12*n+5) ∧
      (4*x+y*z).Coprime m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact prime_power n p k hp
  | coprime a b ha hb cop qa qb =>
    obtain ⟨u,v,w,e1,h1⟩ := qa (by omega)
    obtain ⟨r,s,t,e2,h2⟩ := qb (by omega)
    obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder cop u r
    obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder cop v s
    obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder cop w t
    obtain ⟨f1,c1⟩ := transport hx hy hz e1 h1
    obtain ⟨f2,c2⟩ := transport hx' hy' hz' e2 h2
    exact ⟨x,y,z,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨f1,f2⟩,c1.mul_right c2⟩

/-- All positive moduli have arbitrarily large positive triples with invertible
x-derivative, even on the part left over by the three coordinate planes. -/
theorem local_positive (n m B : ℕ) (hm : 0 < m) :
    ∃ x y z : ℕ, B < x ∧ B < y ∧ B < z ∧
      Nat.ModEq m (2*x^2+5*y^2+9*z^2+x*y*z) (12*n+5) ∧ (4*x+y*z).Coprime m := by
  obtain ⟨a,b,c,e,h⟩ := all_moduli n m hm
  have big : B+1 ≤ m*(B+1) := Nat.le_mul_of_pos_left _ hm
  refine ⟨m*(B+1)+a,m*(B+1)+b,m*(B+1)+c,by omega,by omega,by omega,?_⟩
  exact transport Nat.ModEq.modulus_mul_add Nat.ModEq.modulus_mul_add
    Nat.ModEq.modulus_mul_add e h

end SunLocal
