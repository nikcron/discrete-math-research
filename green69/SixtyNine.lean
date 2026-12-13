import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-!
# 69 points for Green 69

This file proves an explicit result on the sharp constant in the question.
It does not assume the qualitative conjecture or any lemma from a solution.
The main statements are Orchard69.sixty_nine and Orchard69.finite_loss.

The two-thirds density example is the union of groups of sizes 54 and 24
with nine common points. This interpretation motivates the data only.
The proof starts from three isolated real roots. A norm bound in a field
of degree at most 36 turns integer enclosures into exact zero tests.
Kernel computation then verifies the slope lists and the cubic count.

The question of additive loss and the first-order proportion are from
Nempnett Thrubwell, Collinear triples, cubic curves and visibility Ramsey,
Hexagon 2612.01655v1, section 14 and appendix A.4. The construction and
its finite check here use a different pair of cubics. See Nine-points.pdf
and Sixty-nine.pdf for the two mathematical arguments.

The import is pinned at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

/- ## 1. Separation of algebraic integers by their conjugates -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

/-- An integral real element of controlled house in a particular number field. -/
structure Field69 where
  K : Type
  [fld : Field K]
  [nf : NumberField K]
  rank : Module.finrank ℚ K ≤ 36
  emb : K →+* ℝ

instance field69_field (F : Field69) : Field F.K := F.fld
instance field69_number (F : Field69) : NumberField F.K := F.nf

def Height (F : Field69) (x B : ℝ) : Prop :=
  ∃ z : F.K, F.emb z = x ∧ IsIntegral ℤ z ∧ ∀ φ : F.K →+* ℂ, ‖φ z‖ ≤ B

variable {F : Field69} {x y B C : ℝ}

lemma Height.abs (h : Height F x B) : |x| ≤ B := by
  obtain ⟨z,rfl,_,a⟩ := h
  simpa only [RingHom.comp_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs]
    using a (Complex.ofRealHom.comp F.emb)

lemma Height.nonneg (h : Height F x B) : 0 ≤ B := (abs_nonneg _).trans h.abs

lemma Height.mono (h : Height F x B) (e : B ≤ C) : Height F x C := by
  obtain ⟨z,a,b,t⟩ := h
  exact ⟨z,a,b,fun φ => (t φ).trans e⟩

lemma Height.add (h : Height F x B) (g : Height F y C) : Height F (x+y) (B+C) := by
  obtain ⟨z,rfl,iz,bz⟩ := h
  obtain ⟨w,rfl,iw,bw⟩ := g
  refine ⟨z+w,map_add ..,iz.add iw,?_⟩
  intro φ
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (bz φ) (bw φ))

lemma Height.sub (h : Height F x B) (g : Height F y C) : Height F (x-y) (B+C) := by
  obtain ⟨z,rfl,iz,bz⟩ := h
  obtain ⟨w,rfl,iw,bw⟩ := g
  refine ⟨z-w,map_sub ..,iz.sub iw,?_⟩
  intro φ
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (bz φ) (bw φ))

lemma Height.mul (h : Height F x B) (g : Height F y C) : Height F (x*y) (B*C) := by
  have bn := h.nonneg
  obtain ⟨z,rfl,iz,bz⟩ := h
  obtain ⟨w,rfl,iw,bw⟩ := g
  refine ⟨z*w,map_mul ..,iz.mul iw,?_⟩
  intro φ
  rw [map_mul,norm_mul]
  exact mul_le_mul (bz φ) (bw φ) (norm_nonneg _) bn

lemma Height.scalar (F : Field69) (z : ℤ) : Height F z |(z:ℝ)| := by
  refine ⟨z,map_intCast ..,isIntegral_intCast _,?_⟩
  intro φ
  simp [Complex.norm_intCast]

lemma Height.gap (h : Height F x B) (hb : 1 ≤ B) (hx : x ≠ 0) : 1 ≤ |x| * B^35 := by
  classical
  obtain ⟨z,rfl,iz,bz⟩ := h
  have nz : z ≠ 0 := fun e => hx (by rw [e,map_zero])
  have wh : house z ≤ B := by
    rw [house_eq_sup']
    obtain ⟨φ,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F.K →+* ℂ => ‖φ z‖₊)
    rw [e]
    exact bz φ
  have w := norm_norm_le_norm_mul_house_pow z (Complex.ofRealHom.comp F.emb)
  rw [RingHom.comp_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs] at w
  have pn : house z ^ (Module.finrank ℚ F.K - 1) ≤ B^35 :=
    (pow_le_pow_left₀ (house_nonneg _) wh _).trans (pow_le_pow_right₀ hb (by have := F.rank; omega))
  refine le_trans ?_ (w.trans (mul_le_mul_of_nonneg_left pn (abs_nonneg _)))
  obtain ⟨r,er⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ iz)
  have ne : r ≠ 0 := fun v => (Algebra.norm_ne_zero_iff.mpr nz) (by rw [← er,v,map_zero])
  rw [← er]
  change 1 ≤ ‖(r:ℚ)‖
  rw [← Rat.norm_cast_real,Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs ne

end Orchard69
end

/- ## 2. A number field of degree at most 36 -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

variable {R : Type} [CommRing R]

def quart (a w : R) :=
  w^4+((2*a^2-4*a-4)*w^3+(6*a^2-9*a-12)*w^2+(48-12*a^2)*w+(102+12*a-33*a^2))

def nine (b : R) :=
  b^9-(9*b^7-27*b^5+30*b^3-9*b+1)

lemma nine_eq (b : R) : nine b = (b^3-3*b)^3-3*(b^3-3*b)-1 := by unfold nine; ring

lemma nine_monic : (nine (X : R[X])).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt (degree_le_of_natDegree_le (n:=7) ?_)
  · norm_cast
  compute_degree!

lemma quart_monic (a : R) : (quart (C a) (X : R[X])).Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_le_of_natDegree_le (n:=3) ?_)
  · norm_cast
  compute_degree!

lemma nine_degree : (nine (X : R[X])).natDegree ≤ 9 := by unfold nine; compute_degree!
lemma quart_degree (a : R) : (quart (C a) (X : R[X])).natDegree ≤ 4 := by unfold quart; compute_degree!

variable {L : Type} [Field L]

lemma nine_annihilates [Algebra R L] {b : L} (h : nine b=0) :
    aeval b (nine (X:R[X])) = 0 := by
  simpa [map_ofNat,nine] using h

lemma quart_annihilates [Algebra R L] {a : R} {w : L}
    (h : quart (algebraMap R L a) w=0) :
    aeval w (quart (C a) (X:R[X]))=0 := by
  simpa [map_ofNat,quart] using h

lemma quart_int {a w : L} (ia : IsIntegral ℤ a) (h : quart a w = 0) : IsIntegral ℤ w := by
  let A := integralClosure ℤ L
  let a' : A := ⟨a,ia⟩
  have int : IsIntegral A w :=
    ⟨quart (C a') X,quart_monic a',quart_annihilates (a:=a') h⟩
  exact isIntegral_trans w int

lemma tower_rank (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L]
    [Algebra E L] (h : Module.finrank ℚ E ≤ 9) (j : Module.finrank E L ≤ 4) :
    Module.finrank ℚ L ≤ 36 := by
  rw [← Module.finrank_mul_finrank ℚ E L]
  exact Nat.mul_le_mul h j

lemma build_field (a b w : ℝ) (ra : a^3-3*a-1=0) (rb : b^3-3*b=a)
    (rw : quart a w=0) :
    ∃ (F : Field69) (A B W : F.K), F.emb A=a ∧ F.emb B=b ∧ F.emb W=w ∧
      IsIntegral ℤ A ∧ IsIntegral ℤ B ∧ IsIntegral ℤ W := by
  have r : nine b=0 := by rw [nine_eq,rb,ra]
  have ib : IsIntegral ℚ b := ⟨nine X,nine_monic,nine_annihilates r⟩
  let E := ℚ⟮b⟯
  let : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional ib
  let : NumberField E := NumberField.mk
  have de : Module.finrank ℚ E ≤ 9 := by
    rw [IntermediateField.adjoin.finrank ib]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ b (nine_annihilates r)) nine_monic.ne_zero).trans
      nine_degree
  let b₀ : E := IntermediateField.AdjoinSimple.gen ℚ b
  let a₀ : E := b₀^3-3*b₀
  have aeq : algebraMap E ℝ a₀ = a := by
    unfold a₀
    rw [map_sub,map_pow,map_mul,map_ofNat]
    exact rb
  have i : aeval w (quart (C a₀) X)=0 := quart_annihilates (by rw [aeq]; exact rw)
  have iw : IsIntegral E w := ⟨quart (C a₀) X,quart_monic _,i⟩
  let M := E⟮w⟯
  let : FiniteDimensional E M := IntermediateField.adjoin.finiteDimensional iw
  let : NumberField M := NumberField.of_module_finite E M
  have dm : Module.finrank E M ≤ 4 := by
    rw [IntermediateField.adjoin.finrank iw]
    exact (natDegree_le_of_dvd (minpoly.dvd E w i) (quart_monic _).ne_zero).trans
      (quart_degree _)
  have bound := tower_rank E M de dm
  let f : M →+* ℝ := M.val.toRingHom
  let W : M := IntermediateField.AdjoinSimple.gen E w
  let B : M := algebraMap E M b₀
  let A : M := B^3-3*B
  have hb : f B = b := rfl
  have hw : f W = w := rfl
  have ha : f A = a := by unfold A; rw [map_sub,map_pow,map_mul,map_ofNat,hb,rb]
  have rb' : nine B=0 := by
    apply f.injective
    simpa [map_ofNat,nine,hb] using r
  have ib' : IsIntegral ℤ B := ⟨nine X,nine_monic,nine_annihilates rb'⟩
  have ia' : IsIntegral ℤ A := (ib'.pow 3).sub ((by exact_mod_cast isIntegral_intCast (R:=ℤ) (B:=M) (3:ℤ) : IsIntegral ℤ (3:M)).mul ib')
  have rw' : quart A W=0 := by
    apply f.injective
    simpa [map_ofNat,quart,ha,hw] using rw
  exact ⟨{K:=M,rank:=bound,emb:=f},A,B,W,ha,hb,hw,ia',ib',quart_int ia' rw'⟩

end Orchard69
end

/- ## 3. Uniform bounds on the conjugates -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

lemma cube_bound (a b : ℂ) (h : b^3-3*b=a) (q : ‖a‖ ≤ 4) : ‖b‖ ≤ 4 := by
  have t := norm_add_le a (3*b)
  rw [← eq_add_of_sub_eq h,norm_pow,norm_mul] at t
  norm_num at t
  by_contra! p
  nlinarith only [t,p,q,mul_lt_mul_of_pos_left
    (show (16:ℝ) < ‖b‖^2 by nlinarith) (show 0 < ‖b‖ by linarith)]

lemma four_bound (a w : ℂ) (h : quart a w = 0) (p : ‖a‖ ≤ 4) : ‖w‖ ≤ 2048 := by
  let c := 2*a^2-4*a-4
  let d := 6*a^2-9*a-12
  let e := 48-12*a^2
  let f := 102+12*a-33*a^2
  have t : ‖a‖^2 ≤ 16 := by nlinarith [norm_nonneg a]
  have hc : ‖c‖ ≤ 52 := by
    apply (norm_sub_le ..).trans
    apply (add_le_add_left (norm_sub_le ..) _).trans
    norm_num [norm_mul,norm_pow]
    linarith
  have hd : ‖d‖ ≤ 144 := by
    apply (norm_sub_le ..).trans
    apply (add_le_add_left (norm_sub_le ..) _).trans
    norm_num [norm_mul,norm_pow]
    linarith
  have he : ‖e‖ ≤ 240 := by
    apply (norm_sub_le ..).trans
    norm_num [norm_mul,norm_pow]
    linarith
  have hf : ‖f‖ ≤ 678 := by
    apply (norm_sub_le ..).trans
    apply (add_le_add_left (norm_add_le ..) _).trans
    norm_num [norm_mul,norm_pow]
    linarith
  change w^4+(c*w^3+d*w^2+e*w+f)=0 at h
  by_contra! q
  have one : 1 ≤ ‖w‖ := by linarith
  have h4 : ‖w‖^4 ≤ (52 + 144 + 240 + 678) * ‖w‖^3 := by
    rw [← norm_pow,eq_neg_of_add_eq_zero_left h,norm_neg]
    apply (norm_add_le ..).trans
    apply (add_le_add_left (norm_add_le ..) _).trans
    apply (add_le_add_left (add_le_add_left (norm_add_le ..) _) _).trans
    simp only [norm_mul,norm_pow,add_mul]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul hc le_rfl (by positivity) (by norm_num))
      (mul_le_mul hd (pow_le_pow_right₀ one (by decide : 2 ≤ 3)) (by positivity) (by norm_num)))
      (mul_le_mul he (le_self_pow₀ one (by decide : 3 ≠ 0)) (norm_nonneg _) (by norm_num)))
      (hf.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one)))
  have diff : ‖w‖^4 > (52 + 144 + 240 + 678) * ‖w‖^3 := by
    rw [show ‖w‖^4 = ‖w‖ * ‖w‖^3 from pow_succ' _ 3]
    exact mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
  exact h4.not_gt diff

theorem number_bounds (a b w : ℝ) (ra : a^3-3*a-1=0) (rb : b^3-3*b=a)
    (rw : quart a w=0) :
    ∃ F : Field69, Height F a 4 ∧ Height F b 4 ∧ Height F w 2048 := by
  obtain ⟨F,A,B,W,ha,hb,hw,ia,ib,iw⟩ := build_field a b w ra rb rw
  have ra' : A^3-3*A-1=0 := F.emb.injective (by simpa [map_ofNat,ha] using ra)
  have rb' : B^3-3*B=A := F.emb.injective (by simpa [map_ofNat,ha,hb] using rb)
  have rw' : quart A W=0 := F.emb.injective (by simpa [quart,map_ofNat,ha,hw] using rw)
  have bd (φ : F.K →+* ℂ) : ‖φ A‖ ≤ 4 := by
    refine cube_bound 1 _ ?_ (by norm_num)
    simpa [map_ofNat] using congrArg φ (sub_eq_zero.mp ra')
  refine ⟨F,⟨A,ha,ia,bd⟩,⟨B,hb,ib,?_⟩,⟨W,hw,iw,?_⟩⟩
  · intro φ
    exact cube_bound (φ A) _ (by simpa [map_ofNat] using congrArg φ rb') (bd φ)
  intro φ
  exact four_bound (φ A) _ (by simpa [quart,map_ofNat] using congrArg φ rw') (bd φ)

end Orchard69
end

/- ## 4. Enclosures for polynomial expressions -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

/-- Digits used for the configuration. -/
def unit69 : ℕ := (2^128)^64
def budget : ℕ := 2^220

lemma unit_base : (1:ℝ) ≤ unit69 := by
  exact_mod_cast (show 1 ≤ unit69 by decide +kernel)

lemma unit_pos : (0:ℝ) < unit69 := zero_lt_one.trans_le unit_base

lemma budget_base : (1:ℝ) ≤ budget := by
  exact_mod_cast (show 1 ≤ budget by decide +kernel)

lemma budget_room : (2:ℝ)*budget*budget^35 < unit69 := by
  exact_mod_cast (show 2*budget*budget^35 < unit69 by decide +kernel)

/-- The integer m approximates the real number x at scale unit69^(d+1).
The error and the house both have budget B. -/
structure Est (F : Field69) (d : ℕ) (x : ℝ) (m : ℤ) (B : ℕ) : Prop where
  height : Height F x B
  error : |(unit69:ℝ)^(d+1)*x-(m:ℝ)| ≤ (unit69:ℝ)^d * B

variable {F : Field69} {d e : ℕ} {x y : ℝ} {m n : ℤ} {B C : ℕ}

lemma Est.mono (h : Est F d x m B) (le : B ≤ C) : Est F d x m C :=
  ⟨h.height.mono (by exact_mod_cast le),
    h.error.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (pow_nonneg unit_pos.le _))⟩

lemma Est.add (h : Est F d x m B) (g : Est F d y n C) : Est F d (x+y) (m+n) (B+C) := by
  refine ⟨by rw [Nat.cast_add]; exact h.height.add g.height,?_⟩
  rw [Int.cast_add,Nat.cast_add,mul_add,add_sub_add_comm,mul_add]
  exact (abs_add_le ..).trans (add_le_add h.error g.error)

lemma Est.sub (h : Est F d x m B) (g : Est F d y n C) : Est F d (x-y) (m-n) (B+C) := by
  refine ⟨by rw [Nat.cast_add]; exact h.height.sub g.height,?_⟩
  rw [Int.cast_sub,Nat.cast_add,mul_sub,sub_sub_sub_comm,mul_add]
  exact (abs_sub ..).trans (add_le_add h.error g.error)

lemma Est.size (h : Est F d x m B) : |(m:ℝ)| ≤ 2*(unit69:ℝ)^(d+1)*B := by
  have hh : (unit69:ℝ)^d ≤ (unit69:ℝ)^(d+1) :=
    pow_le_pow_right₀ unit_base (Nat.le_succ d)
  have he := (abs_sub_le (m:ℝ) ((unit69:ℝ)^(d+1)*x) 0)
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,abs_of_nonneg (pow_nonneg unit_pos.le (d+1))] at he
  refine he.trans ?_
  rw [show (2:ℝ) * (unit69:ℝ)^(d+1) * B =
    (unit69:ℝ)^(d+1)*B + (unit69:ℝ)^(d+1)*B by ring]
  exact add_le_add (h.error.trans (by gcongr)) (mul_le_mul_of_nonneg_left h.height.abs (by positivity))

lemma Est.mul (h : Est F d x m B) (g : Est F e y n C) :
    Est F (d+e+1) (x*y) (m*n) (3*B*C) := by
  refine ⟨?_,?_⟩
  · have le : B*C ≤ 3*B*C := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
    apply Height.mono _ (Nat.cast_le.mpr le)
    rw [Nat.cast_mul]
    exact h.height.mul g.height
  have h₁ := mul_le_mul h.error (mul_le_mul_of_nonneg_left g.height.abs
    (pow_nonneg unit_pos.le (e+1)))
    (by positivity) (by positivity)
  have h₂ := mul_le_mul h.size g.error (by positivity) (by positivity)
  rw [Int.cast_mul]
  rw [show (unit69:ℝ)^(d+e+1+1)*(x*y)-(m:ℝ)*n =
    ((unit69:ℝ)^(d+1)*x-m)*((unit69:ℝ)^(e+1)*y) +
      (m:ℝ)*((unit69:ℝ)^(e+1)*y-n) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul ((unit69:ℝ)^(e+1)),abs_of_nonneg (pow_nonneg unit_pos.le (e+1)),
    abs_mul (m:ℝ)]
  apply (add_le_add h₁ h₂).trans
  push_cast
  exact le_of_eq (by ring)

end Orchard69
end

/- ## 5. Rounding and exact tests of zero and sign -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

variable {F : Field69} {d e : ℕ} {x y : ℝ} {m n : ℤ} {B C : ℕ}

lemma Est.intMul (z : ℤ) (h : Est F d x m B) :
    Est F d ((z:ℝ)*x) (z*m) (z.natAbs*B) := by
  have hz : (z.natAbs:ℝ)=|(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  refine ⟨?_,?_⟩
  · rw [Nat.cast_mul,hz]
    exact (Height.scalar _ _).mul h.height
  rw [Int.cast_mul, ← mul_left_comm (z:ℝ), ← mul_sub, abs_mul,Nat.cast_mul,hz,
      mul_left_comm _ |(z:ℝ)|]
  exact mul_le_mul_of_nonneg_left h.error (abs_nonneg _)

lemma Est.zero (F : Field69) (d : ℕ) : Est F d 0 0 0 := by
  refine ⟨?_,by simp⟩
  simpa using Height.scalar F 0

lemma Est.one (F : Field69) : Est F 0 1 unit69 1 := by
  refine ⟨?_,by simp⟩
  simpa using Height.scalar F 1

lemma Est.down (h : Est F 1 x m B) : Est F 0 x (m/unit69) (B+1) := by
  refine ⟨h.height.mono (Nat.cast_le.mpr (Nat.le_succ _)),?_⟩
  have pos : (0:ℤ) < unit69 := by exact_mod_cast unit_pos
  have rem : |(m:ℝ)-(unit69:ℝ)*(↑(m/(unit69:ℤ)):ℝ)| ≤ unit69 := by
    have hu := (Int.emod_lt_of_pos m pos).le
    have hl := Int.emod_nonneg m pos.ne'
    have v : |m-(unit69:ℤ)*(m/unit69)| ≤ (unit69:ℤ) := by
      rw [← Int.emod_def,abs_of_nonneg hl]
      exact hu
    exact_mod_cast v
  rw [zero_add,pow_one,pow_zero,one_mul,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_left _ unit_pos
  rw [← abs_of_pos unit_pos,← abs_mul,abs_of_pos unit_pos,mul_sub,←mul_assoc,
    ←sq, mul_add,mul_one]
  exact (abs_sub_le _ (m:ℝ) _).trans (add_le_add (by simpa only [pow_one] using h.error) rem)

lemma Est.times (h : Est F 0 x m B) (g : Est F 0 y n C) :
    Est F 0 (x*y) (m*n/unit69) (3*B*C+1) :=
  (h.mul g).down

def width (d : ℕ) : ℤ := (unit69:ℤ)^d * budget
def low (d : ℕ) (m : ℤ) : Bool := decide (m < -width d)
def high (d : ℕ) (m : ℤ) : Bool := decide (width d < m)
def near (d : ℕ) (m : ℤ) : Bool := !low d m && !high d m

theorem Est.pos (h : Est F d x m budget) (p : high d m=true) : 0 < x := by
  have a : (unit69:ℝ)^d*budget < m := by
    unfold high width at p
    exact_mod_cast of_decide_eq_true p
  have u := (abs_le.mp h.error).1
  apply pos_of_mul_pos_right _ (pow_nonneg unit_pos.le (d+1))
  linarith

theorem Est.neg (h : Est F d x m budget) (p : low d m=true) : x < 0 := by
  have a : (m:ℝ) < -((unit69:ℝ)^d*budget) := by
    unfold low width at p
    exact_mod_cast of_decide_eq_true p
  have u := (abs_le.mp h.error).2
  apply neg_of_mul_neg_right _ (pow_nonneg unit_pos.le (d+1))
  linarith

theorem Est.eq_zero (h : Est F d x m budget) (p : near d m=true) : x=0 := by
  have a : |(m:ℝ)| ≤ (unit69:ℝ)^d*budget := by
    have b : |m| ≤ width d := by
      simpa only [near,low,high,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
        not_lt,abs_le] using p
    unfold width at b
    exact_mod_cast b
  have c := (abs_sub_abs_le_abs_sub ((unit69:ℝ)^(d+1)*x) (m:ℝ)).trans h.error
  rw [abs_mul,abs_of_pos (pow_pos unit_pos _)] at c
  have little : (unit69:ℝ)*|x| ≤ 2*budget := by
    apply le_of_mul_le_mul_left _ (pow_pos unit_pos d)
    rw [← mul_assoc,← pow_succ]
    linarith only [c,a]
  by_contra v
  have big := h.height.gap budget_base v
  have z := mul_le_mul_of_nonneg_left big unit_pos.le
  rw [mul_one,←mul_assoc] at z
  exact budget_room.not_ge (z.trans (mul_le_mul_of_nonneg_right little (pow_nonneg (Nat.cast_nonneg _) _)))

end Orchard69
end

/- ## 6. Existence of algebraic inputs by the intermediate value theorem -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

variable {R : Type} [CommRing R]

def cube (q x y : R) := x^3 - 3*x*q^2 - y*q^2
def qtwo (q w : R) := 2*w^3+6*w^2*q-12*w*q^2-33*q^3
def qone (q w : R) := -4*w^3*q-9*w^2*q^2+12*q^4
def part (q w r s : R) :=
  qtwo q w * r^2 + qone q w * s + (w^4*q-4*w^3*q^2-12*w^2*q^3+48*w*q^4+102*q^5)

lemma cube_real (q x y : ℤ) :
    cube (q:ℝ) x y = ↑(cube q x y) := by unfold cube; push_cast; rfl

lemma two_real (q x : ℤ) :
    qtwo (q:ℝ) x = ↑(qtwo q x) := by unfold qtwo; push_cast; rfl

lemma one_real (q x : ℤ) :
    qone (q:ℝ) x = ↑(qone q x) := by unfold qone; push_cast; rfl

lemma part_real (q x r s : ℤ) :
    part (q:ℝ) x r s = ↑(part q x r s) := by unfold part qone qtwo; push_cast; rfl

lemma cube_eval {q : ℝ} (p : 0 < q) (x y : ℝ) :
    cube q x y = q^3 * ((x/q)^3-3*(x/q)-y/q) := by
  unfold cube
  field_simp

lemma part_eval {q : ℝ} (p : 0 < q) (x y : ℝ) :
    part q x y y = q^5 * quart (y/q) (x/q) := by
  unfold part qone qtwo quart
  field_simp
  ring

/-- All input intervals are given in units of the last binary place. -/
def root_ok (q a b w : ℤ) : Bool :=
  decide (0 < a-1) &&
  decide (cube q (a-1) q < 0) && decide (0 < cube q (a+1) q) &&
  decide (cube q (b-2) (a-1) < 0) && decide (0 < cube q (b+2) (a+1)) &&
  decide (qtwo q (w-512) < 0) && decide (0 < qone q (w-512)) &&
  decide (qtwo q (w+512) < 0) && decide (0 < qone q (w+512)) &&
  decide (part q (w-512) (a-1) (a+1) < 0) &&
  decide (0 < part q (w+512) (a+1) (a-1))

lemma part_upper {q w r s z : ℝ} (t : qtwo q w < 0) (o : 0 < qone q w)
    (rp : 0 ≤ r) (lo : r ≤ z) (hi : z ≤ s) :
    part q w z z ≤ part q w r s := by
  unfold part
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ rp lo 2) t.le) (mul_le_mul_of_nonneg_left hi o.le)) _

lemma part_lower {q w r s z : ℝ} (t : qtwo q w < 0) (o : 0 < qone q w)
    (rp : 0 ≤ r) (lo : r ≤ z) (hi : z ≤ s) :
    part q w s r ≤ part q w z z := by
  unfold part
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (rp.trans lo) hi 2) t.le) (mul_le_mul_of_nonneg_left lo o.le)) _

lemma cube_anti {q x r s : ℝ} (h : r ≤ s) : cube q x s ≤ cube q x r := by
  unfold cube
  gcongr

lemma cube_signs (q x r s : ℝ) (rs : r ≤ s)
    (neg : cube q r x ≤ 0) (pos : 0 ≤ cube q s x) :
    ∃ z ∈ Set.Icc r s, cube q z x=0 := by
  have ct : Continuous (fun z => cube q z x) := by unfold cube; fun_prop
  exact intermediate_value_Icc rs ct.continuousOn ⟨neg,pos⟩

lemma quart_signs (q x r s : ℝ) (rs : r ≤ s)
    (neg : part q r x x ≤ 0) (pos : 0 ≤ part q s x x) :
    ∃ z ∈ Set.Icc r s, part q z x x=0 := by
  have ct : Continuous (fun z => part q z x x) := by unfold part qone qtwo; fun_prop
  exact intermediate_value_Icc rs ct.continuousOn ⟨neg,pos⟩

lemma as_root {q : ℝ} (p : 0 < q) {x z : ℝ} (eq : cube q z x=0) :
    (z/q)^3-3*(z/q)=x/q := by
  rw [cube_eval p] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pow_pos p _).ne')

lemma close_root {q z : ℝ} (p : 0 < q) (i j : ℤ)
    (h : z ∈ Set.Icc (↑(i-j):ℝ) (↑(i+j):ℝ)) :
    |q*(z/q)-i| ≤ (j:ℝ) := by
  rw [mul_div_cancel₀ _ p.ne']
  rcases h with ⟨hl,hu⟩
  rw [Int.cast_sub] at hl
  rw [Int.cast_add] at hu
  rw [abs_le]
  constructor <;> linarith

theorem solve_inputs (q a b w : ℤ) (p : 0 < (q:ℝ)) (h : root_ok q a b w=true) :
    ∃ (A B W : ℝ), A^3-3*A-1=0 ∧ B^3-3*B=A ∧ quart A W=0 ∧
      |(q:ℝ)*A-a| ≤ 1 ∧ |(q:ℝ)*B-b| ≤ 2 ∧ |(q:ℝ)*W-w| ≤ 512 := by
  simp only [root_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,ha⟩,ha'⟩,hb⟩,hb'⟩,u⟩,v⟩,r⟩,s⟩,hw⟩,hw'⟩ := h
  obtain ⟨A,hA,h1⟩ := cube_signs q q (↑(a-1):ℝ) ↑(a+1)
    (by push_cast; linarith) (by rw [cube_real];exact_mod_cast ha.le)
      (by rw [cube_real];exact_mod_cast ha'.le)
  obtain ⟨B,hB,h2⟩ := cube_signs q A (↑(b-2):ℝ) ↑(b+2)
    (by push_cast; linarith)
    ((cube_anti hA.1).trans (by rw [cube_real];exact_mod_cast hb.le))
    (le_trans (by rw [cube_real];exact_mod_cast hb'.le) (cube_anti hA.2))
  have sp : 0 ≤ (↑(a-1):ℝ) := by exact_mod_cast hp.le
  obtain ⟨W,hW,h3⟩ := quart_signs q A (↑(w-512):ℝ) ↑(w+512)
    (by push_cast; linarith)
    ((part_upper (by rw [two_real];exact_mod_cast u) (by rw [one_real];exact_mod_cast v)
      sp hA.1 hA.2).trans (by rw [part_real];exact_mod_cast hw.le))
    (le_trans (by rw [part_real];exact_mod_cast hw'.le)
      (part_lower (by rw [two_real];exact_mod_cast r) (by rw [one_real];exact_mod_cast s)
        sp hA.1 hA.2))
  rw [part_eval p] at h3
  exact ⟨A/q,B/q,W/q,sub_eq_zero.mpr ((as_root p h1).trans (div_self p.ne')),
    as_root p h2,(mul_eq_zero.mp h3).resolve_left (pow_pos p _).ne',
    by simpa using close_root p a 1 hA,by simpa using close_root p b 2 hB,
    by simpa using close_root p w 512 hW⟩

theorem get_roots (a b w : ℤ) (h : root_ok unit69 a b w=true) :
    ∃ (F : Field69) (A B W : ℝ), Est F 0 A a 8 ∧ Est F 0 B b 16 ∧ Est F 0 W w 2048 := by
  obtain ⟨A,B,W,ra,rb,q,u,v,z⟩ := solve_inputs _ _ _ _ (by simpa using unit_pos) h
  obtain ⟨F,i,j,k⟩ := number_bounds A B W ra rb q
  simp only [Int.cast_natCast] at u v z
  exact ⟨F,A,B,W,⟨i.mono (by norm_num),by push_cast;simpa using u.trans (by norm_num : (1:ℝ) ≤ 8)⟩,
    ⟨j.mono (by norm_num),by push_cast;simpa using v.trans (by norm_num : (2:ℝ) ≤ 16)⟩,
    ⟨by simpa using k,by push_cast;simpa using z.trans (by norm_num : (512:ℝ) ≤ 2048)⟩⟩

end Orchard69
end

/- ## 7. The three isolating intervals -/

noncomputable section
namespace Orchard69

def seedA : ℤ := 2049935948355104764602988926924772689273386553828203660183477181199486961955787048347681493749348183512867098949349568425675599544754945512563052948675416289354485730579590444501725693712696268934683561959336480073428304662474867378651377089901961723733298904152973335726792044386557869256090288650224774326102443104479469115023655571317844112877680213509629604836661332217761181513305228463381301219121298792314839693661624215798206649860275863244471708072795833455676920777279213705585093119476584917622748541857784711859858995475294970188777920799351113160453970241516966486252921021928619183369898229315061745780156601155336106154277432698815845438525034193288096979757949079636226883636864517788557448735049132220275815165235193480117139805803877744227257886422430016534093087111602712505029940194568791151931497269249549513852186494415092799753731761860508407032946819081804591481094882626575441338811352252047874648094088800655690665522874077070250091757273725365674750865904989676452121370639128824335737307158513618903353647454909406717502239659024872517849970676475096604152682620821819931478189438504242904100140717511066403946699299423402241639256136293585602325865626924356585407259771877591483261539830814792014397116112807856375130023222879287108801682981397113515448954811859865459024631103124978083848798785869654441732134139000590867927039171366673669277030872594758285044427509590954783956891068028133062073752640589897214503079659154386345102785300594354779017445431311820358350628576857237623129036675787291146290325335457790585344564579721630566267333713576544931986760785414415092970170788852399456311951684981421046813840312233265438862223531710459989750081626246662972438801525280770276752540654915524130210780767656209849108193385921467411893536350732974563236561741776488453740596160145321633932611429522424983335216308123598936161001444475469193910160956881284433471789931934654008328287523298838871395751881114500021723144422135969897750631912822331236675605351753016799457728486543021165676884805097336258893743060054388154769504348738438529645540952962745044386580525880626900275278685676410968810454649928807341186991171876827387569584031524574248855614967729836301691208830168440734836181541456073986999941304776488079559461040848880786156602308446664544003053029005756384212118094788262783948338323075090056132744108621952049293413797455825649185051327952732755682412990281574754879803606332278748888484866970312996707590481194344865
def seedB : ℤ := 2166745773865429573147914202292571118630936437994109276360252606388654735417685328668466474276700450417694241591880344565944613149101408098469699325292061190007414810422222977682467763255371436079764948008814772758180908673680960378481907842260002333003969852889787325885712112661873199055915703602422070742424874002343011079043304027716431528294991004244152685983174410022705087130459092852385971215786137439385721359185133568275619336091663901946220817526171601145640569358135904175787665477214903293803707853095214664124066545949437230384260499216606291020265799451011112838462294929261686329626646035438659910529973880803187354476006473342141779851277815152060485290069410760622682554658924054713819920588392752549045743850967177709210286810034526969138088346976913923843757018118817091493362418831403085204601851729797383344628647736681788877419423194204961979524357258634085073804538821287751337258418953714412615635230201910460163710681753895285494096230350778169278825993238484866551919021867206480907021116700210214322895637435488359989139482807397583987395724180090933003331412423361204666999054213169388851131320921817600503684897911415427779999562160051103992329178011257407222855919068332192796710106786593446534972830989842954890901828220483072733234430174399072299402712752172052275607365084038282979153950400729700375037954708453722000345495241142061067272329102571173648083684208456187357084284796858891253435091817183137294594516785348548946944606741343496168122225218413241644964717895721504863081888725412110757034861922474091687110048820356646153240460845616902726298358225379641505804522111798891260312913560025517960283517421828228740590365346984171342406048305306036701852305072652671240605345872396107815394723332163470073440422663625087659831995832938875400140734144923430377563436954596236502756838434063186919227491206179279608614615556047106186682221069312352581853041262645232561968986349736461237009906248064952845616730313055342025346738713247547367483165317001136799083704352427499522149474066225351202190040416086717192760200666696967487197081671944175537711999876203024078089105750413785994433407181855383701812978381855669280146003695164038153428870073943900445590239417575135990412960891897180290007746106964746314228990990093836821400948550696338983393285851896464048619158240233852573974773638922845492532540754243328109225487515970728211047634578570203540579147112103895263185333087043689567444640977369628940553228549290175301
def seedW : ℤ := (-1127159494202241675621904899420480212327621586648889313379850997633381215018864997361722493732881917363127305837111122612934460203219299641990262006046776450812408292237250540707065723324252150274998355382601924012408566077697677298663519687812272286732822414420340163925023695452312685628320991802923584132264757657592014696170476864901865214893712757317283256711331023135190029445233740556501940655311891547976628795299144360559289544564671565485363497162356705075435349413357137136322280349302960550621173057889768514163145704473119261954198264902223581281620618863262078828299406600324217793856913058975422260217963249054751287263795744548629610423616982052624529371942462433534691427324145843617395141716824508088936092526001240512318918241689723649939434751115514708928951723729778036802816260273718403096405126332287686014896567722807598165326210189107681803024097250012500768462928013610078742704375521782787219622647768014403215559815570522532020858512263766807162686108731176707348167812032420821665729714791576837604610160160975093055565937752810156222863236920631352231867761694412612750049543570782616250239955070634129482316559930243918246667823788705285113411664913013255736283644332386986860231310758491856481498472231123218611804753922828816415390854064940360635608379785420974535167715800846289223822963262036471960155176424350271405511905935653550463630817823679124387310009854628623429483052404128127087131505383356594353389167885537206308128139925390192352375379265819325972388853404436645871436016428260978868087368907774906224555316442871603326211789269806869249495125563159934951587290337384492395543533881996437411624475961156860146888481578263645996563236602356900213878102763345460154285211250608044520519936216661075846341444259939619808521650765037716507906611013151819311464688866846001678198984413452941062032587603764081733863465177726232590953506193642394478425708431130463605423828551252466270721145308144276775212313607188760098300921184880293039249552228232344010959901544186539766078579746706938484526867348684693631099228018130236886808245571550334687109459737355809083583018727368852468249044126152955498498372534389406732633956403972592961104003248974437335907593596671981848475967088935884714467442281489241095331697436531646894831571255827425959888716771708175290195420440607415504350539248237321286592828431548686983304475457667254391462761714028944116735961321238501621935234034043297266289693981698227786023797609882393041)

theorem exact_seeds : root_ok unit69 seedA seedB seedW = true := by
  decide +kernel

end Orchard69
end

/- ## 8. Eighteen monomials and integer linear forms -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

/-- Two lists of factors, giving eighteen monomials. -/
def left {R : Type} (mul : R → R → R) (u a : R) (i : ℕ) :=
  if i=0 then u else if i=1 then a else mul a a

def right {R : Type} (mul : R → R → R) (u b w : R) (i : ℕ) :=
  if i=0 then u else if i=1 then b else if i=2 then mul b b
  else if i=3 then w else if i=4 then mul w w else mul (mul w w) w

def smallMul (x y : ℤ) := x*y / unit69

def bas (a b w : ℝ) (i : ℕ) :=
  right (·*·) 1 b w (i/3) * left (·*·) 1 a (i%3)

def dig (i : ℕ) := smallMul (right smallMul unit69 seedB seedW (i/3))
  (left smallMul unit69 seedA (i%3))

lemma basis_valid : ∃ (F : Field69) (val : ℕ → ℝ), ∀ i, Est F 0 (val i) (dig i) (2^48) := by
  obtain ⟨F,A,B,W,hA,hB,hW⟩ := get_roots _ _ _ exact_seeds
  have lh (j : ℕ) : Est F 0 (left (·*·) 1 A j) (left smallMul unit69 seedA j) 193 := by
    unfold left
    split
    · exact (Est.one _).mono (by decide)
    split
    · exact hA.mono (by decide)
    exact hA.times hA
  have rh (j : ℕ) : Est F 0 (right (·*·) 1 B W j)
      (right smallMul unit69 seedB seedW j) (3*(3*2048*2048+1)*2048+1) := by
    unfold right
    split
    · exact (Est.one _).mono (by decide)
    split
    · exact hB.mono (by decide)
    split
    · exact (hB.times hB).mono (by decide)
    split
    · exact hW.mono (by decide)
    split
    · exact (hW.times hW).mono (by decide)
    exact (hW.times hW).times hW
  exact ⟨F,bas A B W,fun i => ((rh (i/3)).times (lh (i%3))).mono (by decide)⟩

abbrev Code := List (ℤ × ℕ)

def form {R : Type} [Ring R] (v : ℕ → R) : Code → R
  | [] => 0
  | (z,i)::t => (z:R)*v i + form v t

def weight : Code → ℕ
  | [] => 0
  | (z,_)::t => z.natAbs + weight t

lemma form_valid {F : Field69} {v : ℕ → ℝ} (h : ∀ i, Est F 0 (v i) (dig i) (2^48))
    (l : Code) : Est F 0 (form v l) (form dig l) (weight l * 2^48) := by
  induction l with
  | nil => simp only [form,weight,zero_mul]; exact Est.zero ..
  | cons a t ih =>
    obtain ⟨z,i⟩ := a
    rw [form,form,weight,add_mul]
    exact ((h i).intMul z).add ih

structure Vec (R : Type) where
  x : R
  y : R
  z : R

def read {R : Type} [Ring R] (v : ℕ → R) (p : Vec Code) : Vec R :=
  ⟨form v p.x, form v p.y, form v p.z⟩

def goodCode (p : Vec Code) : Bool :=
  decide (weight p.x ≤ 2^16) && decide (weight p.y ≤ 2^16) && decide (weight p.z ≤ 2^16)

def room : ℕ := 2^64

structure Matches (F : Field69) (p : Vec ℝ) (v : Vec ℤ) : Prop where
  x : Est F 0 p.x v.x room
  y : Est F 0 p.y v.y room
  z : Est F 0 p.z v.z room

lemma read_valid {F : Field69} {v : ℕ → ℝ} (h : ∀ i, Est F 0 (v i) (dig i) (2^48))
    (p : Vec Code) (hp : goodCode p=true) : Matches F (read v p) (read dig p) := by
  simp only [goodCode,Bool.and_eq_true,decide_eq_true_eq] at hp
  have c (z : Code) (e : weight z ≤ 2^16) := (form_valid h z).mono (C:=room)
    ((Nat.mul_le_mul_right _ e).trans (by decide))
  exact ⟨c _ hp.1.1,c _ hp.1.2,c _ hp.2⟩

end Orchard69
end

/- ## 9. Homogeneous determinants, the acnodal cubic and slope differences -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

variable {R : Type} [CommRing R] {F : Field69}
variable {p q r : Vec ℝ} {a b c : Vec ℤ}

def det3 (a b c : Vec R) :=
  a.x*(b.y*c.z-b.z*c.y)+a.y*(b.z*c.x-b.x*c.z)+a.z*(b.x*c.y-b.y*c.x)

def turn (a b : Vec R) := (b.x+b.y)*a.z-(a.x+a.y)*b.z

def acnode (p : Vec R) :=
  let u := p.z-2*p.x
  let v := p.x*p.x
  u*(u*u-9*v) - (u*u+3*v)*p.y

lemma Est.natMul {d B : ℕ} {x : ℝ} {m : ℤ} (k : ℕ) (h : Est F d x m B) :
    Est F d ((k:ℝ)*x) (k*m) (k*B) := by
  simpa only [Int.cast_natCast,Int.natAbs_natCast] using h.intMul k

lemma z_valid (h : Matches F p a) : Est F 0 p.z a.z budget :=
  h.z.mono (by decide)

lemma det_valid (h : Matches F p a) (i : Matches F q b) (j : Matches F r c) :
    Est F 2 (det3 p q r) (det3 a b c) budget := by
  have x := h.x.mul ((i.y.mul j.z).sub (i.z.mul j.y))
  have y := h.y.mul ((i.z.mul j.x).sub (i.x.mul j.z))
  have z := h.z.mul ((i.x.mul j.y).sub (i.y.mul j.x))
  exact ((x.add y).add z).mono (by decide)

lemma turn_valid (h : Matches F p a) (i : Matches F q b) :
    Est F 1 (turn p q) (turn a b) budget :=
  (((i.x.add i.y).mul h.z).sub ((h.x.add h.y).mul i.z)).mono (by decide)

lemma curve_valid (h : Matches F p a) : Est F 2 (acnode p) (acnode a) budget := by
  have u := h.z.sub (h.x.natMul 2)
  have v := h.x.mul h.x
  have u2 := u.mul u
  have e := ((u.mul (u2.sub (v.natMul 9))).sub ((u2.add (v.natMul 3)).mul h.y)).mono
    (C:=budget) (by decide)
  simpa only [Nat.cast_ofNat,acnode] using e

def Vec.pt (p : Vec ℝ) : ℝ × ℝ := (p.x/p.z,p.y/p.z)
abbrev Pt := ℝ × ℝ

def coord (p : Pt) := p.1 + p.2
def slope (p q : Pt) := (q.2-p.2)/(coord q - coord p)
def diff (p q r : Pt) :=
  (coord q-coord p)*(r.2-p.2) - (coord r-coord p)*(q.2-p.2)

lemma turn_pos (hp : 0 < p.z) (hq : 0 < q.z) (ht : 0 < turn p q) :
    coord p.pt < coord q.pt := by
  simp only [coord,Vec.pt,← add_div]
  exact (div_lt_div_iff₀ hp hq).mpr (sub_pos.mp ht)

lemma diff_det (hp : 0 < p.z) (hq : 0 < q.z) (hr : 0 < r.z) :
    diff p.pt q.pt r.pt = det3 p q r / (p.z*q.z*r.z) := by
  unfold diff coord det3 Vec.pt
  simp only
  field_simp
  ring

lemma slope_diff {x y z : Pt} (ne1 : coord x ≠ coord y) (ne2 : coord x ≠ coord z) :
    slope x z - slope x y = diff x y z / ((coord y-coord x)*(coord z-coord x)) := by
  unfold slope diff
  have u := sub_ne_zero.mpr ne1.symm
  have v := sub_ne_zero.mpr ne2.symm
  field_simp

end Orchard69
end

/- ## 10. The finite certificate format -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

/-- The order on the marks is by increasing x+y. A block indexes one
slope as seen from a pivot. Equal entries encode a single neighbor. -/
abbrev Sheet := ℕ → Vec Code
abbrev Block := ℕ × ℕ
abbrev Row := List Block
abbrev Table := ℕ → Row

def checkIx (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && checkIx f n

lemma from_check {n i : ℕ} {f : ℕ → Bool} (h : checkIx f n = true) (a : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkIx,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|e
    · exact h.1
    exact ih h.2 e

def approx (s : Sheet) (i : ℕ) := read dig (s i)

def placeOK (s : Sheet) (n i : ℕ) :=
  goodCode (s i) && high 0 (approx s i).z &&
    (if i+1 < n then high 1 (turn (approx s i) (approx s (i+1))) else true)

def onCode (s : Sheet) (i : ℕ) := near 2 (acnode (approx s i))

def sumIx (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n + sumIx f n

def curveSize (s : Sheet) (n : ℕ) := sumIx (fun i => if onCode s i then 1 else 0) n

def detIx (s : Sheet) (i j k : ℕ) := det3 (approx s i) (approx s j) (approx s k)

def together (s : Sheet) (i j k : ℕ) : Bool := near 2 (detIx s i j k)

def before (s : Sheet) (i j k : ℕ) : Bool :=
  if (i < j ∧ i < k) ∨ (j < i ∧ k < i) then high 2 (detIx s i j k)
  else low 2 (detIx s i j k)

def blockOK (s : Sheet) (n i : ℕ) (b : Block) : Bool :=
  decide (b.1 < n) && decide (b.2 < n) && decide (b.1 ≠ i) && decide (b.2 ≠ i) &&
    (if b.1=b.2 then true else together s i b.1 b.2)

def nextOK (s : Sheet) (i j : ℕ) : Row → Bool
  | [] => true
  | b::_ => before s i j b.1

def chain (s : Sheet) (n i : ℕ) : Row → Bool
  | [] => true
  | b::r => blockOK s n i b && nextOK s i b.1 r && chain s n i r

def many : Row → ℕ
  | [] => 0
  | b::r => (if b.1=b.2 then 0 else 2) + many r

def length : Row → ℕ
  | [] => 0
  | b::r => (if b.1=b.2 then 1 else 2) + length r

def passRow (s : Sheet) (n i : ℕ) (r : Row) :=
  decide (length r + 1 = n) && chain s n i r

def rowOK (s : Sheet) (t : Table) (n i : ℕ) :=
  passRow s n i (t i)

def richTotal (t : Table) (n : ℕ) := sumIx (fun i => many (t i)) n

end Orchard69
end

/- ## 11. Homogeneous coordinates and slope blocks -/

noncomputable section
namespace Orchard69

def site0 : Vec Code := ⟨[(2,0),(-1,1),(-1,2)],[(6,0),(-3,2)],[(16,0),(1,1),(-5,2)]⟩
def site1 : Vec Code := ⟨[(3843,0),(999,1),(-855,2),(636,9),(159,10),(-318,11),(-573,12),(-531,13),(-246,14),(124,15),(136,16),(13,17)],[(-1431,0)],[(-3681,0),(2133,1),(1449,2),(1272,9),(1749,10),(-1590,11),(633,12),(-111,13),(-1548,14),(-16,15),(362,16),(65,17)]⟩
def site2 : Vec Code := ⟨[(2,0),(-2,1),(1,3),(-1,5),(-1,6),(1,7)],[(-6,0),(6,3),(-3,5),(3,6)],[(4,0),(-10,1),(5,3),(-5,5),(1,6),(5,7)]⟩
def site3 : Vec Code := ⟨[(-2,0),(2,2),(-1,3),(1,4),(1,6),(-1,8)],[(-6,0),(-6,1),(6,2),(6,3),(3,4),(-3,5),(3,6),(3,7),(-3,8)],[(-4,0),(10,2),(1,3),(5,4),(5,6),(-5,8)]⟩
def site4 : Vec Code := ⟨[(-7605,0),(-432,1),(2007,2),(-318,9),(636,10),(-318,11),(1176,12),(741,13),(-405,14),(-194,15),(-23,16),(13,17)],[(-1431,0)],[(-15291,0),(-2430,1),(3717,2),(-1590,9),(318,10),(318,11),(2322,12),(1803,13),(87,14),(-442,15),(-295,16),(-13,17)]⟩
def site5 : Vec Code := ⟨[(-3843,0),(-999,1),(855,2),(-636,9),(-159,10),(318,11),(573,12),(531,13),(246,14),(-124,15),(-136,16),(-13,17)],[(-1431,0)],[(-19053,0),(-1863,1),(4869,2),(-1272,9),(1113,10),(-318,11),(2925,12),(2013,13),(-564,14),(-512,15),(-182,16),(13,17)]⟩
def site6 : Vec Code := ⟨[(-1,0)],[],[(1,0)]⟩
def site7 : Vec Code := ⟨[(-2808,0),(-864,1),(1152,2),(-159,9),(-636,10),(318,11),(126,12),(-108,13),(144,14),(-70,15),(-46,16),(26,17)],[(-1431,0)],[(-5616,0),(-1728,1),(2304,2),(-795,9),(-1272,10),(636,11),(252,12),(-216,13),(288,14),(-140,15),(-92,16),(52,17)]⟩
def site8 : Vec Code := ⟨[(-1404,0),(-432,1),(576,2),(-318,9),(-318,10),(159,11),(63,12),(-54,13),(72,14),(-35,15),(-23,16),(13,17)],[(-1431,0)],[(-7020,0),(-2160,1),(2880,2),(-636,9),(-1590,10),(795,11),(315,12),(-270,13),(360,14),(-175,15),(-115,16),(65,17)]⟩
def site9 : Vec Code := ⟨[(3,0),(1,1),(-1,2)],[(-3,0)],[(9,0),(3,1),(-3,2)]⟩
def site10 : Vec Code := ⟨[(1,0)],[(-2,0)],[(3,0)]⟩
def site11 : Vec Code := ⟨[(2,0),(-2,2),(1,3),(-1,4),(-1,6),(1,8)],[(6,0),(-6,1),(-6,2),(-3,4),(-3,5),(-3,6),(3,7),(3,8)],[(16,0),(-10,2),(-1,3),(-5,4),(-5,6),(5,8)]⟩
def site12 : Vec Code := ⟨[(-2,0),(2,2),(2,3),(1,4),(1,6),(-1,8)],[(6,1),(6,2),(-3,3),(3,4),(3,5),(-3,7),(-3,8)],[(-4,0),(10,2),(4,3),(5,4),(5,6),(-5,8)]⟩
def site13 : Vec Code := ⟨[(-2,0),(2,1),(-1,3),(1,5),(1,6),(-1,7)],[(6,0),(12,1),(3,5),(-3,6),(-6,7)],[(8,0),(10,1),(-5,3),(5,5),(-1,6),(-5,7)]⟩
def site14 : Vec Code := ⟨[(-4,0),(-2,1),(1,3),(-1,5),(2,6),(1,7)],[(-6,0),(-12,1),(-3,4),(-3,5),(3,6),(6,7)],[(-2,0),(-10,1),(5,3),(-5,5),(4,6),(5,7)]⟩
def site15 : Vec Code := ⟨[(-2,0),(1,1),(1,2)],[(-6,0),(-6,1),(3,2)],[(-4,0),(-1,1),(5,2)]⟩
def site16 : Vec Code := ⟨[(2,0),(-2,2),(-2,3),(-1,4),(-1,6),(1,8)],[(12,0),(6,1),(-6,2),(-3,3),(-3,4),(3,5),(-6,6),(-3,7),(3,8)],[(16,0),(-10,2),(-4,3),(-5,4),(-5,6),(5,8)]⟩
def site17 : Vec Code := ⟨[(2,0),(-2,1),(-1,3),(1,4),(-1,6),(1,7)],[(-6,0),(-6,1),(-6,3),(-3,4),(3,6),(3,7)],[(4,0),(-10,1),(-5,3),(-1,4),(1,6),(5,7)]⟩
def site18 : Vec Code := ⟨[(2,0),(2,1),(-1,2)],[(12,0),(3,1),(-6,2)],[(16,0),(4,1),(-5,2)]⟩
def site19 : Vec Code := ⟨[(2,0),(-2,1),(-1,3),(1,4),(-1,6),(1,7)],[(6,0),(6,1),(3,4),(-3,6),(-3,7)],[(16,0),(2,1),(1,3),(5,4),(-5,6),(-1,7)]⟩
def site20 : Vec Code := ⟨[(4,0),(2,1),(1,3),(2,4),(-2,6),(-1,7)],[(-6,0),(6,1),(6,2),(6,3),(3,4),(3,6),(-3,7),(-3,8)],[(14,0),(10,1),(5,3),(4,4),(-4,6),(-5,7)]⟩
def site21 : Vec Code := ⟨[(-2,0),(1,1),(1,2)],[(6,0),(-3,2)],[(8,0),(5,1),(-1,2)]⟩
def site22 : Vec Code := ⟨[(-2,0),(-4,1),(-2,3),(-1,4),(1,6),(2,7)],[(-6,2),(-6,4),(3,8)],[(-4,0),(-8,1),(-4,3),(-5,4),(5,6),(4,7)]⟩
def site23 : Vec Code := ⟨[(-2,0),(2,1),(-1,3),(1,5),(1,6),(-1,7)],[(-6,0),(6,3),(-3,5),(3,6)],[(-4,0),(-2,1),(1,3),(-1,5),(5,6),(1,7)]⟩
def site24 : Vec Code := ⟨[(-4,0),(-1,1),(2,2)],[(-6,0),(-3,1),(3,2)],[(-2,0),(-5,1),(4,2)]⟩
def site25 : Vec Code := ⟨[(2,0),(-2,2),(1,3),(-1,4),(-1,6),(1,8)],[(-6,0),(-6,1),(6,2),(6,3),(3,4),(-3,5),(3,6),(3,7),(-3,8)],[(4,0),(2,2),(5,3),(1,4),(1,6),(-1,8)]⟩
def site26 : Vec Code := ⟨[(2,0),(4,1),(-2,3),(2,5),(-1,6),(-2,7)],[(12,0),(3,4),(-6,6)],[(16,0),(8,1),(-4,3),(4,5),(-5,6),(-4,7)]⟩
def site27 : Vec Code := ⟨[(1,0)],[],[(5,0)]⟩
def site28 : Vec Code := ⟨[(4,0),(2,1),(-1,3),(1,5),(-2,6),(-1,7)],[(-6,0),(-6,3),(-3,4),(3,5),(3,6)],[(14,0),(10,1),(-5,3),(5,5),(-4,6),(-5,7)]⟩
def site29 : Vec Code := ⟨[(-2,0),(2,2),(2,3),(1,4),(1,6),(-1,8)],[(12,0),(6,1),(-6,2),(-3,3),(-3,4),(3,5),(-6,6),(-3,7),(3,8)],[(8,0),(-2,2),(4,3),(-1,4),(-1,6),(1,8)]⟩
def site30 : Vec Code := ⟨[(4,0),(-4,2),(-1,3),(-2,4),(-2,6),(2,8)],[(-6,0),(-3,3),(3,6)],[(14,0),(-8,2),(-5,3),(-4,4),(-4,6),(4,8)]⟩
def site31 : Vec Code := ⟨[(-4,0),(-2,1),(1,3),(-1,5),(2,6),(1,7)],[(-6,0),(-6,3),(-3,4),(3,5),(3,6)],[(-2,0),(2,1),(-1,3),(1,5),(4,6),(-1,7)]⟩
def site32 : Vec Code := ⟨[(1,0)],[],[(2,0)]⟩
def site33 : Vec Code := ⟨[(2,0),(2,1),(-1,2)],[(3,1)],[(4,0),(4,1),(1,2)]⟩
def site34 : Vec Code := ⟨[(-2,0),(-2,1),(1,2)],[(3,1)],[(-4,0),(-4,1),(5,2)]⟩
def site35 : Vec Code := ⟨[(4,0),(2,1),(1,3),(2,4),(-2,6),(-1,7)],[(-6,0),(-6,1),(6,2),(3,4),(3,6),(3,7),(-3,8)],[(14,0),(-2,1),(-1,3),(4,4),(-4,6),(1,7)]⟩
def site36 : Vec Code := ⟨[(4,0),(-4,2),(-1,3),(-2,4),(-2,6),(2,8)],[(6,0),(3,3),(-3,6)],[(2,0),(-8,2),(1,3),(-4,4),(-4,6),(4,8)]⟩
def site37 : Vec Code := ⟨[(-2,0),(-4,1),(-2,3),(-1,4),(1,6),(2,7)],[(12,0),(-6,2),(-6,6),(3,8)],[(8,0),(-8,1),(-4,3),(1,4),(-1,6),(4,7)]⟩
def site38 : Vec Code := ⟨[(-4,0),(-2,1),(-1,3),(-2,4),(2,6),(1,7)],[(-6,0),(-6,1),(6,2),(3,4),(3,6),(3,7),(-3,8)],[(-2,0),(-10,1),(-5,3),(-4,4),(4,6),(5,7)]⟩
def site39 : Vec Code := ⟨[(-4,0),(-1,1),(2,2)],[(-6,0),(3,1),(3,2)],[(-2,0),(1,1),(4,2)]⟩
def site40 : Vec Code := ⟨[(2,0),(4,1),(-2,3),(2,5),(-1,6),(-2,7)],[(-12,0),(-3,4),(6,6)],[(-8,0),(8,1),(-4,3),(4,5),(1,6),(-4,7)]⟩
def site41 : Vec Code := ⟨[(2,0),(4,1),(-2,3),(2,5),(-1,6),(-2,7)],[(3,4)],[(4,0),(8,1),(-4,3),(4,5),(1,6),(-4,7)]⟩
def site42 : Vec Code := ⟨[(2,0),(4,1),(2,3),(1,4),(-1,6),(-2,7)],[(12,0),(-6,2),(-6,6),(3,8)],[(16,0),(8,1),(4,3),(5,4),(-5,6),(-4,7)]⟩
def site43 : Vec Code := ⟨[(4,0),(-4,2),(-1,3),(-2,4),(-2,6),(2,8)],[(-6,0),(3,3),(3,6)],[(14,0),(-8,2),(1,3),(-4,4),(-4,6),(4,8)]⟩
def site44 : Vec Code := ⟨[(4,0),(1,1),(-2,2)],[(-6,0),(3,1),(3,2)],[(14,0),(5,1),(-4,2)]⟩
def site45 : Vec Code := ⟨[],[(1,0)],[(1,0)]⟩
def site46 : Vec Code := ⟨[(-2,0),(-4,1),(2,3),(-2,5),(1,6),(2,7)],[(3,4)],[(-4,0),(-8,1),(4,3),(-4,5),(5,6),(4,7)]⟩
def site47 : Vec Code := ⟨[(-4,0),(4,2),(1,3),(2,4),(2,6),(-2,8)],[(-6,0),(3,3),(3,6)],[(-2,0),(8,2),(5,3),(4,4),(4,6),(-4,8)]⟩
def site48 : Vec Code := ⟨[(-4,0),(-1,1),(2,2)],[(6,0),(3,1),(-3,2)],[(-14,0),(1,1),(4,2)]⟩
def site49 : Vec Code := ⟨[],[(3,0)],[(6,0),(2,1),(-2,2)]⟩
def site50 : Vec Code := ⟨[(-2,0),(-4,1),(-2,3),(-1,4),(1,6),(2,7)],[(6,2),(6,4),(-3,8)],[(-4,0),(-8,1),(-4,3),(1,4),(-1,6),(4,7)]⟩
def site51 : Vec Code := ⟨[(1404,0),(432,1),(-576,2),(-159,9),(318,10),(-159,11),(-63,12),(54,13),(-72,14),(35,15),(23,16),(-13,17)],[(1431,0)],[(-1404,0),(-432,1),(576,2),(-795,9),(-318,10),(159,11),(63,12),(-54,13),(72,14),(-35,15),(-23,16),(13,17)]⟩
def site52 : Vec Code := ⟨[(4,0),(2,1),(1,3),(2,4),(-2,6),(-1,7)],[(6,0),(-6,1),(-6,2),(-6,3),(-3,4),(-3,6),(3,7),(3,8)],[(2,0),(-2,1),(-1,3),(4,4),(-4,6),(1,7)]⟩
def site53 : Vec Code := ⟨[(-1404,0),(-432,1),(576,2),(159,9),(-318,10),(159,11),(63,12),(-54,13),(72,14),(-35,15),(-23,16),(13,17)],[(1431,0)],[(-7020,0),(-2160,1),(2880,2),(-159,9),(-1590,10),(795,11),(315,12),(-270,13),(360,14),(-175,15),(-115,16),(65,17)]⟩
def site54 : Vec Code := ⟨[(-3762,0),(567,1),(1152,2),(318,9),(795,10),(-636,11),(603,12),(210,13),(-651,14),(-70,15),(113,16),(26,17)],[(1431,0)],[(-18972,0),(-297,1),(5166,2),(-318,9),(2067,10),(-1272,11),(2955,12),(1692,13),(-1461,14),(-458,15),(67,16),(52,17)]⟩
def site55 : Vec Code := ⟨[(2,0),(2,1),(-1,2)],[(-12,0),(-3,1),(6,2)],[(-8,0),(4,1),(1,2)]⟩
def site56 : Vec Code := ⟨[(-4,0),(-2,1),(1,3),(-1,5),(2,6),(1,7)],[(6,0),(12,1),(3,4),(3,5),(-3,6),(-6,7)],[(-14,0),(2,1),(-1,3),(1,5),(4,6),(-1,7)]⟩
def site57 : Vec Code := ⟨[(-7605,0),(-432,1),(2007,2),(-318,9),(636,10),(-318,11),(1176,12),(741,13),(-405,14),(-194,15),(-23,16),(13,17)],[(1431,0)],[(-15129,0),(702,1),(4311,2),(318,9),(2226,10),(-1590,11),(2382,12),(1161,13),(-1707,14),(-334,15),(203,16),(65,17)]⟩
def site58 : Vec Code := ⟨[(-2,0),(2,2),(2,3),(1,4),(1,6),(-1,8)],[(-6,1),(-6,2),(3,3),(-3,4),(-3,5),(3,7),(3,8)],[(-4,0),(-2,2),(4,3),(-1,4),(-1,6),(1,8)]⟩
def site59 : Vec Code := ⟨[(1,0)],[(2,0)],[(1,0)]⟩
def site60 : Vec Code := ⟨[(3,0),(1,1),(-1,2)],[(3,0)],[(3,0),(1,1),(-1,2)]⟩
def site61 : Vec Code := ⟨[(-1404,0),(-432,1),(576,2),(-318,9),(-318,10),(159,11),(63,12),(-54,13),(72,14),(-35,15),(-23,16),(13,17)],[(1431,0)],[(1404,0),(432,1),(-576,2),(-636,9),(318,10),(-159,11),(-63,12),(54,13),(-72,14),(35,15),(23,16),(-13,17)]⟩
def site62 : Vec Code := ⟨[(2,0),(-2,2),(1,3),(-1,4),(-1,6),(1,8)],[(-6,0),(6,1),(6,2),(3,4),(3,5),(3,6),(-3,7),(-3,8)],[(-8,0),(2,2),(5,3),(1,4),(1,6),(-1,8)]⟩
def site63 : Vec Code := ⟨[(-2,0),(2,1),(-1,3),(1,5),(1,6),(-1,7)],[(-6,0),(-12,1),(-3,5),(3,6),(6,7)],[(-16,0),(-2,1),(1,3),(-1,5),(5,6),(1,7)]⟩
def site64 : Vec Code := ⟨[(-2,0),(1,1),(1,2)],[(6,0),(6,1),(-3,2)],[(-4,0),(5,1),(-1,2)]⟩
def site65 : Vec Code := ⟨[(-2808,0),(-864,1),(1152,2),(-159,9),(-636,10),(318,11),(126,12),(-108,13),(144,14),(-70,15),(-46,16),(26,17)],[(1431,0)],[(-5616,0),(-1728,1),(2304,2),(159,9),(-1272,10),(636,11),(252,12),(-216,13),(288,14),(-140,15),(-92,16),(52,17)]⟩
def site66 : Vec Code := ⟨[(3762,0),(-567,1),(-1152,2),(-318,9),(-795,10),(636,11),(-603,12),(-210,13),(651,14),(70,15),(-113,16),(-26,17)],[(1431,0)],[(-3924,0),(-2565,1),(558,2),(-1590,9),(-1113,10),(1272,11),(543,12),(852,13),(1143,14),(-178,15),(-385,16),(-52,17)]⟩
def site67 : Vec Code := ⟨[(2,0),(-2,1),(-1,3),(1,4),(-1,6),(1,7)],[(6,0),(6,1),(6,3),(3,4),(-3,6),(-3,7)],[(4,0),(2,1),(1,3),(5,4),(-5,6),(-1,7)]⟩
def site68 : Vec Code := ⟨[(2,0),(-2,1),(-1,3),(1,4),(-1,6),(1,7)],[(-6,0),(-6,1),(-3,4),(3,6),(3,7)],[(-8,0),(-10,1),(-5,3),(-1,4),(1,6),(5,7)]⟩

def sites (i : ℕ) := (if i<34 then (if i<17 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then site0 else site1) else (if i<3 then site2 else site3)) else (if i<6 then (if i<5 then site4 else site5) else (if i<7 then site6 else site7))) else (if i<12 then (if i<10 then (if i<9 then site8 else site9) else (if i<11 then site10 else site11)) else (if i<14 then (if i<13 then site12 else site13) else (if i<15 then site14 else (if i<16 then site15 else site16))))) else (if i<25 then (if i<21 then (if i<19 then (if i<18 then site17 else site18) else (if i<20 then site19 else site20)) else (if i<23 then (if i<22 then site21 else site22) else (if i<24 then site23 else site24))) else (if i<29 then (if i<27 then (if i<26 then site25 else site26) else (if i<28 then site27 else site28)) else (if i<31 then (if i<30 then site29 else site30) else (if i<32 then site31 else (if i<33 then site32 else site33)))))) else (if i<51 then (if i<42 then (if i<38 then (if i<36 then (if i<35 then site34 else site35) else (if i<37 then site36 else site37)) else (if i<40 then (if i<39 then site38 else site39) else (if i<41 then site40 else site41))) else (if i<46 then (if i<44 then (if i<43 then site42 else site43) else (if i<45 then site44 else site45)) else (if i<48 then (if i<47 then site46 else site47) else (if i<49 then site48 else (if i<50 then site49 else site50))))) else (if i<60 then (if i<55 then (if i<53 then (if i<52 then site51 else site52) else (if i<54 then site53 else site54)) else (if i<57 then (if i<56 then site55 else site56) else (if i<58 then site57 else (if i<59 then site58 else site59)))) else (if i<64 then (if i<62 then (if i<61 then site60 else site61) else (if i<63 then site62 else site63)) else (if i<66 then (if i<65 then site64 else site65) else (if i<67 then site66 else (if i<68 then site67 else site68)))))))

def ord0 : Row := [(1,1),(4,4),(5,5),(8,8),(7,7),(9,9),(12,14),(10,18),(11,20),(13,22),(15,24),(17,26),(19,30),(21,32),(23,36),(25,40),(27,48),(29,50),(31,52),(33,55),(35,56),(37,58),(39,59),(41,62),(60,60),(43,63),(45,64),(47,67),(49,49),(46,68),(44,44),(57,57),(54,54),(2,42),(3,38),(6,34),(51,51),(16,28),(61,61),(53,53),(65,65),(66,66)]
def ord1 : Row := [(0,0),(68,68),(67,67),(4,64),(63,63),(62,62),(59,59),(8,60),(58,58),(56,56),(7,55),(24,24),(26,26),(52,52),(30,30),(22,22),(5,32),(20,20),(36,36),(50,50),(40,40),(48,48),(18,18),(14,14),(12,12),(9,65),(10,10),(11,11),(13,13),(15,61),(17,17),(19,19),(21,21),(23,23),(25,25),(27,57),(29,29),(31,31),(33,33),(35,35),(37,37),(39,54),(41,41),(43,43),(45,45),(49,51),(47,47),(46,46),(44,53),(42,42),(38,38),(34,34),(28,28),(16,16),(6,66),(3,3),(2,2)]
def ord2 : Row := [(4,4),(5,5),(8,8),(7,7),(9,9),(12,12),(10,14),(11,18),(13,20),(15,22),(17,24),(19,26),(21,30),(23,32),(25,36),(27,40),(29,48),(31,50),(33,52),(35,55),(37,56),(39,58),(41,59),(43,62),(60,60),(45,63),(47,64),(49,49),(46,67),(44,68),(57,57),(54,54),(0,42),(38,38),(61,61),(3,34),(51,51),(6,28),(16,16),(53,53),(65,65),(66,66),(1,1)]
def ord3 : Row := [(4,4),(5,5),(8,8),(7,7),(9,9),(10,12),(11,14),(13,18),(15,20),(17,22),(19,24),(21,26),(23,30),(25,32),(27,36),(29,40),(31,48),(33,50),(35,52),(37,55),(39,56),(41,58),(43,59),(45,62),(60,60),(47,63),(49,49),(46,64),(44,67),(57,57),(42,68),(54,54),(0,38),(61,61),(2,34),(51,51),(28,28),(6,16),(53,53),(65,65),(66,66),(1,1)]
def ord4 : Row := [(3,3),(2,2),(0,0),(68,68),(67,67),(1,64),(63,63),(62,62),(59,59),(60,65),(58,58),(56,56),(55,61),(52,52),(50,50),(48,48),(40,40),(36,36),(32,57),(30,30),(26,26),(24,24),(22,22),(20,20),(18,54),(14,14),(12,12),(10,10),(9,51),(11,11),(13,13),(15,53),(33,33),(31,31),(17,17),(29,29),(35,35),(27,66),(37,37),(25,25),(19,19),(23,23),(21,21),(39,39),(41,41),(43,43),(8,49),(45,45),(47,47),(46,46),(7,44),(42,42),(38,38),(34,34),(28,28),(16,16),(5,6)]
def ord5 : Row := [(3,3),(2,2),(0,0),(68,68),(67,67),(8,64),(63,63),(62,62),(59,59),(7,60),(58,58),(56,56),(55,55),(24,24),(26,26),(22,22),(30,30),(52,52),(1,32),(50,50),(36,36),(20,20),(40,40),(48,48),(18,65),(14,14),(12,12),(9,61),(10,10),(11,11),(13,13),(15,57),(17,17),(19,19),(21,21),(23,23),(25,25),(27,54),(29,29),(31,31),(33,33),(35,35),(37,37),(39,51),(41,41),(43,43),(49,53),(45,45),(47,47),(46,46),(44,66),(42,42),(38,38),(34,34),(28,28),(16,16),(4,6)]
def ord6 : Row := [(7,8),(9,9),(10,10),(11,12),(13,14),(15,18),(17,20),(19,22),(21,24),(23,26),(25,30),(27,32),(29,36),(31,40),(33,48),(35,50),(37,52),(39,55),(41,56),(43,58),(45,59),(47,62),(49,60),(46,63),(44,64),(42,67),(54,57),(38,68),(0,34),(51,61),(2,28),(3,16),(53,65),(1,66),(4,5)]
def ord7 : Row := [(6,8),(3,3),(2,2),(0,0),(68,68),(67,67),(64,64),(63,63),(62,62),(59,59),(5,60),(58,58),(56,56),(1,55),(52,52),(50,50),(26,26),(30,30),(48,48),(32,65),(40,40),(36,36),(24,24),(22,22),(20,20),(18,61),(14,14),(12,12),(9,57),(10,10),(11,11),(13,13),(15,54),(17,17),(19,19),(21,21),(23,23),(25,25),(27,51),(29,29),(31,31),(33,33),(35,35),(37,37),(39,53),(41,41),(43,43),(49,66),(45,45),(47,47),(46,46),(4,44),(42,42),(38,38),(34,34),(28,28),(16,16)]
def ord8 : Row := [(6,7),(3,3),(2,2),(0,0),(68,68),(67,67),(5,64),(63,63),(62,62),(59,59),(1,60),(58,58),(56,56),(55,65),(52,52),(50,50),(48,48),(40,40),(36,36),(32,61),(30,30),(26,26),(24,24),(22,22),(20,20),(18,57),(14,14),(12,12),(10,10),(9,54),(11,11),(13,13),(15,51),(17,17),(19,19),(21,21),(29,29),(31,31),(27,53),(33,33),(25,25),(23,23),(35,35),(37,37),(39,66),(41,41),(43,43),(4,49),(45,45),(47,47),(46,46),(44,44),(42,42),(38,38),(34,34),(28,28),(16,16)]
def ord9 : Row := [(6,6),(3,3),(2,2),(0,0),(68,68),(67,67),(18,64),(20,20),(14,14),(22,22),(63,63),(24,24),(62,62),(26,26),(59,59),(30,30),(58,58),(32,60),(56,56),(36,36),(55,55),(40,40),(52,52),(48,48),(50,50),(12,12),(1,65),(5,61),(7,57),(10,10),(8,54),(4,51),(53,66),(11,11),(35,35),(33,33),(37,37),(31,31),(39,39),(29,29),(41,41),(27,49),(43,43),(25,25),(45,45),(23,23),(47,47),(21,21),(46,46),(19,19),(13,13),(17,17),(15,44),(42,42),(38,38),(34,34),(28,28),(16,16)]
def ord10 : Row := [(6,6),(3,12),(2,14),(0,18),(20,68),(22,67),(24,64),(26,63),(30,62),(32,59),(36,58),(60,60),(40,56),(48,55),(50,52),(65,65),(1,1),(61,61),(5,5),(57,57),(7,7),(9,9),(8,8),(54,54),(4,4),(51,51),(66,66),(53,53),(35,37),(33,39),(31,41),(49,49),(29,43),(27,45),(25,47),(23,46),(21,44),(19,42),(17,38),(15,34),(13,28),(11,16)]
def ord11 : Row := [(6,12),(3,14),(2,18),(0,20),(22,68),(24,67),(26,64),(30,63),(32,62),(36,59),(40,58),(60,60),(48,56),(50,55),(52,52),(65,65),(1,1),(61,61),(5,5),(57,57),(7,7),(54,54),(8,8),(51,51),(4,4),(53,53),(66,66),(9,9),(35,35),(33,37),(31,39),(29,41),(49,49),(27,43),(25,45),(23,47),(21,46),(19,44),(17,42),(15,38),(13,34),(28,28),(10,16)]
def ord12 : Row := [(6,11),(3,10),(2,2),(0,14),(18,68),(20,67),(22,64),(24,63),(26,62),(30,59),(32,58),(60,60),(36,56),(40,55),(48,52),(50,50),(9,9),(1,1),(65,65),(5,5),(61,61),(7,7),(57,57),(8,8),(54,54),(4,4),(51,51),(66,66),(53,53),(37,37),(35,39),(33,41),(49,49),(31,43),(29,45),(27,47),(25,46),(23,44),(21,42),(19,38),(17,34),(15,28),(13,16)]
def ord13 : Row := [(6,14),(3,18),(2,20),(0,22),(24,68),(26,67),(30,64),(32,63),(36,62),(40,59),(48,58),(60,60),(50,56),(52,55),(65,65),(1,1),(61,61),(5,5),(57,57),(7,7),(54,54),(8,8),(51,51),(4,4),(53,53),(66,66),(33,35),(31,37),(29,39),(27,41),(49,49),(25,43),(23,45),(21,47),(19,46),(9,9),(17,44),(15,42),(38,38),(11,34),(10,28),(12,16)]
def ord14 : Row := [(6,13),(3,11),(2,10),(0,12),(68,68),(18,67),(20,64),(9,9),(22,63),(24,62),(26,59),(30,58),(60,60),(32,56),(36,55),(40,52),(48,50),(1,1),(65,65),(5,5),(61,61),(7,7),(57,57),(8,8),(54,54),(4,4),(51,51),(66,66),(53,53),(37,39),(35,41),(49,49),(33,43),(31,45),(29,47),(27,46),(25,44),(23,42),(21,38),(19,34),(17,28),(15,16)]
def ord15 : Row := [(6,18),(3,20),(2,22),(0,24),(26,68),(30,67),(32,64),(36,63),(40,62),(48,59),(50,58),(52,56),(55,60),(65,65),(1,61),(5,57),(7,54),(8,51),(4,53),(66,66),(33,33),(31,35),(29,37),(27,39),(25,41),(49,49),(23,43),(21,45),(19,47),(17,46),(9,44),(13,42),(11,38),(10,34),(12,28),(14,16)]
def ord16 : Row := [(17,18),(19,20),(21,22),(23,24),(25,26),(27,30),(29,32),(31,36),(33,40),(35,48),(37,50),(39,52),(41,55),(43,56),(45,58),(47,59),(49,49),(46,62),(60,60),(44,63),(42,64),(54,54),(38,67),(57,57),(34,68),(51,51),(0,28),(61,61),(2,2),(3,6),(65,65),(53,53),(1,1),(66,66),(5,5),(4,4),(7,7),(8,8),(9,9),(10,11),(12,13),(14,15)]
def ord17 : Row := [(16,18),(6,20),(3,22),(2,24),(0,26),(30,68),(32,67),(36,64),(40,63),(48,62),(50,59),(52,58),(55,56),(60,60),(65,65),(61,61),(1,1),(57,57),(5,5),(54,54),(7,7),(51,51),(8,8),(53,53),(31,33),(4,4),(29,35),(66,66),(27,37),(25,39),(23,41),(49,49),(21,43),(19,45),(47,47),(15,46),(9,9),(13,44),(11,42),(10,38),(12,34),(14,28)]
def ord18 : Row := [(16,17),(6,15),(3,13),(2,11),(0,10),(12,68),(14,67),(9,64),(20,63),(22,62),(24,59),(26,58),(60,60),(30,56),(32,55),(36,52),(40,50),(48,48),(1,1),(5,65),(7,61),(8,57),(4,54),(51,66),(53,53),(39,49),(37,41),(35,43),(33,45),(31,47),(29,46),(27,44),(25,42),(23,38),(21,34),(19,28)]
def ord19 : Row := [(16,20),(6,22),(3,24),(2,26),(0,30),(32,68),(36,67),(40,64),(48,63),(50,62),(52,59),(55,58),(56,56),(60,60),(65,65),(61,61),(1,1),(57,57),(5,5),(54,54),(7,7),(51,51),(8,8),(53,53),(31,31),(29,33),(27,35),(66,66),(25,37),(4,4),(23,39),(21,41),(49,49),(43,43),(17,45),(15,47),(13,46),(9,9),(11,44),(10,42),(12,38),(14,34),(18,28)]
def ord20 : Row := [(16,19),(6,17),(3,15),(2,13),(0,11),(10,68),(12,67),(14,64),(9,9),(18,63),(62,62),(22,59),(24,58),(60,60),(26,56),(30,55),(32,52),(1,1),(36,50),(5,5),(40,48),(65,65),(7,7),(61,61),(8,8),(57,57),(4,4),(54,54),(66,66),(51,51),(53,53),(49,49),(39,41),(37,43),(35,45),(33,47),(31,46),(29,44),(27,42),(25,38),(23,34),(21,28)]
def ord21 : Row := [(16,22),(6,24),(3,26),(2,30),(0,32),(36,68),(40,67),(48,64),(50,63),(52,62),(55,59),(56,58),(60,60),(65,65),(61,61),(1,1),(57,57),(5,5),(54,54),(7,7),(51,51),(8,8),(29,31),(53,53),(27,33),(25,35),(23,37),(66,66),(4,4),(39,39),(19,41),(49,49),(17,43),(15,45),(13,47),(9,9),(11,46),(10,44),(12,42),(14,38),(18,34),(20,28)]
def ord22 : Row := [(16,21),(6,19),(3,17),(2,15),(0,13),(11,68),(10,67),(12,64),(9,9),(14,63),(18,62),(20,59),(58,58),(60,60),(24,56),(26,55),(5,5),(30,52),(1,1),(32,50),(36,48),(40,40),(65,65),(7,7),(61,61),(8,8),(57,57),(4,4),(54,54),(66,66),(51,51),(53,53),(49,49),(41,41),(39,43),(37,45),(35,47),(33,46),(31,44),(29,42),(27,38),(25,34),(23,28)]
def ord23 : Row := [(16,24),(6,26),(3,30),(2,32),(0,36),(40,68),(48,67),(50,64),(52,63),(55,62),(56,59),(58,58),(60,60),(65,65),(61,61),(1,1),(57,57),(5,5),(54,54),(7,7),(51,51),(29,29),(27,31),(53,53),(25,33),(8,8),(35,35),(21,37),(66,66),(4,4),(19,39),(17,41),(49,49),(15,43),(13,45),(9,9),(11,47),(10,46),(12,44),(14,42),(18,38),(20,34),(22,28)]
def ord24 : Row := [(16,23),(6,21),(3,19),(2,17),(0,15),(13,68),(11,67),(10,64),(12,63),(9,9),(14,62),(18,59),(20,58),(60,60),(22,56),(55,55),(5,5),(1,1),(26,52),(30,50),(32,48),(65,65),(36,40),(7,7),(61,61),(8,8),(57,57),(4,4),(54,54),(66,66),(51,51),(53,53),(49,49),(41,43),(39,45),(37,47),(35,46),(33,44),(31,42),(29,38),(27,34),(25,28)]
def ord25 : Row := [(16,26),(6,30),(3,32),(2,36),(0,40),(48,68),(50,67),(52,64),(55,63),(56,62),(58,59),(60,60),(65,65),(61,61),(1,1),(57,57),(5,5),(54,54),(7,7),(51,51),(27,29),(31,31),(53,53),(23,33),(8,8),(21,35),(66,66),(19,37),(4,4),(17,39),(15,41),(49,49),(13,43),(9,9),(11,45),(10,47),(12,46),(14,44),(18,42),(20,38),(22,34),(24,28)]
def ord26 : Row := [(16,25),(6,23),(3,21),(2,19),(0,17),(15,68),(13,67),(11,64),(10,63),(12,62),(9,9),(14,59),(18,58),(60,60),(20,56),(22,55),(5,5),(1,1),(24,52),(50,50),(7,7),(30,48),(65,65),(32,40),(36,36),(61,61),(8,8),(57,57),(4,4),(54,54),(66,66),(51,51),(53,53),(49,49),(43,43),(41,45),(39,47),(37,46),(35,44),(33,42),(31,38),(29,34),(27,28)]
def ord27 : Row := [(16,30),(6,32),(3,36),(2,40),(0,48),(50,68),(52,67),(55,64),(56,63),(58,62),(59,59),(60,60),(61,65),(1,57),(5,54),(7,51),(25,29),(23,31),(8,53),(21,33),(19,35),(4,66),(17,37),(15,39),(13,41),(9,49),(11,43),(10,45),(12,47),(14,46),(18,44),(20,42),(22,38),(24,34),(26,28)]
def ord28 : Row := [(29,30),(31,32),(33,36),(35,40),(37,48),(39,50),(41,52),(43,55),(45,56),(47,58),(49,49),(46,59),(44,62),(60,60),(42,63),(38,64),(54,54),(57,57),(34,67),(68,68),(51,51),(0,16),(61,61),(2,6),(3,3),(65,65),(53,53),(1,1),(66,66),(5,5),(4,4),(7,7),(8,8),(9,9),(11,11),(10,13),(12,15),(14,17),(18,19),(20,21),(22,23),(24,25),(26,27)]
def ord29 : Row := [(28,30),(16,32),(6,36),(3,40),(2,48),(0,50),(52,68),(55,67),(56,64),(58,63),(59,62),(60,60),(61,61),(65,65),(57,57),(1,1),(54,54),(5,5),(51,51),(7,7),(25,27),(23,23),(8,8),(21,31),(53,53),(19,33),(4,4),(17,35),(66,66),(15,37),(13,39),(9,9),(11,41),(49,49),(10,43),(12,45),(14,47),(18,46),(20,44),(22,42),(24,38),(26,34)]
def ord30 : Row := [(28,29),(16,27),(6,25),(3,23),(2,21),(0,19),(17,68),(15,67),(13,64),(11,63),(10,62),(12,59),(9,9),(14,58),(60,60),(18,56),(20,55),(5,5),(22,52),(1,1),(24,50),(7,7),(26,48),(65,65),(40,40),(32,36),(61,61),(8,8),(57,57),(4,4),(54,54),(66,66),(51,51),(53,53),(49,49),(43,45),(41,47),(39,46),(37,44),(35,42),(33,38),(31,34)]
def ord31 : Row := [(28,32),(16,36),(6,40),(3,48),(2,50),(0,52),(55,68),(56,67),(58,64),(59,63),(62,62),(60,60),(61,61),(65,65),(57,57),(1,1),(54,54),(5,5),(51,51),(7,7),(25,25),(23,27),(8,8),(21,29),(53,53),(19,19),(17,33),(4,4),(66,66),(15,35),(13,37),(9,9),(11,39),(10,41),(49,49),(12,43),(14,45),(18,47),(20,46),(22,44),(24,42),(26,38),(30,34)]
def ord32 : Row := [(28,31),(16,29),(6,27),(3,25),(2,23),(0,21),(19,68),(17,67),(15,64),(13,63),(11,62),(10,59),(12,58),(9,60),(14,56),(18,55),(20,52),(1,5),(22,50),(24,48),(7,65),(26,40),(30,36),(8,61),(4,57),(54,66),(51,53),(49,49),(45,45),(43,47),(41,46),(39,44),(37,42),(35,38),(33,34)]
def ord33 : Row := [(28,36),(16,40),(6,48),(3,50),(2,52),(0,55),(56,68),(58,67),(59,64),(62,63),(60,60),(61,61),(65,65),(57,57),(1,1),(54,54),(5,5),(51,51),(7,7),(53,53),(23,25),(8,8),(21,27),(19,29),(17,31),(4,4),(66,66),(15,15),(13,35),(9,9),(11,37),(10,39),(12,41),(49,49),(14,43),(18,45),(20,47),(22,46),(24,44),(26,42),(30,38),(32,34)]
def ord34 : Row := [(35,36),(37,40),(39,48),(41,50),(43,52),(45,55),(47,56),(49,49),(46,58),(44,59),(42,62),(60,60),(38,63),(64,64),(54,54),(57,57),(28,67),(16,68),(0,6),(61,61),(2,3),(51,51),(65,65),(53,53),(1,1),(66,66),(5,5),(4,4),(7,7),(8,8),(9,9),(11,13),(10,15),(12,17),(14,19),(18,21),(20,23),(22,25),(24,27),(26,29),(30,31),(32,33)]
def ord35 : Row := [(34,36),(28,40),(16,48),(6,50),(3,52),(2,55),(0,56),(58,68),(59,67),(62,64),(63,63),(60,60),(61,61),(65,65),(57,57),(1,1),(54,54),(5,5),(51,51),(7,7),(53,53),(8,8),(23,23),(21,25),(19,27),(4,4),(17,29),(66,66),(15,31),(13,33),(9,9),(11,11),(10,37),(12,39),(14,41),(49,49),(18,43),(20,45),(22,47),(24,46),(26,44),(30,42),(32,38)]
def ord36 : Row := [(34,35),(28,33),(16,31),(6,29),(3,27),(2,25),(0,23),(21,68),(19,67),(17,64),(15,63),(13,62),(11,59),(10,58),(60,60),(12,56),(9,9),(14,55),(18,52),(1,1),(20,50),(5,5),(22,48),(65,65),(24,40),(7,7),(26,26),(30,32),(8,8),(61,61),(4,4),(57,57),(66,66),(54,54),(53,53),(51,51),(49,49),(45,47),(43,46),(41,44),(39,42),(37,38)]
def ord37 : Row := [(34,40),(28,48),(16,50),(6,52),(3,55),(2,56),(0,58),(59,68),(62,67),(63,64),(60,60),(61,61),(65,65),(57,57),(1,1),(54,54),(5,5),(51,51),(7,7),(53,53),(8,8),(21,23),(66,66),(19,25),(4,4),(17,27),(15,29),(13,31),(9,9),(11,33),(10,35),(12,12),(14,39),(49,49),(18,41),(20,43),(22,45),(24,47),(26,46),(30,44),(32,42),(36,38)]
def ord38 : Row := [(39,40),(41,48),(43,50),(45,52),(47,55),(49,49),(46,56),(44,58),(42,59),(62,62),(60,60),(34,63),(28,64),(54,54),(16,67),(57,57),(6,68),(0,3),(2,2),(61,61),(51,51),(65,65),(53,53),(1,1),(66,66),(5,5),(4,4),(7,7),(8,8),(9,9),(13,13),(11,15),(10,17),(12,19),(14,21),(18,23),(20,25),(22,27),(24,29),(26,31),(30,33),(32,35),(36,37)]
def ord39 : Row := [(38,40),(34,48),(28,50),(16,52),(6,55),(3,56),(2,58),(0,59),(62,68),(63,67),(60,64),(61,61),(57,65),(1,54),(5,51),(7,53),(8,66),(4,4),(21,21),(19,23),(17,25),(15,27),(13,29),(9,9),(11,31),(10,33),(12,35),(14,37),(18,49),(20,41),(22,43),(24,45),(26,47),(30,46),(32,44),(36,42)]
def ord40 : Row := [(38,39),(34,37),(28,35),(16,33),(6,31),(3,29),(2,27),(0,25),(23,68),(21,67),(19,64),(17,63),(15,62),(13,59),(11,58),(60,60),(10,56),(12,55),(9,9),(14,52),(18,50),(1,1),(5,5),(20,48),(22,22),(65,65),(24,36),(7,7),(26,32),(30,30),(8,8),(61,61),(4,4),(57,57),(66,66),(54,54),(53,53),(51,51),(49,49),(47,47),(45,46),(43,44),(41,42)]
def ord41 : Row := [(38,48),(34,50),(28,52),(16,55),(6,56),(3,58),(2,59),(0,62),(60,60),(63,68),(64,67),(61,61),(57,57),(65,65),(54,54),(1,1),(51,51),(5,5),(53,53),(7,7),(66,66),(8,8),(4,4),(19,21),(17,23),(15,25),(13,27),(9,9),(11,29),(10,31),(12,33),(14,35),(49,49),(18,37),(20,39),(22,22),(24,43),(26,45),(30,47),(32,46),(36,44),(40,42)]
def ord42 : Row := [(43,48),(45,50),(47,52),(46,55),(49,49),(44,56),(58,58),(38,59),(34,62),(60,60),(28,63),(16,64),(6,67),(57,57),(3,68),(54,54),(0,2),(61,61),(51,51),(65,65),(53,53),(1,1),(66,66),(5,5),(4,4),(7,7),(8,8),(9,9),(13,15),(11,17),(10,19),(12,21),(14,23),(18,25),(20,27),(22,29),(24,31),(26,33),(30,35),(32,37),(36,39),(40,41)]
def ord43 : Row := [(42,48),(38,50),(34,52),(28,55),(16,56),(6,58),(3,59),(2,62),(60,60),(0,63),(64,68),(67,67),(61,61),(57,57),(65,65),(54,54),(1,1),(51,51),(5,5),(53,53),(7,7),(66,66),(8,8),(4,4),(49,49),(19,19),(17,21),(15,23),(13,25),(9,9),(11,27),(10,29),(12,31),(14,33),(18,35),(20,37),(22,39),(24,41),(26,26),(30,45),(32,47),(36,46),(40,44)]
def ord44 : Row := [(45,48),(47,50),(46,52),(49,55),(42,56),(38,58),(34,59),(28,62),(60,60),(16,63),(6,64),(3,67),(2,68),(0,0),(57,57),(54,61),(51,65),(1,53),(5,66),(4,7),(8,8),(9,15),(13,17),(11,19),(10,21),(12,23),(14,25),(18,27),(20,29),(22,31),(24,33),(26,35),(30,37),(32,39),(36,41),(40,43)]
def ord45 : Row := [(44,48),(42,50),(38,52),(34,55),(28,56),(16,58),(6,59),(3,62),(60,60),(2,63),(0,64),(67,68),(61,61),(57,57),(65,65),(54,54),(1,1),(51,51),(49,49),(53,53),(5,5),(66,66),(7,7),(4,4),(8,8),(17,19),(15,21),(13,23),(9,9),(11,25),(10,27),(12,29),(14,31),(18,33),(20,35),(22,37),(24,39),(26,41),(30,43),(32,32),(36,47),(40,46)]
def ord46 : Row := [(47,48),(50,50),(44,52),(42,55),(49,49),(38,56),(34,58),(28,59),(16,62),(60,60),(6,63),(3,64),(2,67),(0,68),(57,57),(61,61),(54,54),(65,65),(51,51),(1,1),(53,53),(5,5),(66,66),(7,7),(4,4),(8,8),(15,17),(13,19),(9,9),(11,21),(10,23),(12,25),(14,27),(18,29),(20,31),(22,33),(24,35),(26,37),(30,39),(32,41),(36,43),(40,45)]
def ord47 : Row := [(46,48),(44,50),(42,52),(38,55),(34,56),(28,58),(16,59),(6,62),(60,60),(3,63),(2,64),(0,67),(68,68),(49,49),(57,57),(61,61),(54,54),(65,65),(51,51),(1,1),(53,53),(5,5),(66,66),(7,7),(4,4),(8,8),(17,17),(15,19),(13,21),(9,9),(11,23),(10,25),(12,27),(14,29),(18,31),(20,33),(22,35),(24,37),(26,39),(30,41),(32,43),(36,45),(40,40)]
def ord48 : Row := [(46,47),(44,45),(42,43),(38,41),(34,39),(28,37),(16,35),(6,33),(3,31),(2,29),(0,27),(25,68),(23,67),(21,64),(19,63),(17,62),(15,59),(13,58),(60,60),(11,56),(10,55),(12,52),(9,9),(14,50),(18,18),(1,1),(5,5),(20,40),(22,36),(24,32),(7,7),(26,30),(65,65),(8,8),(61,61),(4,4),(57,57),(66,66),(54,54),(53,53),(51,51),(49,49)]
def ord49 : Row := [(50,50),(52,52),(44,55),(42,42),(46,46),(38,38),(56,56),(34,34),(58,58),(28,28),(59,59),(16,16),(62,62),(6,60),(63,63),(3,3),(64,64),(2,2),(67,67),(0,0),(68,68),(47,47),(57,61),(54,65),(1,51),(45,45),(5,53),(7,66),(4,8),(43,43),(19,19),(21,21),(17,17),(23,23),(15,15),(25,25),(13,13),(9,27),(11,11),(29,29),(10,10),(31,31),(12,12),(33,33),(14,14),(35,35),(41,41),(37,37),(18,39),(20,20),(22,22),(24,24),(26,26),(30,30),(32,32),(36,36),(40,40),(48,48)]
def ord50 : Row := [(49,49),(46,46),(44,47),(42,45),(38,43),(34,41),(28,39),(16,37),(6,35),(3,33),(2,31),(0,29),(27,68),(25,67),(23,64),(21,63),(19,62),(17,59),(15,58),(60,60),(13,56),(11,55),(10,52),(12,12),(9,9),(14,48),(18,40),(1,1),(20,36),(5,5),(22,32),(24,30),(26,26),(7,7),(65,65),(8,8),(61,61),(4,4),(57,57),(66,66),(54,54),(53,53),(51,51)]
def ord51 : Row := [(52,52),(55,55),(56,56),(58,58),(59,59),(54,60),(62,62),(63,63),(57,64),(67,67),(68,68),(28,28),(16,16),(0,0),(6,61),(2,2),(3,3),(34,34),(38,38),(42,42),(44,65),(46,46),(47,47),(1,49),(45,45),(43,43),(41,41),(5,39),(37,37),(35,35),(33,33),(31,31),(29,29),(7,27),(25,25),(23,23),(21,21),(19,19),(17,17),(8,15),(13,13),(11,11),(4,9),(10,10),(12,12),(14,14),(18,66),(20,20),(22,22),(24,24),(26,26),(30,30),(32,53),(36,36),(40,40),(48,48),(50,50)]
def ord52 : Row := [(51,51),(49,49),(44,46),(42,47),(38,45),(34,43),(28,41),(16,39),(6,37),(3,35),(2,33),(0,31),(29,68),(27,67),(25,64),(23,63),(21,62),(19,59),(17,58),(15,56),(60,60),(13,55),(11,11),(10,50),(12,48),(9,9),(14,40),(18,36),(20,32),(5,5),(22,30),(1,1),(24,26),(7,7),(65,65),(8,8),(61,61),(4,4),(57,57),(66,66),(54,54),(53,53)]
def ord53 : Row := [(54,55),(56,56),(58,58),(59,59),(57,60),(62,62),(63,63),(61,64),(67,67),(68,68),(0,0),(2,2),(3,3),(6,65),(16,16),(28,28),(34,34),(38,38),(42,42),(1,44),(46,46),(47,47),(45,45),(5,49),(43,43),(41,41),(7,39),(37,37),(35,35),(33,33),(25,25),(23,23),(8,27),(21,21),(29,29),(31,31),(19,19),(17,17),(4,15),(13,13),(11,11),(9,66),(10,10),(12,12),(14,14),(18,18),(20,20),(22,22),(24,24),(26,26),(30,30),(32,51),(36,36),(40,40),(48,48),(50,50),(52,52)]
def ord54 : Row := [(53,55),(56,56),(58,58),(59,59),(51,60),(62,62),(63,63),(64,64),(34,34),(28,28),(38,38),(16,16),(67,67),(6,57),(68,68),(3,3),(42,42),(2,2),(0,0),(44,61),(46,46),(47,47),(49,65),(45,45),(43,43),(41,41),(1,39),(37,37),(35,35),(33,33),(31,31),(29,29),(5,27),(25,25),(23,23),(21,21),(19,19),(17,17),(7,15),(13,13),(11,11),(8,9),(10,10),(12,12),(14,14),(4,18),(20,20),(22,22),(24,24),(26,26),(30,30),(32,66),(36,36),(40,40),(48,48),(50,50),(52,52)]
def ord55 : Row := [(53,54),(51,51),(44,49),(42,46),(38,47),(34,45),(28,43),(16,41),(6,39),(3,37),(2,35),(0,33),(31,68),(29,67),(27,64),(25,63),(23,62),(21,59),(19,58),(17,56),(15,60),(13,52),(11,50),(10,48),(12,40),(9,9),(14,36),(18,32),(20,30),(22,26),(24,24),(5,5),(1,7),(8,65),(4,61),(57,66)]
def ord56 : Row := [(53,53),(54,54),(51,51),(42,44),(38,46),(49,49),(34,47),(28,45),(16,43),(6,41),(3,39),(2,37),(0,35),(33,68),(31,67),(29,64),(27,63),(25,62),(23,59),(21,58),(19,19),(17,55),(15,52),(60,60),(13,50),(11,48),(10,40),(12,36),(9,9),(14,32),(18,30),(20,26),(22,24),(5,5),(7,7),(1,1),(8,8),(65,65),(4,4),(61,61),(66,66),(57,57)]
def ord57 : Row := [(58,58),(59,59),(53,60),(62,62),(63,63),(51,64),(34,34),(28,28),(67,67),(16,16),(38,38),(6,54),(42,42),(3,3),(68,68),(2,2),(0,0),(44,44),(46,46),(47,47),(49,61),(45,45),(43,43),(41,41),(39,65),(37,37),(35,35),(33,33),(31,31),(29,29),(1,27),(25,25),(23,23),(21,21),(19,19),(17,17),(5,15),(13,13),(11,11),(10,10),(7,9),(12,12),(14,14),(8,18),(20,20),(22,22),(24,24),(26,26),(30,30),(4,32),(36,36),(40,40),(48,48),(50,50),(52,52),(55,66),(56,56)]
def ord58 : Row := [(57,57),(53,53),(54,54),(51,51),(42,42),(38,44),(34,46),(49,49),(28,47),(16,45),(6,43),(3,41),(2,39),(0,37),(35,68),(33,67),(31,64),(29,63),(27,62),(25,59),(23,23),(21,56),(19,55),(17,52),(15,50),(13,48),(11,40),(10,36),(12,32),(9,9),(14,30),(18,26),(20,24),(22,22),(60,60),(5,5),(7,7),(1,1),(8,8),(65,65),(4,4),(61,61),(66,66)]
def ord59 : Row := [(57,57),(53,53),(54,54),(51,51),(38,42),(34,44),(28,46),(49,49),(16,47),(6,45),(3,43),(2,41),(0,39),(37,68),(35,67),(33,64),(31,63),(29,62),(27,27),(25,58),(23,56),(21,55),(19,52),(17,50),(15,48),(13,40),(11,36),(10,32),(12,30),(9,9),(14,26),(18,24),(20,22),(7,7),(5,5),(8,8),(1,1),(4,4),(65,65),(60,60),(61,61),(66,66)]
def ord60 : Row := [(53,57),(51,54),(62,62),(38,38),(34,34),(42,42),(28,28),(44,44),(16,16),(46,46),(6,49),(47,47),(3,3),(45,45),(2,2),(43,43),(0,0),(41,41),(68,68),(63,63),(67,67),(39,64),(37,37),(35,35),(33,33),(31,31),(29,29),(27,27),(25,25),(23,23),(21,21),(19,19),(17,17),(15,55),(52,52),(56,56),(50,50),(13,13),(48,48),(11,11),(40,40),(10,10),(36,36),(12,12),(9,32),(14,14),(30,30),(18,18),(26,26),(20,20),(24,24),(22,22),(58,58),(5,7),(1,8),(4,65),(59,59),(61,66)]
def ord61 : Row := [(62,62),(63,63),(53,64),(67,67),(68,68),(0,0),(16,16),(28,28),(6,51),(34,34),(3,3),(2,2),(38,38),(42,42),(44,54),(46,46),(47,47),(49,57),(45,45),(43,43),(41,41),(39,39),(37,37),(35,35),(33,33),(31,31),(29,29),(27,65),(25,25),(23,23),(21,21),(19,19),(17,17),(1,15),(13,13),(11,11),(10,10),(5,9),(12,12),(14,14),(7,18),(20,20),(22,22),(24,24),(26,26),(30,30),(8,32),(36,36),(40,40),(48,48),(50,50),(52,52),(4,55),(56,56),(58,58),(59,59),(60,66)]
def ord62 : Row := [(61,61),(53,53),(57,57),(51,51),(54,54),(60,60),(38,38),(34,42),(28,44),(16,46),(49,49),(6,47),(3,45),(2,43),(0,41),(39,68),(37,67),(35,64),(33,63),(31,31),(29,59),(27,58),(25,56),(23,55),(21,52),(19,50),(17,48),(15,40),(13,36),(11,32),(10,30),(12,26),(9,9),(14,24),(18,22),(20,20),(7,7),(5,5),(8,8),(1,1),(4,4),(65,65),(66,66)]
def ord63 : Row := [(61,61),(53,53),(57,57),(51,51),(54,54),(34,38),(28,42),(16,44),(6,46),(49,49),(3,47),(2,45),(0,43),(41,68),(60,60),(39,67),(37,64),(35,35),(33,62),(31,59),(29,58),(27,56),(25,55),(23,52),(21,50),(19,48),(17,40),(15,36),(13,32),(11,30),(10,26),(12,24),(9,9),(14,22),(18,20),(7,7),(5,5),(8,8),(1,1),(4,4),(65,65),(66,66)]
def ord64 : Row := [(53,61),(51,57),(54,54),(34,34),(28,38),(16,42),(6,44),(3,46),(49,49),(2,47),(0,45),(43,68),(41,67),(39,60),(37,63),(35,62),(33,59),(31,58),(29,56),(27,55),(25,52),(23,50),(21,48),(19,40),(17,36),(15,32),(13,30),(11,26),(10,24),(12,22),(14,20),(9,18),(7,7),(5,8),(1,4),(65,66)]
def ord65 : Row := [(67,67),(68,68),(0,0),(2,2),(3,3),(6,53),(16,16),(28,28),(34,34),(38,38),(42,42),(44,51),(46,46),(47,47),(49,54),(45,45),(43,43),(41,41),(39,57),(37,37),(35,35),(33,33),(31,31),(29,29),(27,61),(25,25),(23,23),(21,21),(19,19),(17,17),(15,15),(13,13),(11,11),(10,10),(1,9),(12,12),(14,14),(5,18),(20,20),(22,22),(40,40),(36,36),(24,24),(7,32),(26,26),(30,30),(48,48),(50,50),(52,52),(8,55),(56,56),(58,58),(4,60),(59,59),(62,62),(63,63),(64,66)]
def ord66 : Row := [(67,67),(68,68),(0,0),(2,2),(3,3),(1,6),(16,16),(28,28),(34,34),(38,38),(42,42),(5,44),(46,46),(47,47),(45,45),(7,49),(43,43),(41,41),(8,39),(21,21),(23,23),(37,37),(25,25),(19,19),(4,27),(17,17),(29,29),(35,35),(31,31),(33,33),(15,15),(13,13),(11,11),(9,53),(10,10),(12,12),(14,14),(18,51),(20,20),(22,22),(24,24),(26,26),(30,30),(32,54),(36,36),(40,40),(48,48),(50,50),(52,52),(55,57),(56,56),(58,58),(59,59),(60,61),(62,62),(63,63),(64,65)]
def ord67 : Row := [(66,66),(65,65),(53,53),(61,61),(51,51),(28,34),(57,57),(16,38),(54,54),(6,42),(3,44),(2,46),(49,49),(0,47),(45,68),(43,43),(41,64),(60,60),(39,63),(37,62),(35,59),(33,58),(31,56),(29,55),(27,52),(25,50),(23,48),(21,40),(19,36),(17,32),(15,30),(13,26),(11,24),(10,22),(12,20),(14,18),(9,9),(7,7),(8,8),(5,5),(4,4),(1,1)]
def ord68 : Row := [(66,66),(65,65),(53,53),(61,61),(51,51),(28,28),(16,34),(6,38),(54,54),(3,42),(57,57),(2,44),(0,46),(49,49),(47,47),(45,67),(43,64),(41,63),(60,60),(39,62),(37,59),(35,58),(33,56),(31,55),(29,52),(27,50),(25,48),(23,40),(21,36),(19,32),(17,30),(15,26),(13,24),(11,22),(10,20),(12,18),(14,14),(9,9),(7,7),(8,8),(5,5),(4,4),(1,1)]

def orders (i : ℕ) := (if i<34 then (if i<17 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then ord0 else ord1) else (if i<3 then ord2 else ord3)) else (if i<6 then (if i<5 then ord4 else ord5) else (if i<7 then ord6 else ord7))) else (if i<12 then (if i<10 then (if i<9 then ord8 else ord9) else (if i<11 then ord10 else ord11)) else (if i<14 then (if i<13 then ord12 else ord13) else (if i<15 then ord14 else (if i<16 then ord15 else ord16))))) else (if i<25 then (if i<21 then (if i<19 then (if i<18 then ord17 else ord18) else (if i<20 then ord19 else ord20)) else (if i<23 then (if i<22 then ord21 else ord22) else (if i<24 then ord23 else ord24))) else (if i<29 then (if i<27 then (if i<26 then ord25 else ord26) else (if i<28 then ord27 else ord28)) else (if i<31 then (if i<30 then ord29 else ord30) else (if i<32 then ord31 else (if i<33 then ord32 else ord33)))))) else (if i<51 then (if i<42 then (if i<38 then (if i<36 then (if i<35 then ord34 else ord35) else (if i<37 then ord36 else ord37)) else (if i<40 then (if i<39 then ord38 else ord39) else (if i<41 then ord40 else ord41))) else (if i<46 then (if i<44 then (if i<43 then ord42 else ord43) else (if i<45 then ord44 else ord45)) else (if i<48 then (if i<47 then ord46 else ord47) else (if i<49 then ord48 else (if i<50 then ord49 else ord50))))) else (if i<60 then (if i<55 then (if i<53 then (if i<52 then ord51 else ord52) else (if i<54 then ord53 else ord54)) else (if i<57 then (if i<56 then ord55 else ord56) else (if i<58 then ord57 else (if i<59 then ord58 else ord59)))) else (if i<64 then (if i<62 then (if i<61 then ord60 else ord61) else (if i<63 then ord62 else ord63)) else (if i<66 then (if i<65 then ord64 else ord65) else (if i<67 then ord66 else (if i<68 then ord67 else ord68)))))))

end Orchard69
end

/- ## 12. Kernel checks of the certificate -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

set_option maxHeartbeats 1500000 in
theorem exact_location : checkIx (placeOK sites 69) 69 = true := by decide +kernel

theorem exact_curve : curveSize sites 69 = 54 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem exact_total : richTotal orders 69 = 3210 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem exact_rows : checkIx (rowOK sites orders 69) 69 = true := by decide +kernel

end Orchard69
end

/- ## 13. From integer signs to real slopes -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

open Finset
open scoped Classical

structure Diagram (s : Sheet) (n : ℕ) where
  F : Field69
  loc : ℕ → Vec ℝ
  check : ∀ i, i < n → Matches F (loc i) (approx s i)
  pos : ∀ i, i < n → 0 < (loc i).z
  mono : StrictMonoOn (fun i => coord (loc i).pt) (Set.Iio n)

variable {s : Sheet} {t : Table} {n i j k : ℕ}

theorem diagram_of_test (h : checkIx (placeOK s n) n = true) : Nonempty (Diagram s n) := by
  obtain ⟨F,v,hv⟩ := basis_valid
  let loc (i : ℕ) := read v (s i)
  have hc (i) (a : i < n) := from_check h a
  simp only [placeOK,Bool.and_eq_true] at hc
  have check (i) (a : i < n) : Matches F (loc i) (approx s i) :=
    read_valid hv (s i) (hc i a).1.1
  have pos (i) (a : i < n) := (z_valid (check i a)).pos (hc i a).1.2
  refine ⟨F,loc,check,pos,strictMonoOn_of_lt_add_one Set.ordConnected_Iio ?_⟩
  intro i _ hi hj
  change i+1 < n at hj
  have e := (hc i hi).2
  rw [if_pos hj] at e
  exact turn_pos (pos i hi) (pos (i+1) hj) ((turn_valid (check i hi) (check _ hj)).pos e)

namespace Diagram

variable (d : Diagram s n)

def draw (i : ℕ) : Pt := (d.loc i).pt

def marks := (range n).image d.draw

lemma increasing (ij : i < j) (hj : j < n) :
    coord (d.draw i) < coord (d.draw j) := d.mono (ij.trans hj) hj ij

lemma different (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    coord (d.draw i) ≠ coord (d.draw j) := d.mono.injOn.ne hi hj ne

lemma inj : Set.InjOn d.draw ↑(range n) := by
  intro i hi j hj eq
  exact d.mono.injOn (mem_range.mp hi) (mem_range.mp hj) (congrArg coord eq)

lemma mem (hi : i < n) : d.draw i ∈ d.marks :=
  mem_image_of_mem _ (mem_range.mpr hi)

lemma size : d.marks.card=n := (card_image_of_injOn d.inj).trans (card_range _)

def view (i j : ℕ) := slope (d.draw i) (d.draw j)

lemma gap (hi : i < n) (hj : j < n) (hk : k < n) (ij : i ≠ j) (ik : i ≠ k) :
    d.view i k - d.view i j = det3 (d.loc i) (d.loc j) (d.loc k) /
      ((d.loc i).z*(d.loc j).z*(d.loc k).z) /
      ((coord (d.draw j)-coord (d.draw i))*(coord (d.draw k)-coord (d.draw i))) := by
  unfold view
  rw [slope_diff (d.different hi hj ij) (d.different hi hk ik)]
  exact congrArg (· / _) (diff_det (d.pos i hi) (d.pos j hj) (d.pos k hk))

lemma equal (hi : i < n) (hj : j < n) (hk : k < n) (ij : i ≠ j) (ik : i ≠ k)
    (test : together s i j k=true) : d.view i j = d.view i k := by
  have h := (det_valid (d.check _ hi) (d.check _ hj) (d.check _ hk)).eq_zero test
  apply Eq.symm
  rw [← sub_eq_zero, d.gap hi hj hk ij ik, h,zero_div,zero_div]

lemma smaller (hi : i < n) (hj : j < n) (hk : k < n) (ij : i ≠ j) (ik : i ≠ k)
    (test : before s i j k=true) : d.view i j < d.view i k := by
  rw [← sub_pos, d.gap hi hj hk ij ik]
  have z := mul_pos (mul_pos (d.pos i hi) (d.pos j hj)) (d.pos k hk)
  have h := det_valid (d.check _ hi) (d.check _ hj) (d.check _ hk)
  unfold before at test
  split at test
  · rename_i e
    refine div_pos (div_pos (h.pos test) z) ?_
    rcases e with ⟨u,v⟩ | ⟨u,v⟩
    · exact mul_pos (sub_pos.mpr (d.increasing u hj)) (sub_pos.mpr (d.increasing v hk))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (d.increasing u hi)) (sub_neg.mpr (d.increasing v hi))
  rename_i e
  refine div_pos_of_neg_of_neg (div_neg_of_neg_of_pos (h.neg test) z) ?_
  rcases lt_or_gt_of_ne ij with u|u
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr (d.increasing u hj))
      (sub_neg.mpr (d.increasing (by omega : k < i) hi))
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (d.increasing u hi))
    (sub_pos.mpr (d.increasing (by omega : i < k) hk))

end Diagram

end Orchard69
end

/- ## 14. The geometry of a row -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

open Finset
open scoped Classical

variable {s : Sheet} {t : Table} {n i j k : ℕ} {u : Block} {r : Row}

def group (u : Block) : Finset ℕ := {u.1,u.2}

def indices : Row → Finset ℕ
  | [] => ∅
  | b::r => group b ∪ indices r

def linked (f : ℕ → ℝ) (U : Finset ℕ) :=
  U.filter fun i => ∃ j ∈ U, i≠j ∧ f i = f j

def Thin (f : ℕ → ℝ) (U : Finset ℕ) :=
  ∀ c, (U.filter fun i => f i=c).card ≤ 2

lemma linked_union {f : ℕ → ℝ} {S T : Finset ℕ}
    (lt : ∀ i ∈ S, ∀ j ∈ T, f i < f j) :
    linked f (S ∪ T) = linked f S ∪ linked f T := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,j,hj,nij,e⟩ := mem_filter.mp hi
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact mem_union_left _ (mem_filter.mpr ⟨a,j,b,nij,e⟩)
    · exact ((lt i a j b).ne e).elim
    · exact ((lt j b i a).ne e.symm).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨a,j,b,nij,e⟩)
  intro hi
  rcases mem_union.mp hi with a|a
  · obtain ⟨a,j,b,nij,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_union_left _ a,j,mem_union_left _ b,nij,e⟩
  obtain ⟨a,j,b,nij,e⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_union_right _ a,j,mem_union_right _ b,nij,e⟩

lemma thin_union {f : ℕ → ℝ} {S T : Finset ℕ} (a : Thin f S) (b : Thin f T)
    (lt : ∀ i ∈ S, ∀ j ∈ T, f i < f j) : Thin f (S ∪ T) := by
  intro c
  rw [filter_union]
  by_cases e : (S.filter fun i => f i=c).Nonempty
  · obtain ⟨i,hi⟩ := e
    obtain ⟨u,w⟩ := mem_filter.mp hi
    have h : (T.filter fun j => f j=c) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨v,q⟩ := mem_filter.mp hj
      exact (lt i u j v).ne (w.trans q.symm)
    rw [h,union_empty]
    exact a c
  rw [not_nonempty_iff_eq_empty.mp e,empty_union]
  exact b c

lemma group_mem : i ∈ group u ↔ i=u.1 ∨ i=u.2 := by simp [group]

lemma group_card (u : Block) : (group u).card = if u.1=u.2 then 1 else 2 := by
  by_cases h : u.1=u.2 <;> simp [h,group]

lemma group_linked {f : ℕ → ℝ} (h : f u.1=f u.2) :
    (linked f (group u)).card = if u.1=u.2 then 0 else 2 := by
  split
  · rename_i e
    simp [linked,group,e]
  rename_i e
  have eq : linked f (group u)=group u := by
    refine Subset.antisymm (filter_subset ..) ?_
    intro i hi
    apply mem_filter.mpr
    refine ⟨hi,?_⟩
    rcases group_mem.mp hi with rfl|rfl
    · exact ⟨u.2,group_mem.mpr (.inr rfl),e,h⟩
    exact ⟨u.1,group_mem.mpr (.inl rfl),Ne.symm e,h.symm⟩
  rw [eq,group_card,if_neg e]

structure Correct (d : Diagram s n) (i : ℕ) (r : Row) : Prop where
  range : ∀ j ∈ indices r, j < n ∧ j ≠ i
  order : ∀ j, j < n → j ≠ i → nextOK s i j r = true →
    ∀ k ∈ indices r, d.view i j < d.view i k
  total : (indices r).card=length r
  sparse : Thin (d.view i) (indices r)
  count : (linked (d.view i) (indices r)).card = many r

lemma correct_chain (d : Diagram s n) (hi : i<n) (test : chain s n i r = true) :
    Correct d i r := by
  induction r with
  | nil =>
    constructor <;> simp [indices, Thin, length, linked, many]
  | cons u r ih =>
    rw [chain,Bool.and_eq_true,Bool.and_eq_true] at test
    obtain ⟨⟨b,e⟩,z⟩ := test
    have p := ih z
    simp only [blockOK,Bool.and_eq_true,decide_eq_true_eq] at b
    obtain ⟨⟨⟨⟨lu,lv⟩,ui⟩,vi⟩,q⟩ := b
    have eq : d.view i u.1 = d.view i u.2 := by
      split at q
      · rename_i g
        rw [g]
      exact d.equal hi lu lv ui.symm vi.symm q
    have same : ∀ k ∈ group u, d.view i k = d.view i u.1 := by
      intro k a
      rcases group_mem.mp a with rfl|rfl
      · rfl
      exact eq.symm
    have lt : ∀ j ∈ group u, ∀ k ∈ indices r, d.view i j < d.view i k := by
      intro j a k b
      rw [same _ a]
      exact p.order u.1 lu ui e k b
    have dis : Disjoint (group u) (indices r) :=
      disjoint_left.mpr fun j a b => (lt _ a _ b).ne rfl
    constructor
    · intro j a
      rcases mem_union.mp a with v|v
      · rcases group_mem.mp v with rfl|rfl
        · exact ⟨lu,ui⟩
        exact ⟨lv,vi⟩
      exact p.range _ v
    · intro j lj ji nxt k b
      have g := d.smaller hi lj lu ji.symm ui.symm nxt
      rcases mem_union.mp b with c|c
      · rwa [same _ c]
      exact g.trans (p.order u.1 lu ui e k c)
    · rw [indices, card_union_of_disjoint dis,group_card,p.total,length]
    · apply thin_union _ p.sparse lt
      intro c
      refine (card_filter_le ..).trans ?_
      rw [group_card];split <;> decide
    rw [indices, linked_union lt,card_union_of_disjoint (dis.mono
      (show linked (d.view i) (group u) ⊆ group u from filter_subset ..)
      (show linked (d.view i) (indices r) ⊆ indices r from filter_subset ..)),
      group_linked eq,p.count,many]

theorem row_facts (d : Diagram s n) (hi : i < n) (h : passRow s n i r=true) :
    Thin (d.view i) ((range n).erase i) ∧
    (linked (d.view i) ((range n).erase i)).card = many r := by
  simp only [passRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have p := correct_chain d hi h.2
  have eq : indices r = (range n).erase i := by
    apply eq_of_subset_of_card_le
    · intro j a
      exact mem_erase.mpr ⟨(p.range _ a).2,mem_range.mpr (p.range _ a).1⟩
    rw [card_erase_of_mem (mem_range.mpr hi),card_range,p.total]
    omega
  rw [← eq]
  exact ⟨p.sparse,p.count⟩

end Orchard69
end

/- ## 15. The line cap and the number of ordered pairs -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

open Finset
open scoped Classical

lemma line_iff {p q r : Pt} (ne1 : coord p ≠ coord q) (ne2 : coord p ≠ coord r) :
    r ∈ line[ℝ,p,q] ↔ slope p q = slope p r := by
  have n := sub_ne_zero.mpr ne1.symm
  have n2 := sub_ne_zero.mpr ne2.symm
  rw [eq_comm (a:=slope p q),← sub_eq_zero,slope_diff ne1 ne2,div_eq_zero_iff,
    or_iff_left (mul_ne_zero n n2),mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [diff,coord,AffineMap.lineMap_apply_module]
    ring
  intro e
  refine ⟨(coord r - coord p)/(coord q - coord p),?_⟩
  rw [AffineMap.lineMap_apply_module]
  unfold diff coord at e
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  · unfold coord
    linear_combination e
  · unfold coord
    linear_combination -e

theorem sumIx_finset (f : ℕ → ℕ) (n : ℕ) :
    sumIx f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumIx]
  | succ n ih => rw [sumIx,sum_range_succ,ih,add_comm]

variable {s : Sheet} {t : Table} {n i j k : ℕ}

namespace Diagram
variable (d : Diagram s n)

lemma view_line (hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (ik : i≠k) :
    d.draw k ∈ line[ℝ,d.draw i,d.draw j] ↔ d.view i j = d.view i k :=
  line_iff (d.different hi hj ij) (d.different hi hk ik)

lemma unequal (hi : i<n) (hj : j<n) (ij : i≠j) : d.draw i ≠ d.draw j :=
  d.inj.ne (mem_range.mpr hi) (mem_range.mpr hj) ij

lemma at_most_three (valid : checkIx (rowOK s t n) n=true) :
    Green69.AtMostOnLine 3 d.marks := by
  intro S hs col
  by_cases h : S.card ≤ 1
  · omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (lt_of_not_ge h)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hp)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (hs hq)
  have ij : i≠j := fun e => pq (congrArg d.draw e)
  rw [mem_range] at hi hj
  let E := ((range n).erase i).filter fun k => d.view i k=d.view i j
  have few : E.card ≤ 2 := (row_facts d hi (r:=t i) (from_check valid hi)).1 (d.view i j)
  have sub : S ⊆ insert (d.draw i) (E.image d.draw) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (hs hx)
    by_cases v : k=i
    · exact mem_insert.mpr (.inl (congrArg d.draw v))
    have l := col.mem_affineSpan_of_mem_of_ne hp hq hx pq
    have e := (d.view_line hi hj (mem_range.mp hk) ij (Ne.symm v)).mp l
    exact mem_insert.mpr (.inr (mem_image_of_mem _
      (show k ∈ E from mem_filter.mpr ⟨mem_erase.mpr ⟨v,hk⟩,e.symm⟩)))
  exact (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.succ_le_succ (card_image_le.trans few)))

def rich (A : Finset Pt) := (A ×ˢ A).filter fun p =>
  p.1 ≠ p.2 ∧ ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2]

lemma rich_row (hi : i<n) :
    (linked (d.view i) ((range n).erase i)).card =
      ((rich d.marks).filter fun p => p.1=d.draw i).card := by
  apply card_bij (fun j _ => (d.draw i,d.draw j))
  · intro j h
    obtain ⟨jok,k,kok,jk,eq⟩ := mem_filter.mp h
    obtain ⟨ji,hj⟩ := mem_erase.mp jok
    obtain ⟨ki,hk⟩ := mem_erase.mp kok
    rw [mem_range] at hj hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨d.mem hi,d.mem hj⟩,
      d.unequal hi hj ji.symm,d.draw k,d.mem hk,d.unequal hk hi ki,d.unequal hk hj jk.symm,
      (d.view_line hi hj hk ji.symm ki.symm).mpr eq⟩,rfl⟩
  · intro j a k b e
    exact d.inj (mem_erase.mp (mem_filter.mp a).1).2 (mem_erase.mp (mem_filter.mp b).1).2
      (Prod.mk.inj e).2
  rintro ⟨p,q⟩ h
  obtain ⟨h,e⟩ := mem_filter.mp h
  change p=d.draw i at e
  subst p
  obtain ⟨m,ne,z,hz,zi,zq,l⟩ := mem_filter.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_product.mp m).2
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have ij : i≠j := fun e => ne (congrArg d.draw e)
  have ki : k≠i := fun e => zi (congrArg d.draw e)
  have kj : k≠j := fun e => zq (congrArg d.draw e)
  exact ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ij.symm,hj⟩,k,mem_erase.mpr ⟨ki,hk⟩,kj.symm,
    (d.view_line hi (mem_range.mp hj) (mem_range.mp hk) ij ki.symm).mp l⟩,rfl⟩

lemma rich_total (valid : checkIx (rowOK s t n) n=true) :
    Green69.numPairsWithThird d.marks = richTotal t n := by
  change (rich d.marks).card=_
  have h : Set.MapsTo Prod.fst (↑(rich d.marks) : Set (Pt × Pt)) (d.marks:Set Pt) := by
    intro p e
    change p ∈ rich d.marks at e
    exact (mem_product.mp (mem_filter.mp e).1).1
  rw [card_eq_sum_card_fiberwise h,marks,sum_image d.inj,richTotal,sumIx_finset]
  apply sum_congr rfl
  intro i hi
  refine (d.rich_row (mem_range.mp hi)).symm.trans ?_
  exact (row_facts d (mem_range.mp hi) (r:=t i) (from_check valid (mem_range.mp hi))).2

end Diagram

end Orchard69
end

/- ## 16. Degree-three polynomials in the affine chart -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

open Finset
open scoped Classical

abbrev PlanePoly := MvPolynomial (Fin 2) ℝ

def evP (p : PlanePoly) (x y : ℝ) := MvPolynomial.eval ![x,y] p

def Ten (p : PlanePoly) : Prop :=
  ∃ a b c d e f g h i j : ℝ, ∀ x y, evP p x y =
      a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3

lemma Ten.add {p q : PlanePoly} (hp : Ten p) (hq : Ten q) : Ten (p+q) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,u⟩ := hp
  obtain ⟨a',b',c',d',e',f',g',h',i',j',w⟩ := hq
  refine ⟨a+a',b+b',c+c',d+d',e+e',f+f',g+g',h+h',i+i',j+j',?_⟩
  intro x y
  rw [show evP (p+q) x y = evP p x y + evP q x y from map_add ..,u,w]
  ring

lemma Ten.mono (v : Fin 2 →₀ ℕ) (c : ℝ) (d : v 0 + v 1 ≤ 3) :
    Ten (MvPolynomial.monomial v c) := by
  have ev (x y : ℝ) : evP (MvPolynomial.monomial v c) x y = c*(x^(v 0)*y^(v 1)) := by
    rw [evP,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    rfl
  have opts : (v 0 = 0 ∧ v 1 = 0) ∨
      (v 0 = 1 ∧ v 1 = 0) ∨
      (v 0 = 0 ∧ v 1 = 1) ∨
      (v 0 = 2 ∧ v 1 = 0) ∨
      (v 0 = 1 ∧ v 1 = 1) ∨
      (v 0 = 0 ∧ v 1 = 2) ∨
      (v 0 = 3 ∧ v 1 = 0) ∨
      (v 0 = 2 ∧ v 1 = 1) ∨
      (v 0 = 1 ∧ v 1 = 2) ∨
      (v 0 = 0 ∧ v 1 = 3) := by omega
  rcases opts with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
  · refine ⟨c,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,c,0,0,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,c,0,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,c,0,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,c,0,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,c,0,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,c,0,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,0,c,0,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,0,0,c,0,?_⟩
    intro x y; rw [ev,r,s]; ring
  · refine ⟨0,0,0,0,0,0,0,0,0,c,?_⟩
    intro x y; rw [ev,r,s]; ring

lemma ten {p : PlanePoly} (h : p.totalDegree ≤ 3) : Ten p := by
  have claim (s : Finset (Fin 2 →₀ ℕ)) (sub : s ⊆ p.support) :
      Ten (∑ v ∈ s, MvPolynomial.monomial v (MvPolynomial.coeff v p)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      refine ⟨0,0,0,0,0,0,0,0,0,0,?_⟩
      simp [evP]
    | @insert a s ne ih =>
      rw [sum_insert ne]
      refine Ten.add (Ten.mono _ _ ?_) (ih (subset_insert _ _ |>.trans sub))
      have t := (MvPolynomial.le_totalDegree (sub (mem_insert_self a s))).trans h
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at t
      exact t
  exact p.as_sum.symm ▸ claim p.support Subset.rfl

def den {R : Type} [CommRing R] (x : R) := 1-4*x+7*x^2
def num {R : Type} [CommRing R] (x : R) := 1-6*x+3*x^2+10*x^3

def E (p : Pt) : Prop := num p.1-den p.1*p.2 = 0

lemma den_pos (x : ℝ) : 0 < den x := by
  unfold den
  nlinarith [sq_nonneg (7*x-2)]

lemma graph_iff {p : Pt} : E p ↔ p.2=num p.1 / den p.1 := by
  unfold E
  rw [eq_div_iff (den_pos _).ne',mul_comm,sub_eq_zero,eq_comm]

lemma vec_graph (p : Vec ℝ) (h : 0 < p.z) : E p.pt ↔ acnode p=0 := by
  unfold E num den acnode Vec.pt
  simp only
  field_simp
  ring_nf

end Orchard69
end

/- ## 17. Uniqueness after ten points on the graph -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

open Finset
open scoped Classical

def along (a b c d e f g h i j : ℝ) : ℝ[X] :=
  C a*(den X)^3 +
  C b*X*(den X)^3 +
  C c*(num X)*(den X)^2 +
  C d*X^2*(den X)^3 +
  C e*X*(num X)*(den X)^2 +
  C f*(num X)^2*(den X) +
  C g*X^3*(den X)^3 +
  C h*X^2*(num X)*(den X)^2 +
  C i*X*(num X)^2*(den X) +
  C j*(num X)^3

lemma along_degree (a b c d e f g h i j : ℝ) : (along a b c d e f g h i j).natDegree ≤ 9 := by
  unfold along den num
  compute_degree!

lemma along_eval (a b c d e f g h i j x y : ℝ) (eq : y=num x / den x) :
    (along a b c d e f g h i j).eval x =
      den x ^ 3 * (a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3) := by
  have n := (den_pos x).ne'
  have q : y*den x = num x := (eq_div_iff n).mp eq
  have d0 : (den (X:ℝ[X])).eval x = den x := by simp [den]
  have n0 : (num (X:ℝ[X])).eval x = num x := by simp [num]
  simp only [along,d0,n0,eval_add,eval_mul,eval_pow,eval_C,eval_X,← q]
  ring

set_option maxHeartbeats 1300000 in
lemma cross_zero (a b c d e f g h i j : ℝ) (hz : along a b c d e f g h i j = 0)
    (x y : ℝ) :
    (a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3) = a*(num x - den x*y) := by
  have h0 (t : ℝ) : (along a b c d e f g h i j).eval t = 0 := by rw [hz,eval_zero]
  have t0 := h0 (-4)
  have t1 := h0 (-3)
  have t2 := h0 (-2)
  have t3 := h0 (-1)
  have t4 := h0 (0)
  have t5 := h0 (1)
  have t6 := h0 (2)
  have t7 := h0 (3)
  have t8 := h0 (4)
  norm_num [along,num,den] at t0 t1 t2 t3 t4 t5 t6 t7 t8
  have eqb : b = -6*a := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqc : c = -1*a := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqd : d = 3*a := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqe : e = 4*a := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqf : f = 0 := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqg : g = 10*a := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqh : h = -7*a := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqi : i = 0 := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  have eqj : j = 0 := by linarith only [t0,t1,t2,t3,t4,t5,t6,t7,t8]
  rw [eqb,eqc,eqd,eqe,eqf,eqg,eqh,eqi,eqj]
  unfold num den
  ring

theorem cubic_rigidity {p : PlanePoly} (pn : p ≠ 0) (deg : p.totalDegree ≤ 3)
    {T : Finset Pt} (ne : 9 < T.card)
    (onE : ∀ q ∈ T, E q) (onP : ∀ q ∈ T, evP p q.1 q.2=0) :
    ∀ q : Pt, evP p q.1 q.2=0 → E q := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,hp⟩ := ten deg
  have inj : Set.InjOn Prod.fst (T:Set Pt) := by
    intro m hm n hn e
    exact Prod.ext e (by rw [graph_iff.mp (onE _ hm),graph_iff.mp (onE _ hn),e])
  have z : along a b c d e f g h i j=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image Prod.fst)
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      rw [along_eval _ _ _ _ _ _ _ _ _ _ _ _ (graph_iff.mp (onE _ hq)),
        ← hp,onP _ hq,mul_zero]
    rw [card_image_of_injOn inj]
    exact (along_degree ..).trans_lt ne
  have u (x y) : evP p x y = a*(num x-den x*y) := (hp x y).trans
    (cross_zero _ _ _ _ _ _ _ _ _ _ z x y)
  have an : a≠0 := by
    intro eq
    apply pn
    apply MvPolynomial.funext
    intro v
    have two : v = ![v 0,v 1] := by ext k; fin_cases k <;> rfl
    rw [two,map_zero]
    exact (u _ _).trans (by rw [eq,zero_mul])
  intro q hq
  rw [u] at hq
  exact (mul_eq_zero.mp hq).resolve_left an

end Orchard69
end

/- ## 18. The maximum and the two final statements -/

noncomputable section
namespace Orchard69
open Polynomial NumberField
open scoped IntermediateField

open Finset
open scoped Classical

section
open MvPolynomial
def equation : PlanePoly :=
  let x : PlanePoly := MvPolynomial.X 0
  ((1-MvPolynomial.C 6*x)+MvPolynomial.C 3*x^2+MvPolynomial.C 10*x^3) -
  (1-MvPolynomial.C 4*x+MvPolynomial.C 7*x^2)*MvPolynomial.X 1

lemma equation_deg : equation.totalDegree ≤ 3 := by
  let x : PlanePoly := MvPolynomial.X 0
  have sm (r : ℝ) (j : ℕ) :
      (MvPolynomial.C r*x^j).totalDegree ≤ j :=
    (totalDegree_mul ..).trans (by simp [x,totalDegree_X_pow])
  have sl (r : ℝ) : (1-MvPolynomial.C r*x).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (by simp) (by simpa using sm r 1))
  have a : (1-MvPolynomial.C 6*x+MvPolynomial.C 3*x^2).totalDegree ≤ 2 :=
    (totalDegree_add ..).trans (max_le ((sl _).trans (by decide)) (sm ..))
  have b : (1-MvPolynomial.C 4*x+MvPolynomial.C 7*x^2).totalDegree ≤ 2 :=
    (totalDegree_add ..).trans (max_le ((sl _).trans (by decide)) (sm ..))
  apply (totalDegree_sub ..).trans
  refine max_le ((totalDegree_add ..).trans (max_le (a.trans (by decide)) (sm ..))) ?_
  exact (totalDegree_mul ..).trans (by rw [totalDegree_X];exact Nat.add_le_add_right b 1)

lemma equation_eval (p : Pt) : evP equation p.1 p.2 = num p.1 - den p.1*p.2 := by
  simp [evP,equation,num,den,map_ofNat]

lemma equation_ne : equation ≠ 0 := by
  intro h
  have e := equation_eval (0,0)
  rw [h] at e
  norm_num [evP,num,den] at e
end

lemma Est.small_iff {F : Field69} {d : ℕ} {x : ℝ} {m : ℤ} (h : Est F d x m budget) :
    near d m=true ↔ x=0 := by
  refine ⟨h.eq_zero,fun e => ?_⟩
  subst x
  cases a : low d m with
  | true => exact (h.neg a).false.elim
  | false =>
    cases b : high d m with
    | true => exact (h.pos b).false.elim
    | false => simp [near,a,b]

namespace Diagram
variable {s : Sheet} {n i : ℕ} (d : Diagram s n)

lemma trace_iff (hi : i<n) : onCode s i=true ↔ E (d.draw i) :=
  (curve_valid (d.check _ hi)).small_iff.trans (vec_graph _ (d.pos i hi)).symm

lemma trace_count : (d.marks.filter E).card = curveSize s n := by
  rw [marks,filter_image,card_image_of_injOn (d.inj.mono (Finset.coe_subset.mpr (filter_subset ..))),
    curveSize,sumIx_finset]
  rw [Finset.sum_congr (s₂:=range n) (g:=fun i => if E (d.draw i) then (1:ℕ) else 0)
    rfl (fun i hi => by simp only [d.trace_iff (mem_range.mp hi)])]
  simp

lemma trace_cubic : Green69.OnCubic (d.marks.filter E) := by
  refine ⟨equation,equation_ne,equation_deg,?_⟩
  intro p h
  exact (equation_eval p).trans (mem_filter.mp h).2

lemma trace_maximal (card : n=69) (count : curveSize s n=54)
    (S : Finset Pt) (sub : S ⊆ d.marks) (hc : Green69.OnCubic S) : S.card ≤ 54 := by
  let U := d.marks.filter E
  have su : U.card = 54 := d.trace_count.trans count
  have sm : d.marks.card=69 := d.size.trans card
  by_contra! many
  have num : 9 < (S ∩ U).card := by
    have le := card_le_card (union_subset sub (show U ⊆ d.marks from filter_subset ..))
    have es := card_union_add_card_inter S U
    omega
  obtain ⟨p,pn,deg,z⟩ := hc
  have cover := cubic_rigidity pn deg num (fun _ q => (mem_filter.mp (mem_inter.mp q).2).2)
    (fun x q => z _ (mem_inter.mp q).1)
  have ss : S ⊆ U := fun x hx => mem_filter.mpr ⟨sub hx,cover _ (z _ hx)⟩
  exact many.not_ge ((card_le_card ss).trans su.le)

end Diagram

/-- A sharp-density example. The exact ordered pair count is 3210 and
the largest cubic contains exactly 54 of the 69 points. -/
theorem sixty_nine :
    ∃ A : Finset (ℝ × ℝ), A.card=69 ∧ Green69.AtMostOnLine 3 A ∧
      Green69.numPairsWithThird A = 3210 ∧
      (∃ S ⊆ A, S.card=54 ∧ Green69.OnCubic S) ∧
      ∀ S ⊆ A, Green69.OnCubic S → S.card ≤ 54 := by
  obtain ⟨d⟩ := diagram_of_test exact_location
  exact ⟨d.marks,d.size,d.at_most_three exact_rows,(d.rich_total exact_rows).trans exact_total,
    ⟨d.marks.filter E,filter_subset ..,d.trace_count.trans exact_curve,d.trace_cubic⟩,
    d.trace_maximal rfl exact_curve⟩

/-- Even at line cap three and density two-thirds, the limiting
point fraction cannot be used without a loss at finite size. -/
theorem finite_loss :
    ∃ A : Finset (ℝ × ℝ), A.card=69 ∧ Green69.AtMostOnLine 3 A ∧
      (2/3:ℝ)*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A ∧
      ∀ S ⊆ A, Green69.OnCubic S → (S.card:ℝ) < ((1+1/Real.sqrt 3)/2)*A.card := by
  obtain ⟨A,hA,hk,hp,_,maximal⟩ := sixty_nine
  refine ⟨A,hA,hk,by rw [hA,hp];norm_num,?_⟩
  intro S hs cub
  rw [hA]
  have z : (S.card:ℝ) ≤ 54 := by exact_mod_cast maximal S hs cub
  apply lt_of_le_of_lt z
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have p := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  push_cast
  field_simp
  nlinarith

end Orchard69
end
