import AlgebraicEnds

/-! # Two coefficients of a secant polynomial

The abscissae of the intersections of F with a moving line through
a given pivot are roots of a univariate polynomial. Remove the pivot
once if it is on F. We compute the degree and the two highest coefficients
of the remaining polynomial for a generic slope. An affine identification
of two such lists of roots gives an equation between the pivot coordinates
and the affine shift by comparing the ratios of the two coefficients.

See GreenAxis.ratio_identity. Generic slopes are handled with the atTop
filter on the real line. All computations are over the reals.
-/

/- # The slope polynomial of each homogeneous part -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open Polynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}

abbrev Mono := Fin 2 →₀ ℕ

def weight (e : Mono) := e 0 + e 1

lemma weight_eq (e : Mono) : weight e=e.sum fun _ i => i := by
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  rfl

lemma weight_le {e : Mono} (h : e ∈ F.support) : weight e ≤ F.totalDegree :=
  (weight_eq e).trans_le (MvPolynomial.le_totalDegree h)

lemma max_term (h : F ≠ 0) : ∃ e ∈ F.support, weight e=F.totalDegree := by
  obtain ⟨i,hi,b⟩ := Finset.exists_mem_eq_sup F.support (MvPolynomial.support_nonempty.mpr h) weight
  have e : F.support.sup weight=F.totalDegree :=
    Finset.sup_congr rfl fun e _ => weight_eq e
  rw [e] at b
  exact ⟨i,hi,b.symm⟩

lemma weight_unique {e f : Mono} (h : weight e=weight f) (s : e 1=f 1) : e=f := by
  unfold weight at h
  have t : e 0=f 0 := by omega
  ext i
  fin_cases i <;> assumption

def slopePoly (F : Curve) (d : ℕ) : Polynomial ℝ :=
  ∑ e ∈ F.support, if weight e=d then C (MvPolynomial.coeff e F)*X^(e 1) else 0

lemma slope_coeff {e : Mono} (he : e ∈ F.support) :
    (slopePoly F (weight e)).coeff (e 1)=MvPolynomial.coeff e F := by
  rw [slopePoly,finsetSum_coeff]
  rw [sum_eq_single_of_mem e he]
  · simp
  intro f _ ne
  by_cases h : weight f=weight e
  · have u : e 1 ≠ f 1 := fun q => ne (weight_unique h q.symm)
    simp [h,u]
  simp [h]

lemma slope_ne (h : F ≠ 0) : slopePoly F F.totalDegree ≠ 0 := by
  obtain ⟨e,he,b⟩ := max_term h
  intro u
  have q := slope_coeff he
  rw [b,u,coeff_zero] at q
  exact MvPolynomial.mem_support_iff.mp he q.symm

lemma eventually_nonzero (h : f ≠ 0) : ∀ᶠ t : ℝ in atTop, f.eval t ≠ 0 := by
  obtain ⟨b,v⟩ := (finite_setOfPred_isRoot h).bddAbove
  filter_upwards [eventually_gt_atTop b] with t ht
  exact fun q => ht.not_ge (v q)

lemma eventually_same (e : ∀ᶠ t : ℝ in atTop, f.eval t=g.eval t) : f=g := by
  by_contra n
  obtain ⟨t,a,b⟩ := (e.and (eventually_nonzero (sub_ne_zero.mpr n))).exists
  exact b (by rw [eval_sub,a,sub_self])

end GreenAxis
end

/- # The two highest coefficients after an affine change -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open Polynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}

def linear (a b : ℝ) : Polynomial ℝ := C a*X+C b

@[simp] lemma eval_linear (a b x : ℝ) : (linear a b).eval x=a*x+b := by simp [linear]

lemma linear_small (a b : ℝ) : (linear a b).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans (max_le (by simpa using natDegree_C_mul_le a X) (by simp))

lemma linear_power (a b : ℝ) (i : ℕ) : ((linear a b)^i).natDegree ≤ i :=
  (natDegree_pow_le ..).trans (by simpa using Nat.mul_le_mul_left i (linear_small a b))

lemma coeff_linear (f : Polynomial ℝ) (a b : ℝ) (n : ℕ) :
    (f*linear a b).coeff (n+1)=f.coeff n*a+f.coeff (n+1)*b := by
  rw [linear,mul_add,← mul_assoc,coeff_add,coeff_mul_X,coeff_mul_C,coeff_mul_C]

lemma linear_top (a b : ℝ) (i : ℕ) : ((linear a b)^i).coeff i=a^i := by
  induction i with
  | zero => simp
  | succ i e =>
    rw [pow_succ,coeff_linear,coeff_eq_zero_of_natDegree_lt
      ((linear_power a b i).trans_lt (Nat.lt_succ_self _)),e,zero_mul,add_zero,pow_succ]

lemma linear_next (a b : ℝ) (i : ℕ) :
    ((linear a b)^(i+1)).coeff i=(i+1:ℝ)*a^i*b := by
  induction i with
  | zero => simp [linear]
  | succ i e =>
    rw [pow_succ _ (i+1),coeff_linear,e,linear_top]
    push_cast
    ring

lemma affine_expansion (h : f.natDegree ≤ n) (a b : ℝ) :
    f.comp (linear a b)=∑ i ∈ range (n+1), C (f.coeff i)*(linear a b)^i := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le h)]
  simp [Polynomial.sum_comp,mul_comp,pow_comp]

lemma affine_coeff (h : f.natDegree ≤ n) (a b : ℝ) :
    (f.comp (linear a b)).coeff n=f.coeff n*a^n := by
  rw [affine_expansion h,finsetSum_coeff,sum_range_succ,coeff_C_mul,linear_top]
  rw [sum_eq_zero,zero_add]
  intro i hi
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    ((linear_power a b i).trans_lt (mem_range.mp hi)),mul_zero]

lemma affine_second (h : f.natDegree ≤ n+1) (a b : ℝ) :
    (f.comp (linear a b)).coeff n =
      (f.coeff n+(n+1:ℝ)*b*f.coeff (n+1))*a^n := by
  rw [affine_expansion h,finsetSum_coeff,sum_range_succ,sum_range_succ,
    coeff_C_mul,linear_top,coeff_C_mul,linear_next]
  rw [sum_eq_zero]
  · ring
  intro i hi
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    ((linear_power a b i).trans_lt (mem_range.mp hi)),mul_zero]

end GreenAxis
end

/- # Restriction of a real plane curve to an affine line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open Polynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}

def sectionAt (t b : ℝ) : Curve →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom C ![X,linear t b]

lemma section_eval (F : Curve) (t b x : ℝ) :
    (sectionAt t b F).eval x=value F (x,t*x+b) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [value,sectionAt,MvPolynomial.eval₂Hom_C]
  | add p q hp hq => simp [map_add,eval_add,hp,hq,value]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp]
    fin_cases i <;> simp [value,sectionAt,atPt]

def atom (t b v : ℝ) (e : Mono) := C v*(X^(e 0)*linear t b^(e 1))

lemma section_sum (F : Curve) (t b : ℝ) :
    sectionAt t b F=∑ e ∈ F.support, atom t b (MvPolynomial.coeff e F) e := by
  conv_lhs => rw [F.as_sum,map_sum]
  apply sum_congr rfl
  intro e _
  rw [sectionAt,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two]
  rfl

lemma atom_degree (t b v : ℝ) (e : Mono) : (atom t b v e).natDegree ≤ weight e :=
  (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans
    (Nat.add_le_add (natDegree_X_pow_le _) (linear_power t b _)))

lemma section_degree (F : Curve) (t b : ℝ) : (sectionAt t b F).natDegree ≤ F.totalDegree := by
  rw [section_sum]
  exact natDegree_sum_le_of_forall_le _ _ (fun e h => (atom_degree ..).trans (weight_le h))

lemma atom_top (t b v : ℝ) (e : Mono) :
    (atom t b v e).coeff (weight e)=v*t^(e 1) := by
  rw [atom,weight,coeff_C_mul,add_comm,coeff_X_pow_mul,linear_top]

lemma atom_next (t b v : ℝ) (e : Mono) (h : weight e=n+1) :
    (atom t b v e).coeff n=v*(e 1:ℝ)*t^(e 1-1)*b := by
  rw [atom,coeff_C_mul]
  unfold weight at h
  rcases Nat.eq_zero_or_pos (e 1) with u|u
  · have f : e 0=n+1 := by omega
    rw [f,u]
    simp
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  have f : n=i+e 0 := by omega
  rw [f,hi,coeff_X_pow_mul,linear_next,Nat.succ_sub_one,Nat.cast_succ]
  ring

end GreenAxis
end

/- # Top two coefficients on a nonvertical line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open Polynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}

lemma slope_val (F : Curve) (d : ℕ) (t : ℝ) :
    (slopePoly F d).eval t=∑ e ∈ F.support,
      if weight e=d then MvPolynomial.coeff e F*t^(e 1) else 0 := by
  rw [slopePoly,eval_finsetSum]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp

lemma slope_dval (F : Curve) (d : ℕ) (t : ℝ) :
    (derivative (slopePoly F d)).eval t=∑ e ∈ F.support,
      if weight e=d then MvPolynomial.coeff e F*(e 1:ℝ)*t^(e 1-1) else 0 := by
  rw [slopePoly,map_sum,eval_finsetSum]
  apply sum_congr rfl
  intro e _
  split_ifs
  · rw [derivative_C_mul_X_pow]
    simp
  simp

lemma section_top (h : F.totalDegree ≤ d) (t b : ℝ) :
    (sectionAt t b F).coeff d=(slopePoly F d).eval t := by
  rw [section_sum,finsetSum_coeff,slope_val]
  apply sum_congr rfl
  intro e he
  split_ifs with a
  · rw [← a,atom_top]
  exact coeff_eq_zero_of_natDegree_lt ((atom_degree ..).trans_lt
    (((weight_le he).trans h).lt_of_ne a))

lemma section_second (h : F.totalDegree ≤ d+1) (t b : ℝ) :
    (sectionAt t b F).coeff d=(slopePoly F d).eval t+
      (derivative (slopePoly F (d+1))).eval t*b := by
  rw [section_sum,finsetSum_coeff,slope_val,slope_dval,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have w := (weight_le he).trans h
  by_cases a : weight e=d
  · rw [if_pos a,if_neg (by omega : weight e ≠ d+1),zero_mul,add_zero,← a,atom_top]
  rw [if_neg a,zero_add]
  split_ifs with z
  · exact atom_next _ _ _ _ z
  rw [zero_mul]
  exact coeff_eq_zero_of_natDegree_lt ((atom_degree ..).trans_lt (by omega))

def lead (F : Curve) (t : ℝ) := (slopePoly F F.totalDegree).eval t

def second (F : Curve) (t : ℝ) := (slopePoly F (F.totalDegree-1)).eval t

def tangent (F : Curve) (t : ℝ) := (derivative (slopePoly F F.totalDegree)).eval t

lemma lead_generic (h : F ≠ 0) : ∀ᶠ t : ℝ in atTop, lead F t ≠ 0 :=
  eventually_nonzero (slope_ne h)

lemma section_exact (h : lead F t ≠ 0) (b : ℝ) :
    (sectionAt t b F).natDegree=F.totalDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (section_degree ..) (by rwa [section_top le_rfl])

lemma second_eq (p : 0 < F.totalDegree) (t b : ℝ) :
    (sectionAt t b F).coeff (F.totalDegree-1) = second F t + tangent F t*b := by
  have e := Nat.sub_add_cancel p
  have a := section_second (F:=F) (le_of_eq e.symm) t b
  rw [e] at a
  exact a

end GreenAxis
end

/- # Generic line restrictions have only the forced root at the pivot -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open Polynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}
open GreenBlocks (down)
variable {A : Finset P}

structure Nonlinear (F : Curve) : Prop where
  ir : Irreducible F
  deg : 2 ≤ F.totalDegree

def transverse (F : Curve) (p : P) := value F p=0 → value (down F) p ≠ 0

def incidence (F : Curve) (p : P) := if value F p=0 then 1 else (0:ℕ)

lemma incidence_le (F : Curve) (p : P) : incidence F p ≤ 1 := by unfold incidence; split <;> decide

lemma incidence_yes (v : value F p=0) : incidence F p=1 := if_pos v

lemma Nonlinear.irregular (h : Nonlinear F) (fd : F.totalDegree ≤ d)
    (u : ∀ p ∈ A, ¬ transverse F p) : A.card ≤ d*d := by
  rcases A.eq_empty_or_nonempty with e|⟨p,hp⟩
  · simp [e]
  have z (x) (hx : x ∈ A) : value F x=0 ∧ value (down F) x=0 := by
    have := u x hx
    simpa [transverse] using this
  exact GreenGrid.critical_count h.ir fd h.deg (GreenGrid.down_ne h.ir h.deg (z _ hp).1)
    (fun _ q => (z _ q).1) (fun _ q => (z _ q).2)

def crossing (p : P) (t : ℝ) := sectionAt t (p.2-p.1*t)

lemma at_column (F : Curve) (p : P) (t x : ℝ) :
    (crossing p t F).eval x=value F (x,p.2+t*(x-p.1)) := by
  rw [crossing,section_eval,show t*x+(p.2-p.1*t)=p.2+t*(x-p.1) by ring]

lemma at_center (F : Curve) (p : P) (t : ℝ) : (crossing p t F).eval p.1=value F p := by
  simp [at_column]

lemma Nonlinear.avoid (h : Nonlinear F) (p : P) (x : ℝ) (ne : x ≠ p.1) :
    ∀ᶠ t : ℝ in atTop, (crossing p t F).eval x ≠ 0 := by
  let g : Curve →+* Polynomial ℝ := MvPolynomial.eval₂Hom C ![C x,linear (x-p.1) p.2]
  have val (G : Curve) (t : ℝ) : (g G).eval t=value G (x,p.2+t*(x-p.1)) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp [g,value,MvPolynomial.eval₂Hom_C]
    | add f q a b => simp [g,value] at a b ⊢;rw [a,b]
    | mul_X f i a =>
      rw [map_mul,eval_mul,a]
      fin_cases i <;> simp [g,value,atPt,mul_comm (x-p.1),add_comm _ p.2]
  have nz : g F ≠ 0 := by
    intro e
    apply GreenGrid.no_ray h.ir h.deg (v:=(0,x-p.1)) (by simp [sub_ne_zero.mpr ne]) (x,p.2)
    intro i
    simpa [e,GreenGrid.step] using (val F (i:ℝ)).symm
  filter_upwards [eventually_nonzero nz] with t ht
  rwa [at_column,← val F t]

lemma center_deriv (F : Curve) (p : P) (t : ℝ) :
    (derivative (crossing p t F)).eval p.1 =
      value (MvPolynomial.pderiv 0 F) p + t*value (down F) p := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [down,value,crossing,sectionAt,MvPolynomial.eval₂Hom_C]
  | add f g hf hg =>
    rw [map_add,map_add,eval_add,hf,hg]
    simp only [down,value,map_add]
    ring
  | mul_X f i hf =>
    have hv : (derivative (crossing p t (MvPolynomial.X i))).eval p.1 =
        value (MvPolynomial.pderiv 0 (MvPolynomial.X i)) p +
        t * value (down (MvPolynomial.X i)) p := by
      fin_cases i <;> simp [crossing,sectionAt,linear,down,value,MvPolynomial.pderiv_X]
    rw [map_mul,derivative_mul,eval_add,eval_mul,eval_mul,hf,hv,at_center,at_center]
    simp only [down,value,Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    ring

lemma transverse.simple (h : transverse F p) (e : value F p=0) :
    ∀ᶠ t : ℝ in atTop, (derivative (crossing p t F)).eval p.1 ≠ 0 := by
  let f := linear (value (down F) p) (value (MvPolynomial.pderiv 0 F) p)
  have nz : f ≠ 0 := by
    intro z
    have v := congrArg (fun q : Polynomial ℝ => q.coeff 1) z
    simp [f,linear] at v
    exact h e v
  filter_upwards [eventually_nonzero nz] with t ht
  rw [center_deriv,mul_comm t,add_comm]
  simpa only [f,eval_linear] using ht

end GreenAxis
end

/- # Removing the pivot once and evaluating the remaining roots -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open Polynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}

def orderAt (F : Curve) (p : P) := F.totalDegree-incidence F p

lemma Nonlinear.order_eq (h : Nonlinear F) (p : P) :
    orderAt F p + incidence F p = F.totalDegree :=
  Nat.sub_add_cancel ((incidence_le ..).trans ((by decide : 1 ≤ 2).trans h.deg))

lemma Nonlinear.pos (h : Nonlinear F) (p : P) : 0 < orderAt F p := by
  have := h.order_eq p
  have := incidence_le F p
  have := h.deg
  omega

lemma has_bare (F : Curve) (p : P) (t : ℝ) :
    ∃ q, crossing p t F = (X-C p.1)^incidence F p * q := by
  change (X-C p.1)^incidence F p ∣ crossing p t F
  by_cases a : value F p=0
  · rw [incidence_yes a,pow_one,dvd_iff_isRoot]
    exact (at_center F p t).trans a
  simp [incidence,a]

def bare (F : Curve) (p : P) (t : ℝ) := (has_bare F p t).choose

lemma bare_eq (F : Curve) (p : P) (t : ℝ) :
    crossing p t F=(X-C p.1)^incidence F p * bare F p t := (has_bare F p t).choose_spec

lemma bare_off (h : Nonlinear F) (r : transverse F p) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop, (bare F p t).eval x ≠ 0 := by
  by_cases e : x=p.1
  · subst x
    by_cases v : value F p=0
    · filter_upwards [r.simple v] with t u
      rw [bare_eq,incidence_yes v,pow_one,derivative_mul,derivative_X_sub_C] at u
      simpa using u
    filter_upwards with t
    have q := (at_center F p t).trans_ne v
    simpa [bare_eq,incidence,v] using q
  filter_upwards [h.avoid p x e] with t a
  rw [bare_eq,eval_mul] at a
  exact right_ne_zero_of_mul a

lemma bare_degree (h : Nonlinear F) (v : lead F t ≠ 0) (p : P) :
    (bare F p t).natDegree=orderAt F p := by
  have z : (crossing p t F).natDegree=F.totalDegree := section_exact v _
  have g : crossing p t F ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at z
    have := h.deg
    omega
  rw [bare_eq] at z g
  rw [natDegree_mul (left_ne_zero_of_mul g) (right_ne_zero_of_mul g),
    natDegree_pow,natDegree_X_sub_C,mul_one] at z
  unfold orderAt
  omega

lemma bare_top (h : Nonlinear F) (p : P) (v : lead F t ≠ 0) :
    (bare F p t).coeff (orderAt F p)=lead F t := by
  have u := section_top (F:=F) le_rfl t (p.2-p.1*t)
  change (crossing p t F).coeff F.totalDegree=lead F t at u
  rw [bare_eq] at u
  have g := h.order_eq p
  by_cases e : value F p=0
  · rw [incidence_yes e] at g
    rw [incidence_yes e,pow_one,← g,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at u
    rwa [coeff_eq_zero_of_natDegree_lt (by rw [bare_degree h v];exact Nat.lt_succ_self _ :
      (bare F p t).natDegree < orderAt F p+1),mul_zero,sub_zero] at u
  simpa [incidence,e,orderAt] using u

end GreenAxis
end

/- # Calculating the ratio of the two highest coefficients -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open Polynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}

def nextTerm (F : Curve) (p : P) (t : ℝ) :=
  second F t + tangent F t*(p.2-p.1*t) + (incidence F p:ℝ)*p.1*lead F t

lemma bare_next (h : Nonlinear F) (p : P) (v : lead F t ≠ 0) :
    (bare F p t).coeff (orderAt F p-1)=nextTerm F p t := by
  have a := second_eq (F:=F) (lt_of_lt_of_le (by decide : 0 < 2) h.deg) t (p.2-p.1*t)
  change (crossing p t F).coeff (F.totalDegree-1)=_ at a
  rw [bare_eq] at a
  unfold nextTerm
  by_cases e : value F p=0
  · have g := h.order_eq p
    have r := h.pos p
    rw [incidence_yes e] at g
    rw [incidence_yes e,pow_one,← g,Nat.add_sub_cancel,sub_mul,coeff_sub,
      coeff_C_mul,bare_top h p v] at a
    have x : (X*bare F p t).coeff (orderAt F p) =
        (bare F p t).coeff (orderAt F p-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel r]
      rw [coeff_X_mul]
    rw [x] at a
    rw [incidence_yes e,Nat.cast_one]
    linarith only [a]
  simpa [incidence,e,orderAt] using a

lemma bare_comp_degree (h : Nonlinear F) (p : P) (v : lead F t ≠ 0)
    (u : α ≠ 0) (β : ℝ) :
    ((bare F p t).comp (linear α β)).natDegree=orderAt F p := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_comp,bare_degree h v]
    exact (Nat.mul_le_mul_left _ (linear_small α β)).trans (mul_one _).le
  rw [affine_coeff (bare_degree h v p).le,bare_top h p v]
  exact mul_ne_zero v (pow_ne_zero _ u)

lemma bare_comp_next (h : Nonlinear F) (p : P) (v : lead F t ≠ 0) (α β : ℝ) :
    ((bare F p t).comp (linear α β)).coeff (orderAt F p-1)=
      (nextTerm F p t+(orderAt F p:ℝ)*β*lead F t)*α^(orderAt F p-1) := by
  have e := Nat.sub_add_cancel (h.pos p)
  have a := affine_second (f:=bare F p t) (n:=orderAt F p-1)
    (by rw [e,bare_degree h v]) α β
  rw [e,← Nat.cast_one (R:=ℝ),← Nat.cast_add,e,bare_top h p v,bare_next h p v] at a
  exact a

lemma ratio_identity (h : Nonlinear F) (g : Nonlinear G) (v : lead F t ≠ 0)
    (w : lead G t ≠ 0) (u : α ≠ 0)
    (e : bare F p t=C c * (bare G p t).comp (linear α β)) (nz : c ≠ 0) :
    orderAt F p=orderAt G p ∧
      (orderAt F p:ℝ)*β=α*(nextTerm F p t / lead F t)-nextTerm G p t / lead G t := by
  have a := congrArg natDegree e
  rw [bare_degree h v,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr nz),
    bare_comp_degree g p w u] at a
  refine ⟨a,?_⟩
  have x := congrArg (fun q : Polynomial ℝ => q.coeff (orderAt F p)) e
  have y := congrArg (fun q : Polynomial ℝ => q.coeff (orderAt F p-1)) e
  rw [bare_top h p v,a,coeff_C_mul,affine_coeff (bare_degree g w p).le,bare_top g p w] at x
  rw [bare_next h p v,a,coeff_C_mul,bare_comp_next g p w] at y
  rw [a]
  field_simp
  rw [y,x]
  rw [show α^(orderAt G p)=α^(orderAt G p-1)*α from by rw [← pow_succ,Nat.sub_add_cancel (g.pos p)]]
  ring

end GreenAxis
end
