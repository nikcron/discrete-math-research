import SecantCoefficients

/-! # Affine matches of two secant ends force a shift law

Clear the one denominator in the map preserving the slope from a pivot
and carrying one abscissa x to another u = α x + β. Rich matches force
divisibility by Bézout. For a generic real slope the two line restrictions
become proportional after the removal of one forced root at an incident
pivot. Compare ratios of their top two coefficients.

The comparison gives a formula for the shift β at each pivot. At more
than k pivots in a set capped by k, the coefficient of the vertical
coordinate must vanish. The remaining shift depends affinely on the
pivot abscissa. A reflection for a single cubic forces its top two
homogeneous parts to be independent of the ordinate, making it a graph.
-/

/- # Clearing the denominator in an affine match between two secant ends -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open MvPolynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}
variable {x y : P} {e : Mono}

def foot (p : P) := aff (-p.1) 1 0
def horizontal (α β : ℝ) := aff β α 0
def vertical (p : P) (α β : ℝ) :=
  C p.2 * foot p + aff (β-p.1) α 0 * aff (-p.2) 0 1

lemma horizontal_val (x : P) (α β : ℝ) : value (horizontal α β) x=α*x.1+β := by
  rw [horizontal,aff_value]
  ring

lemma vertical_val (p x : P) (α β : ℝ) :
    value (vertical p α β) x=p.2*(x.1-p.1)+(α*x.1+β-p.1)*(x.2-p.2) := by
  unfold vertical foot
  simp only [value,map_add,map_mul,eval_C]
  change p.2*value (aff _ _ _) x + value (aff _ _ _) x*value (aff _ _ _) x=_
  rw [aff_value,aff_value,aff_value]
  ring

lemma foot_val (p x : P) : value (foot p) x=x.1-p.1 := by rw [foot,aff_value];ring

lemma vertical_deg (p : P) (α β : ℝ) : (vertical p α β).totalDegree ≤ 2 := by
  unfold vertical foot
  apply (totalDegree_add ..).trans
  refine max_le ((totalDegree_mul ..).trans ?_)
    ((totalDegree_mul ..).trans (Nat.add_le_add (aff_deg ..) (aff_deg ..)))
  rw [totalDegree_C,zero_add]
  exact (aff_deg ..).trans (by decide)

def clearedTerm (p : P) (α β : ℝ) (d : ℕ) (e : Mono) (v : ℝ) : Curve :=
  C v*horizontal α β^(e 0)*vertical p α β^(e 1)*foot p^(d-e 1)

def pull (p : P) (α β : ℝ) (G : Curve) :=
  ∑ e ∈ G.support, clearedTerm p α β G.totalDegree e (MvPolynomial.coeff e G)

lemma term_small (p : P) (α β v : ℝ) (w : weight e ≤ d) :
    (clearedTerm p α β d e v).totalDegree ≤ 2*d := by
  have a : (horizontal α β^(e 0)).totalDegree ≤ e 0 :=
    (totalDegree_pow ..).trans (by simpa [horizontal] using Nat.mul_le_mul_left (e 0) (aff_deg β α 0))
  have b : (vertical p α β^(e 1)).totalDegree ≤ e 1*2 :=
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (vertical_deg ..))
  have c : (foot p^(d-e 1)).totalDegree ≤ d-e 1 :=
    (totalDegree_pow ..).trans (by simpa [foot] using Nat.mul_le_mul_left (d-e 1) (aff_deg (-p.1) 1 0))
  have q := (totalDegree_mul (C v : Curve) _).trans (Nat.add_le_add (totalDegree_C v).le a)
  unfold clearedTerm
  apply (totalDegree_mul ..).trans
  apply (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add q b)) c).trans
  unfold weight at w
  omega

lemma pull_degree (p : P) (α β : ℝ) (G : Curve) :
    (pull p α β G).totalDegree ≤ 2*G.totalDegree := by
  apply totalDegree_finsetSum_le
  exact fun _ h => term_small p α β _ (weight_le h)

end GreenAxis
end

/- # The cleared equation agrees on every secant through the pivot -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open Filter
open MvPolynomial
variable {F G : Curve} {p q : P} {f g : Polynomial ℝ}
    {d m n i j r s : ℕ} {a b c t u v w α β γ : ℝ}
variable {x y : P} {e : Mono}

lemma moved_y (a : y.1=α*x.1+β) (z : GreenHeight.orient x y p=0) :
    value (vertical p α β) x=(x.1-p.1)*y.2 := by
  rw [vertical_val,← a]
  simp only [GreenHeight.orient,wedge,Prod.fst_sub,Prod.snd_sub] at z
  linarith only [z]

lemma moved_term (a : y.1=α*x.1+β) (z : GreenHeight.orient x y p=0)
    (w : weight e ≤ d) (v : ℝ) :
    value (clearedTerm p α β d e v) x=(x.1-p.1)^d*value (monomial e v) y := by
  unfold clearedTerm
  simp only [value,map_mul,map_pow,eval_C]
  change v*value (horizontal α β) x^(e 0)*value (vertical p α β) x^(e 1)*
    value (foot p) x^(d-e 1) = _
  rw [horizontal_val,← a,moved_y a z,foot_val,eval_monomial,Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two,mul_pow]
  simp only [atPt,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h : (x.1-p.1)^(e 1)*(x.1-p.1)^(d-e 1)=(x.1-p.1)^d := by
    rw [← pow_add,Nat.add_sub_of_le ((Nat.le_add_left _ _).trans w)]
  rw [← h]
  ring

lemma moved_value (G : Curve) (a : y.1=α*x.1+β) (z : GreenHeight.orient x y p=0) :
    value (pull p α β G) x=(x.1-p.1)^G.totalDegree*value G y := by
  unfold value pull
  conv_rhs => rhs;rw [G.as_sum]
  rw [map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun e h => moved_term a z (weight_le h) _

lemma pull_at (G : Curve) (p : P) (α β t : ℝ) :
    crossing p t (pull p α β G) =
      (Polynomial.X-Polynomial.C p.1)^G.totalDegree *
        (crossing p t G).comp (linear α β) := by
  apply Polynomial.funext
  intro u
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_comp,eval_linear,at_column,at_column]
  apply moved_value G rfl
  simp only [GreenHeight.orient,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma pull_divides {A : Finset P} (ir : Nonlinear F)
    (many : F.totalDegree*(2*G.totalDegree) < A.card)
    (m : ∀ x ∈ A, value F x=0 ∧ ∃ y : P, y.1=α*x.1+β ∧
      GreenHeight.orient x y p=0 ∧ value G y=0) : F ∣ pull p α β G := by
  by_contra e
  apply many.not_ge
  apply le_trans _ (Nat.mul_le_mul_left _ (pull_degree p α β G))
  apply GreenRecords.bezout ir.ir e (fun x hx => (m x hx).1)
  intro x hx
  obtain ⟨_,y,a,z,v⟩ := m x hx
  rw [moved_value G a z,v,mul_zero]

end GreenAxis
end

/- # Common residual factors after the two changes of variables -/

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

lemma cancel_power (e : f.eval a ≠ 0) (h : f ∣ (X-C a)^d*g) : f ∣ g := by
  have cop : IsCoprime (X-C a) f :=
    (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (fun x => e (dvd_iff_isRoot.mp x))
  exact cop.pow_left.symm.dvd_of_dvd_mul_left h

lemma cancel_linear (u : α ≠ 0) (e : ¬ f.IsRoot ((a-β)/α))
    (h : f ∣ (linear α β-C a)^d*g) : f ∣ g := by
  let x := (a-β)/α
  have w : linear α β-C a=(X-C x)*C α := by
    apply Polynomial.funext
    intro i
    simp only [eval_sub,eval_linear,eval_C,eval_mul,eval_X,x]
    field_simp
    ring
  rw [w,mul_pow,mul_assoc] at h
  have v := cancel_power e h
  have t : IsUnit ((C α : Polynomial ℝ)^d) :=
    ((isUnit_iff_ne_zero.mpr u).map C).pow _
  exact v.trans (by simpa using mul_dvd_mul (show (C α : Polynomial ℝ)^d ∣ 1 from t.dvd) (dvd_refl g))

lemma trimmed_divides (h : Nonlinear F) (r : transverse F p)
    (u : α ≠ 0) (d : F ∣ pull p α β G) :
    ∀ᶠ t : ℝ in atTop, bare F p t ∣ (bare G p t).comp (linear α β) := by
  filter_upwards [bare_off h r p.1,bare_off h r ((p.1-β)/α)] with t a b
  have e := map_dvd (crossing p t) d
  rw [pull_at,bare_eq F] at e
  have f := cancel_power a ((dvd_mul_left _ _).trans e)
  rw [bare_eq G,mul_comp,pow_comp,sub_comp,X_comp,C_comp] at f
  exact cancel_linear u b f

lemma inverse_linear (u : α ≠ 0) (β : ℝ) :
    (linear α⁻¹ (-β/α)).comp (linear α β)=X := by
  apply Polynomial.funext
  intro i
  rw [eval_comp,eval_linear,eval_linear,eval_X]
  field_simp
  ring

lemma reverse_divisibility (u : α ≠ 0) (e : g ∣ f.comp (linear α⁻¹ (-β/α))) :
    g.comp (linear α β) ∣ f := by
  obtain ⟨z,h⟩ := e
  have b := congrArg (fun q : Polynomial ℝ => q.comp (linear α β)) h
  rw [comp_assoc,inverse_linear u,comp_X,mul_comp] at b
  exact ⟨_,b⟩

lemma common_restriction (h : Nonlinear F) (g : Nonlinear G) (r : transverse F p)
    (s : transverse G p) (u : α ≠ 0) (d : F ∣ pull p α β G)
    (e : G ∣ pull p α⁻¹ (-β/α) F) :
    ∀ᶠ t : ℝ in atTop, ∃ c : ℝ, c ≠ 0 ∧
      bare F p t=C c*(bare G p t).comp (linear α β) := by
  filter_upwards [trimmed_divides h r u d,trimmed_divides g s (inv_ne_zero u) e] with t a b
  obtain ⟨v,z⟩ := associated_of_dvd_dvd (reverse_divisibility u b) a
  obtain ⟨l,m,y⟩ := Polynomial.isUnit_iff.mp v.isUnit
  exact ⟨l,m.ne_zero,by rw [y,mul_comm,z]⟩

end GreenAxis
end

/- # A scalar trace law for a rich affine match -/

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
open GreenBlocks GreenRecords
variable {A B : Finset P} {k : ℕ} {η : P → ℝ}

def baseTrace (F G : Curve) (α t : ℝ) :=
  α*(second F t/lead F t)-second G t/lead G t

def rateTrace (F G : Curve) (α t : ℝ) :=
  α*(tangent F t/lead F t)-tangent G t/lead G t

def traceLaw (F G : Curve) (p : P) (α β : ℝ) :=
  orderAt F p=orderAt G p ∧
  ∀ᶠ t : ℝ in atTop, (orderAt F p:ℝ)*β=
    baseTrace F G α t + (p.2-p.1*t)*rateTrace F G α t +
      (α*(incidence F p:ℝ)-(incidence G p:ℝ))*p.1

theorem affine_match (h : Nonlinear F) (g : Nonlinear G) (r : transverse F p)
    (s : transverse G p) (u : α ≠ 0) (d : F ∣ pull p α β G)
    (e : G ∣ pull p α⁻¹ (-β/α) F) : traceLaw F G p α β := by
  have a : ∀ᶠ t : ℝ in atTop, orderAt F p=orderAt G p ∧
      (orderAt F p:ℝ)*β=baseTrace F G α t + (p.2-p.1*t)*rateTrace F G α t +
        (α*(incidence F p:ℝ)-(incidence G p:ℝ))*p.1 := by
    filter_upwards [common_restriction h g r s u d e,
      lead_generic h.ir.ne_zero,lead_generic g.ir.ne_zero] with t y v w
    obtain ⟨c,nz,m⟩ := y
    obtain ⟨o,q⟩ := ratio_identity h g v w u m nz
    refine ⟨o,q.trans ?_⟩
    unfold nextTerm baseTrace rateTrace
    field_simp
    ring
  obtain ⟨_,v,_⟩ := a.exists
  exact ⟨v,a.mono (fun _ z => z.2)⟩

lemma affine_unique (cap : Green69.AtMostOnLine k A) (sub : B ⊆ A) (many : k < B.card)
    (u : ∀ p ∈ B, a*p.1+b*p.2+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h : b=0 := by
    by_contra v
    apply many.not_ge
    apply capped_of_green cap _ sub (0,-c/b) (1,-a/b)
    intro p hp
    refine ⟨p.1,Prod.ext (by simp) ?_⟩
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    field_simp
    linarith only [u p hp]
  have z : a=0 := by
    by_contra v
    apply many.not_ge
    apply capped_of_green cap _ sub (-c/a,0) (0,1)
    intro p hp
    refine ⟨p.2,Prod.ext ?_ (by simp)⟩
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,add_zero]
    field_simp
    have e := u p hp
    rw [h,zero_mul,add_zero] at e
    linarith only [e]
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le k).trans_lt many)
  exact ⟨z,h,by simpa [z,h] using u p hp⟩

lemma rate_zero (cap : Green69.AtMostOnLine k A) (sub : B ⊆ A) (many : k < B.card)
    (ne : t ≠ u) (h : ∀ p ∈ B, a+(p.2-p.1*t)*b=c+(p.2-p.1*u)*v) : b=0 := by
  have eq (p) (hp : p ∈ B) : (u*v-t*b)*p.1+(b-v)*p.2+(a-c)=0 := by
    linarith only [h _ hp]
  obtain ⟨x,y,_⟩ := affine_unique cap sub many eq
  rw [← sub_eq_zero.mp y,← sub_mul] at x
  exact (mul_eq_zero.mp x).resolve_left (sub_ne_zero.mpr ne.symm)

end GreenAxis
end

/- # Many pivots force the shift law, and a reflection restricts the top forms -/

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
open GreenBlocks GreenRecords
variable {A B : Finset P} {k : ℕ} {η : P → ℝ}

def stable (F G : Curve) (α c : ℝ) :=
  ∀ᶠ t : ℝ in atTop, rateTrace F G α t=0 ∧ baseTrace F G α t=c

theorem stability (cap : Green69.AtMostOnLine k A) (sub : B ⊆ A) (many : k < B.card)
    (h : ∀ p ∈ B, traceLaw F G p α (η p)) : ∃ c, stable F G α c := by
  let f (p : P) := (orderAt F p:ℝ)*η p -
    (α*(incidence F p:ℝ)-(incidence G p:ℝ))*p.1
  have a : ∀ᶠ t : ℝ in atTop, ∀ p ∈ B, baseTrace F G α t+
      (p.2-p.1*t)*rateTrace F G α t=f p := by
    apply (eventually_all_finset B).mpr
    intro p hp
    filter_upwards [(h p hp).2] with t ht
    unfold f
    rw [ht,add_sub_cancel_right]
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le k).trans_lt many)
  refine ⟨f p,?_⟩
  filter_upwards [a] with t ht
  obtain ⟨u,hu,g⟩ := (a.and (eventually_gt_atTop t)).exists
  have z := rate_zero cap sub many (ne_of_lt g)
    (fun q hq => (ht q hq).trans (hu q hq).symm)
  exact ⟨z,by simpa only [z,mul_zero,add_zero] using ht p hp⟩

lemma traceLaw.shift (h : traceLaw F G p α β) (z : stable F G α c) :
    (orderAt F p:ℝ)*β=c+(α*(incidence F p:ℝ)-(incidence G p:ℝ))*p.1 := by
  obtain ⟨t,a,b,d⟩ := (h.2.and z).exists
  rwa [b,d,mul_zero,add_zero] at a

lemma shift_slope (cap : Green69.AtMostOnLine k A) (sub : B ⊆ A) (many : k < B.card)
    (h : ∀ p ∈ B, traceLaw F G p α (β*p.1+c))
    (fixed : ∀ p ∈ B, incidence F p=r ∧ incidence G p=s ∧ orderAt F p=m) :
    (m:ℝ)*β=α*r-s := by
  obtain ⟨v,z⟩ := stability (η:=fun p => β*p.1+c) cap sub many h
  have x (p) (hp : p ∈ B) :
      (m*β-(α*r-s))*p.1+0*p.2+(m*c-v)=0 := by
    obtain ⟨a,b,t⟩ := fixed p hp
    have e := (h p hp).shift z
    rw [a,b,t] at e
    linarith only [e]
  exact sub_eq_zero.mp (affine_unique cap sub many x).1

lemma stable.reflect (z : stable F F (-1) c) (h : F ≠ 0) :
    ∃ a b : ℝ, slopePoly F F.totalDegree=C a ∧
      slopePoly F (F.totalDegree-1)=C b := by
  have u : derivative (slopePoly F F.totalDegree)=0 := by
    apply eventually_same
    filter_upwards [z,lead_generic h] with t e v
    have q := e.1
    unfold rateTrace at q
    have r : tangent F t / lead F t=0 := by linarith only [q]
    rw [eval_zero]
    exact (div_eq_zero_iff.mp r).resolve_right v
  obtain ⟨a,e⟩ : ∃ a, slopePoly F F.totalDegree=C a :=
    ⟨_,eq_C_of_derivative_eq_zero u⟩
  refine ⟨a,-c*a/2,e,?_⟩
  apply eventually_same
  filter_upwards [z,lead_generic h] with t g v
  have q := g.2
  unfold baseTrace at q
  have b : second F t / lead F t = -c/2 := by linarith only [q]
  have b' := (div_eq_iff v).mp b
  unfold lead at b'
  rw [e,eval_C] at b'
  rw [eval_C]
  exact b'.trans (by ring)

end GreenAxis
end

/- # A reflected cubic match gives a polynomial graph -/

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

def topFlat (F : Curve) :=
  F.totalDegree=3 ∧ ∃ a b : ℝ, slopePoly F 3=C a ∧ slopePoly F 2=C b

lemma topFlat.low (h : topFlat F) {e : Mono} (he : e ∈ F.support)
    (v : e 1 ≠ 0) : weight e ≤ 1 := by
  obtain ⟨d,a,b,r,s⟩ := h
  have t := (weight_le he).trans_eq d
  by_contra! p
  apply MvPolynomial.mem_support_iff.mp he
  rw [← slope_coeff he]
  rcases (show weight e=2 ∨ weight e=3 by omega) with z|z
  · rw [z,s,coeff_C]
    simp [v]
  rw [z,r,coeff_C]
  simp [v]

def vy : Mono := Finsupp.single 1 1

lemma topFlat.only (h : topFlat F) {e : Mono} (he : e ∈ F.support)
    (ne : e ≠ vy) : e 1=0 := by
  by_contra z
  have u := h.low he z
  unfold weight at u
  apply ne
  ext i
  fin_cases i <;> simp [vy] <;> omega

def monoVal (F : Curve) (p : P) (e : Mono) := MvPolynomial.coeff e F*p.1^(e 0)*p.2^(e 1)

lemma value_sum (F : Curve) (p : P) : value F p=∑ e ∈ F.support, monoVal F p e := by
  unfold value
  conv_lhs => rw [F.as_sum,map_sum]
  apply sum_congr rfl
  intro e _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [monoVal,atPt,mul_assoc]

lemma topFlat.vertical (h : topFlat F) (p : P) :
    value F p=value F (p.1,0) + MvPolynomial.coeff vy F*p.2 := by
  rw [← sub_eq_iff_eq_add',value_sum,value_sum,← sum_sub_distrib,sum_eq_single vy]
  · simp [monoVal,vy]
  · intro e he ne
    simp [monoVal,h.only he ne]
  intro z
  simp [monoVal,MvPolynomial.notMem_support_iff.mp z]

lemma topFlat.nonzero (h : topFlat F) (ir : Nonlinear F) (m : value F p=0) :
    MvPolynomial.coeff vy F ≠ 0 := by
  intro e
  apply GreenGrid.no_ray ir.ir ir.deg (v:=(0,1)) (by simp) p
  intro i
  rw [h.vertical] at m ⊢
  simpa [e,GreenGrid.step] using m

theorem topFlat.graph (h : topFlat F) (ir : Nonlinear F) {A : Finset P}
    (a : ∀ p ∈ A, value F p=0) : polygraph A := by
  rcases A.eq_empty_or_nonempty with z|⟨p,hp⟩
  · exact ⟨0,by simp [z]⟩
  have v := h.nonzero ir (a p hp)
  let f := sectionAt 0 0 F
  have d : f.natDegree ≤ 3 := (section_degree ..).trans_eq h.1
  refine ⟨fun i => -(f.coeff i.val)/MvPolynomial.coeff vy F,?_⟩
  intro x hx
  have t := a x hx
  rw [h.vertical] at t
  have b : f.eval x.1=value F (x.1,0) := by simp [f,section_eval]
  rw [← b,GreenSecants.expansion d] at t
  simp [Fin.sum_univ_succ]
  field_simp
  linarith only [t]

end GreenAxis
end
