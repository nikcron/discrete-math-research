import Returns

/-! # One constrained endpoint in Green's inverse orchard problem

The results one_crossing, one_curve and one_cover in GreenFreeze
allow the second endpoint and the additional witness to lie anywhere.
The main new tools are GreenPivot.grid_bound and GreenFreeze.local_barrier.
The reduction crossing_equivalent at the end states the unresolved case.

Use after Layers.lean and Returns.lean. These files include the credited
proofs of OrchardRoots.Spatial.agreement_sparse and the high energy
and concurrent array theorems due to CongressionalInsights, PR 262804.
-/

/- # A finite module of integral elements over an affine domain -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open scoped nonZeroDivisors

variable (k B : Type) [Field k] [CharZero k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B]

include k in
theorem finite_normalization :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  obtain ⟨s,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg k B
  let R := MvPolynomial (Fin s) k
  let K := FractionRing R
  let L := FractionRing B
  let C := integralClosure B L
  let _ : Algebra R B := g.toRingHom.toAlgebra
  have : Module.Finite R B := fg
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let _ : Algebra R L := inferInstance
  have : IsScalarTower R B L := inferInstance
  have : FaithfulSMul R L := by
    apply (faithfulSMul_iff_algebraMap_injective R L).mpr
    rw [IsScalarTower.algebraMap_eq R B L]
    exact (IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective R B)
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : FiniteDimensional K L := Module.Finite.of_isLocalization R B R⁰
  let _ : Algebra R C := Algebra.compHom C g.toRingHom
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R C L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply R B L, IsScalarTower.algebraMap_apply R B C]
    rfl
  have : IsIntegralClosure C R L := by
    refine ⟨Subtype.val_injective,fun h => ⟨⟨_,h.tower_top⟩,rfl⟩,?_⟩
    rintro ⟨x,rfl⟩
    exact isIntegral_trans (A:=B) _ x.property
  have : Module.Finite R C := IsIntegralClosure.finite R K L C
  exact Module.Finite.of_restrictScalars_finite R B C

end GreenPivot
end

/- # One denominator for every integral fraction -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open scoped nonZeroDivisors
open IsLocalization Polynomial

variable {k B : Type} [Field k] [CharZero k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B]

include k in
lemma clear_integral :
    ∃ b : B, b ≠ 0 ∧ ∀ x : FractionRing B, IsIntegral B x →
      ∃ c : B, algebraMap B (FractionRing B) c = algebraMap B (FractionRing B) b * x := by
  let L := FractionRing B
  let C := integralClosure B L
  have : Module.Finite B C := finite_normalization k B
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin (R:=B) (M:=C)
  obtain ⟨b,hb⟩ := exist_integer_multiples_of_finite B⁰ (fun i => (f i).val)
  have any (x : C) : IsInteger B ((b:B) • x.val) := by
    have mem : x ∈ Submodule.span B (Set.range f) := by rw [hf];exact Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact hb i
    | zero =>
      rw [Subalgebra.coe_zero,smul_zero]
      exact isInteger_zero
    | add x y _ _ u v =>
      rw [Subalgebra.coe_add,smul_add]
      exact isInteger_add u v
    | smul a y _ u =>
      change IsInteger B ((b:B) • a • y.val)
      rw [smul_comm]
      exact isInteger_smul u
  refine ⟨b,nonZeroDivisors.ne_zero b.property,?_⟩
  intro x hx
  obtain ⟨c,e⟩ := any ⟨x,hx⟩
  exact ⟨c,e.trans (Algebra.smul_def _ _)⟩

omit [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] in
lemma quadratic_integral {x : FractionRing B} {u v : B}
    (eq : x^2+algebraMap B _ v = algebraMap B _ u*x) :
    IsIntegral B x := by
  refine ⟨X^2-(C u*X-C v), monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_sub_le ..)
    apply max_lt
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  rw [← Polynomial.aeval_def]
  simp only [map_sub,map_pow,aeval_X,map_mul,aeval_C]
  exact sub_eq_zero.mpr (eq_sub_of_add_eq eq)

variable {R : Type} [CommRing R] [IsDomain R] [Algebra k R]

lemma quadratic_denominator (B : Subalgebra k R) [Algebra.FiniteType k B] :
    ∃ b ∈ B, b ≠ 0 ∧ ∀ x : R, (∃ q ∈ B, q ≠ 0 ∧ q*x ∈ B) →
      (∃ u ∈ B, ∃ v ∈ B, x^2+v=u*x) → b*x ∈ B := by
  let L := FractionRing B
  let a := algebraMap B L
  obtain ⟨b,nb,h⟩ := clear_integral (k:=k) (B:=B)
  refine ⟨b,b.2,fun e => nb (Subtype.ext e),?_⟩
  rintro x ⟨q,hq,nq,hp⟩ ⟨u,hu,v,hv,e⟩
  let Q : B := ⟨q,hq⟩
  let P : B := ⟨q*x,hp⟩
  let U : B := ⟨u,hu⟩
  let V : B := ⟨v,hv⟩
  have inj : Function.Injective a := IsFractionRing.injective B L
  have nz : a Q ≠ 0 := (map_ne_zero_iff a inj).mpr (fun r => nq (congrArg Subtype.val r))
  have eq : P^2 + V*Q^2 = U*P*Q := by
    apply Subtype.ext
    change (q*x)^2+v*q^2=u*(q*x)*q
    linear_combination q^2 * e
  have z : IsIntegral B (a P / a Q) := by
    have j := congrArg a eq
    rw [map_add,map_pow,map_mul,map_pow,map_mul,map_mul] at j
    apply quadratic_integral (u:=U) (v:=V)
    change (a P/a Q)^2+a V=a U*(a P/a Q)
    rw [← div_mul_cancel₀ (a P) nz] at j
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    linear_combination j
  obtain ⟨c,hc⟩ := h _ z
  have l : c*Q=b*P := by
    apply inj
    rw [map_mul,map_mul]
    change a c=a b*(a P/a Q) at hc
    rw [hc,mul_assoc,div_mul_cancel₀ _ nz]
  have p := congrArg Subtype.val l
  change c.val*q=b.val*(q*x) at p
  have r : b.val*x=c.val := by
    apply mul_right_cancel₀ nq
    rw [p]
    ring
  rw [r]
  exact c.2

end GreenPivot
end

/- # Integral quotients of bounded degree form a finite-dimensional family -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {V : Submodule k K} {x : K}

def shade (x : K) : Polynomial K := C x * X

lemma shade_smul (t : k) (x : K) :
    shade (t • x) = t • shade x := by
  simp only [shade,Algebra.smul_def,map_mul,Polynomial.algebraMap_apply,mul_assoc]

def cone (V : Submodule k K) : Subalgebra k (Polynomial K) :=
  Algebra.adjoin k (shade '' (V : Set K))

lemma mem_cone (h : x ∈ V) : shade x ∈ cone V :=
  Algebra.subset_adjoin (Set.mem_image_of_mem shade h)

lemma cone_finite (h : V.FG) : Algebra.FiniteType k (cone V) := by
  obtain ⟨S,fs,e⟩ := Submodule.fg_def.mp h
  have eq : cone V=Algebra.adjoin k (shade '' S) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨x,hx,rfl⟩
      change x ∈ V at hx
      rw [← e] at hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ hy)
      | zero => simp [shade]
      | add y z _ _ a b =>
        rw [show shade (y+z)=shade y+shade z by simp [shade,add_mul]]
        exact Subalgebra.add_mem _ a b
      | smul a y _ hy =>
        rw [shade_smul]
        exact Subalgebra.smul_mem _ hy a
    apply Algebra.adjoin_le
    rintro _ ⟨x,hx,rfl⟩
    exact mem_cone (e ▸ Submodule.subset_span hx)
  rw [eq]
  exact Algebra.FiniteType.adjoin_of_finite (fs.image _)

lemma cone_coefficient {p : Polynomial K} (h : p ∈ cone V) :
    ∀ n : ℕ, p.coeff n ∈ V^n := by
  unfold cone at h
  induction h using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨x,hx,rfl⟩ := hp
    intro n
    by_cases e : n=1
    · simpa [e,shade] using hx
    · simp [shade,coeff_X,Ne.symm e]
  | algebraMap a =>
    intro n
    rw [Polynomial.algebraMap_apply,coeff_C]
    split
    · next e =>
      rw [e,pow_zero]
      exact Submodule.mem_one.mpr ⟨_,rfl⟩
    exact Submodule.zero_mem _
  | add p q _ _ a b =>
    intro n
    rw [coeff_add]
    exact Submodule.add_mem _ (a n) (b n)
  | mul p q _ _ a b =>
    intro n
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro t ht
    have e : t.1+t.2=n := by simpa using ht
    rw [← e,pow_add]
    exact Submodule.mul_mem_mul (a t.1) (b t.2)

def quadratic (V : Submodule k K) (x : K) :=
  (∃ q ∈ V, q ≠ 0 ∧ q*x ∈ V) ∧ (∃ u ∈ V, ∃ v ∈ V, x^2+v=u*x)

lemma quadratic_lift (one : (1:K) ∈ V) (h : quadratic V x) :
    (∃ q ∈ cone V, q ≠ 0 ∧ q*shade x ∈ cone V) ∧
    (∃ u ∈ cone V, ∃ v ∈ cone V, shade x^2+v=u*shade x) := by
  obtain ⟨⟨q,hq,nq,hx⟩,⟨u,hu,v,hv,e⟩⟩ := h
  have t : X ∈ cone V := by simpa [shade] using mem_cone one
  refine ⟨⟨_,mem_cone hq,by simp [shade,nq],?_⟩,_,mem_cone hu,_,(cone V).mul_mem
    (mem_cone hv) t,?_⟩
  · have eq : shade q*shade x=shade (q*x)*X := by simp [shade]; ring
    rw [eq]
    exact (cone V).mul_mem (mem_cone hx) t
  have r := congrArg (C : K →+* Polynomial K) e
  rw [map_add,map_pow,map_mul] at r
  unfold shade
  linear_combination X^2*r

theorem bounded_quadratic [CharZero k] (h : V.FG) (one : (1:K) ∈ V) :
    ∃ U : Submodule k K, U.FG ∧ ∀ x, quadratic V x → x ∈ U := by
  have : Algebra.FiniteType k (cone V) := cone_finite h
  obtain ⟨p,_,np,hp⟩ := quadratic_denominator (cone V)
  let n := p.natDegree
  let c := p.coeff n
  have nz : c ≠ 0 := leadingCoeff_ne_zero.mpr np
  let f := LinearMap.mulLeft k c⁻¹
  refine ⟨(V^(n+1)).map f,(h.pow _).map f,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := quadratic_lift one hx
  have mem := cone_coefficient (hp _ a b) (n+1)
  rw [shade,← mul_assoc,coeff_mul_X,coeff_mul_C] at mem
  exact Submodule.mem_map.mpr ⟨c*x,mem,show c⁻¹*(c*x)=x from inv_mul_cancel_left₀ nz x⟩

end GreenPivot
end

/- # Specializing a projective chart over an algebraically closed field -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

variable {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]

lemma integral_base {x : E} (h : IsIntegral k x) : ∃ t : k, algebraMap k E t=x := by
  let C := integralClosure k E
  obtain ⟨t,e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k) (K:=C)).2
    (⟨x,h⟩ : C)
  exact ⟨t,congrArg Subtype.val e⟩

lemma pole {x : E} (h : ¬∃ t : k, algebraMap k E t=x) :
    ∃ V : ValuationSubring E, (∀ t : k, algebraMap k E t ∈ V) ∧ x ∉ V := by
  let A : Subalgebra k E := ⊥
  have int : Algebra.IsIntegral k A := by
    apply (Algebra.isIntegral_iff _ _).mpr
    intro y
    obtain ⟨t,e⟩ := Algebra.mem_bot.mp y.2
    have r : y=algebraMap k A t := Subtype.ext e.symm
    rw [r]
    exact isIntegral_algebraMap
  have : IsIntegrallyClosedIn A.toSubring E := by
    apply Subring.isIntegrallyClosedIn_iff.mpr
    intro y hy
    have eq := integral_base (isIntegral_trans (R:=k) (A:=A) y hy)
    exact Algebra.mem_bot.mpr eq
  have ne : x ∉ A.toSubring := fun r => h (Algebra.mem_bot.mp r)
  obtain ⟨V,l,n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn ne
  exact ⟨V,fun t => l (A.algebraMap_mem t),n⟩

lemma residue_map {B : Type} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    {t : B} (h : ¬ IsUnit t) : ∃ φ : B →ₐ[k] k, φ t=0 := by
  obtain ⟨M,hm,sub⟩ := (Ideal.span {t}).exists_le_maximal
    (mt Ideal.span_singleton_eq_top.mp h)
  let _ : Field (B ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite k (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let f : (B ⧸ M) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ k M),?_⟩
  change f (Ideal.Quotient.mk M t)=0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (sub (Ideal.subset_span rfl)), map_zero]

lemma chart {ι : Type} [Fintype ι] {x : ι → E} {i : ι}
    (h : ¬∃ t : k, algebraMap k E t=x i) :
    ∃ j, ∃ B : Subalgebra k E, ∃ φ : B →ₐ[k] k, ∃ t : B,
      φ t=0 ∧ x j ≠ 0 ∧ t.val=(x j)⁻¹ ∧ ∀ l, x l / x j ∈ B := by
  obtain ⟨V,hV,ne⟩ := pole h
  obtain ⟨j,_,big⟩ := univ.exists_max_image (fun l => V.valuation (x l))
    ⟨i,mem_univ i⟩
  have large : 1 < V.valuation (x j) :=
    (lt_of_not_ge (mt (V.valuation_le_one_iff _).mp ne)).trans_le (big _ (mem_univ i))
  have miss : x j ∉ V := mt (V.valuation_le_one_iff _).mpr large.not_ge
  have n : x j ≠ 0 := fun eq => miss (eq ▸ V.zero_mem)
  let S := insert (x j)⁻¹ (Set.range fun l => x l / x j)
  let B := Algebra.adjoin k S
  have ft : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range _).insert _)
  have incl : ∀ a ∈ B, a ∈ V := by
    intro a ha
    unfold B at ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl|⟨l,rfl⟩
      · exact (V.mem_or_inv_mem _).resolve_left miss
      obtain ⟨u,e⟩ := (V.valuation_le_iff _ _).mp (big l (mem_univ l))
      change x l / x j ∈ V
      rw [← e,mul_div_cancel_right₀ _ n]
      exact u.property
    | algebraMap a => exact hV a
    | add _ _ _ _ u v => exact V.add_mem _ _ u v
    | mul _ _ _ _ u v => exact V.mul_mem _ _ u v
  let t : B := ⟨(x j)⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have no : ¬ IsUnit t := by
    intro u
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp u
    have r : (x j)⁻¹*b.val=1 := congrArg Subtype.val hb
    have e : b.val=x j := by
      rw [← mul_inv_cancel_left₀ n b.val,r,mul_one]
    exact miss (e ▸ incl b b.2)
  obtain ⟨φ,hφ⟩ := residue_map (k:=k) no
  exact ⟨j,B,φ,t,hφ,n,rfl,fun l => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self l))⟩

end GreenPivot
end

/- # A normalized rank-one tensor cannot have a pole -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → K} {v : κ → K}

lemma apply_product (p : ι → k) (q : κ → k) (u : ι → K) (v : κ → K) (φ : K →ₗ[k] k) :
    φ ((∑ i, p i • u i)*(∑ j, q j • v j)) =
      ∑ i, ∑ j, p i*q j*φ (u i*v j) := by
  rw [sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma no_at_infinity (a : LinearIndependent k u) (b : LinearIndependent k v)
    (x : ι × κ → k) (i : ι) (j : κ) (one : x (i,j)=1)
    (rank : ∀ l m, x (l,j)*x (i,m)=x (l,m))
    (kill : ∀ φ : K →ₗ[k] k, ∑ l, ∑ m, x (l,m)*φ (u l*v m)=0) : False := by
  let p := fun l => x (l,j)
  let q := fun m => x (i,m)
  have nx : (∑ l, p l • u l) ≠ 0 :=
    fun h => one_ne_zero (one.symm.trans (Fintype.linearIndependent_iff.mp a p h i))
  have ny : (∑ m, q m • v m) ≠ 0 :=
    fun h => one_ne_zero (one.symm.trans (Fintype.linearIndependent_iff.mp b q h j))
  apply mul_ne_zero nx ny
  let B := Module.Free.chooseBasis k K
  apply B.ext_elem
  intro l
  rw [← B.coord_apply,apply_product,map_zero]
  simp only [p,q,rank]
  exact kill _

lemma specialize_sum {J : Type} [Fintype J] {B : Subalgebra k E} (ψ : B →ₐ[k] k)
    {t : B} (ht : ψ t=0) {e : E} (te : t.val=e⁻¹)
    {x : J → E} {r : J → B} (hr : ∀ i, (r i).val=x i/e) (p : J → k) (c : k)
    (eq : ∑ i, x i*algebraMap k E (p i)=algebraMap k E c) :
    ∑ i, ψ (r i)*p i=0 := by
  have h : ∑ i, r i*algebraMap k B (p i)=t*algebraMap k B c := by
    apply Subtype.ext
    change B.val (∑ i, r i*algebraMap k B (p i))=B.val (t*algebraMap k B c)
    simp only [map_sum,map_mul,AlgHom.commutes,Subalgebra.coe_val,hr,te]
    rw [← eq,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have q := congrArg ψ h
  simpa only [map_sum,map_mul,AlgHom.commutes,show ∀ x : k, algebraMap k k x=x from fun _ => rfl,ht,zero_mul] using q

theorem scalar_tensor [IsAlgClosed k] (a : LinearIndependent k u) (b : LinearIndependent k v)
    (x : ι × κ → E) (rank : ∀ i j l m, x (l,j)*x (i,m)=x (i,j)*x (l,m))
    (prod : ∀ φ : K →ₗ[k] k, ∑ i, ∑ j, x (i,j)*algebraMap k E (φ (u i*v j))=
      algebraMap k E (φ 1)) (l : ι × κ) : ∃ t : k, algebraMap k E t=x l := by
  by_contra fail
  obtain ⟨⟨i,j⟩,B,ψ,t,zero,nz,te,mem⟩ := chart fail
  let r : ι × κ → B := fun a => ⟨_,mem a⟩
  apply no_at_infinity a b (fun a => ψ (r a)) i j
  · have one : r (i,j)=1 := Subtype.ext (div_self nz)
    rw [one,map_one]
  · intro l m
    have e : r (l,j)*r (i,m)=r (l,m) := by
      apply Subtype.ext
      change x (l,j)/x (i,j)*(x (i,m)/x (i,j))=x (l,m)/x (i,j)
      rw [div_mul_div_comm,rank,mul_div_mul_left _ _ nz]
    rw [← map_mul,e]
  intro φ
  rw [← Fintype.sum_prod_type (fun z : ι × κ => ψ (r z)*φ (u z.1*v z.2))]
  exact specialize_sum ψ zero te (x:=x) (r:=r) (fun _ => rfl)
    (fun z => φ (u z.1*v z.2)) (φ 1) (by rw [Fintype.sum_prod_type]; exact prod φ)

end GreenPivot
end

/- # An infinite sample and an affine chart for the coordinates -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open Filter

def observer := Ultrafilter.of (atTop : Filter ℕ)
abbrev along : Filter ℕ := (observer : Filter ℕ)
abbrev Limit (k : Type) := Germ along k

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def liftSeq (f : ℕ → k) : Limit k := Germ.ofFun f

def constants (k : Type) [Field k] : k →+* Limit k where
  toFun x := liftSeq fun _ => x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable abbrev limitAlg (k : Type) [Field k] : Algebra k (Limit k) :=
  (constants k).toAlgebra
attribute [local instance] limitAlg

lemma infinitely_many {p : ℕ → Prop} (h : ∀ᶠ i in along, p i) :
    ∃ i j, i ≠ j ∧ p i ∧ p j := by
  obtain ⟨i,hi⟩ := h.exists
  have large := (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le atTop)
  obtain ⟨j,hj,e⟩ := (h.and large).exists
  exact ⟨i,j,e.ne,hi,hj⟩

omit [Field k] in
lemma sample_eq {f g : ℕ → k} : liftSeq f=liftSeq g ↔ ∀ᶠ i in along, f i=g i :=
  Germ.coe_eq

omit [Field k] in
lemma sample_ne {f g : ℕ → k} (h : ∀ᶠ i in along, f i ≠ g i) : liftSeq f ≠ liftSeq g := by
  intro e
  obtain ⟨_,u,v⟩ := (h.and (sample_eq.mp e)).exists
  exact u v

lemma sample_value {f : ℕ → k} {a : k} :
    liftSeq f=algebraMap k (Limit k) a ↔ ∀ᶠ i in along, f i=a :=
  sample_eq (g:=fun _ => a)

lemma sample_sum {ι : Type} (S : Finset ι) (f : ι → ℕ → k) :
    (∑ i ∈ S, liftSeq (f i))=liftSeq (fun n => ∑ i ∈ S, f i n) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];rfl
  | @insert i S ni ih =>
    simp_rw [sum_insert ni,ih]
    rfl

lemma sample_constant {ι : Type} [Finite ι] (f : ι → ℕ → k)
    (h : ∀ i, ∃ t : k, algebraMap k (Limit k) t=liftSeq (f i)) :
    ∃ a b : ℕ, a ≠ b ∧ ∀ i, f i a=f i b := by
  choose t e using h
  have ev : ∀ᶠ n in along, ∀ i, f i n=t i :=
    eventually_all.mpr (fun i => sample_value.mp (e i).symm)
  obtain ⟨a,b,n,u,v⟩ := infinitely_many ev
  exact ⟨a,b,n,fun i => (u _).trans (v _).symm⟩

lemma coordinates {U : Submodule k K} (fg : U.FG) :
    ∃ d : ℕ, ∃ u : Fin d → K, LinearIndependent k u ∧
      ∀ a ∈ U, ∃ p : Fin d → k, ∑ i, p i • u i = a := by
  have : Module.Finite k U := Module.Finite.iff_fg.mpr fg
  let B := Module.finBasis k U
  refine ⟨Module.finrank k U,U.subtype ∘ B,B.linearIndependent.map' U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective),?_⟩
  intro a ha
  let x : U := ⟨a,ha⟩
  refine ⟨fun i => B.repr x i,?_⟩
  have e := congrArg U.subtype (B.sum_repr x)
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e

end GreenPivot
end

/- # Two proportional values in every sequence of bounded units -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open Filter
attribute [local instance] limitAlg

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
  {ι : Type} [Fintype ι] {u : ι → K}

lemma constant_products (a : LinearIndependent k u) (p q : ℕ → ι → k)
    (h : ∀ n, (∑ i, p n i • u i)*(∑ j, q n j • u j)=1) :
    ∃ r s : ℕ, r ≠ s ∧ ∀ i j, p r i*q r j=p s i*q s j := by
  let f (z : ι × ι) (n : ℕ) := p n z.1*q n z.2
  let x (z : ι × ι) := liftSeq (f z)
  have rank (i j l m : ι) : x (l,j)*x (i,m)=x (i,j)*x (l,m) := by
    change liftSeq (fun n => f (l,j) n*f (i,m) n) =
      liftSeq (fun n => f (i,j) n*f (l,m) n)
    apply congrArg liftSeq
    funext n
    dsimp [f]
    ring
  have prod (φ : K →ₗ[k] k) :
      ∑ i, ∑ j, x (i,j)*algebraMap k (Limit k) (φ (u i*u j)) =
        algebraMap k (Limit k) (φ 1) := by
    let y (i j : ι) (n : ℕ) := p n i*q n j*φ (u i*u j)
    change ∑ i, ∑ j, liftSeq (y i j) = liftSeq (fun _ => φ 1)
    simp_rw [sample_sum]
    apply congrArg liftSeq
    funext n
    exact (apply_product (p n) (q n) u u φ).symm.trans (congrArg φ (h n))
  obtain ⟨r,s,ne,e⟩ := sample_constant f (scalar_tensor a a x rank prod)
  exact ⟨r,s,ne,fun i j => e (i,j)⟩

lemma bounded_units {U : Submodule k K} (fg : U.FG) {w : ℕ → K}
    (h : ∀ i, w i ≠ 0) (p : ∀ i, w i ∈ U) (q : ∀ i, (w i)⁻¹ ∈ U) :
    ∃ r s : ℕ, r ≠ s ∧ ∃ c : k, w r=algebraMap k K c*w s := by
  obtain ⟨d,u,li,expand⟩ := coordinates fg
  choose v ev using fun i => expand _ (p i)
  choose z ez using fun i => expand _ (q i)
  obtain ⟨r,s,ne,e⟩ := constant_products li v z (fun n => by
    rw [ev,ez,mul_inv_cancel₀ (h n)])
  have ex : ∃ i, z r i ≠ 0 := by
    by_contra! no
    have eq := ez r
    simp [no] at eq
    exact h r eq.symm
  obtain ⟨i,nz⟩ := ex
  have eq : z r i • w r=z s i • w s := by
    rw [← ev r,← ev s,Finset.smul_sum,Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [smul_smul,smul_smul,mul_comm (z r i),e,mul_comm]
  refine ⟨r,s,ne,(z r i)⁻¹*z s i,?_⟩
  rw [← Algebra.smul_def,mul_smul,← eq,inv_smul_smul₀ nz]

theorem quadratic_units [CharZero k] {V : Submodule k K} (fg : V.FG) (one : (1:K) ∈ V)
    {w : ℕ → K} (n : ∀ i, w i ≠ 0) (h : ∀ i, quadratic V (w i))
    (p : ∀ i, quadratic V (w i)⁻¹) :
    ∃ r s : ℕ, r ≠ s ∧ ∃ c : k, w r=algebraMap k K c*w s := by
  obtain ⟨U,fin,fit⟩ := bounded_quadratic fg one
  exact bounded_units fin n (fun i => fit _ (h i)) (fun i => fit _ (p i))


end GreenPivot
end

/- # Two independent motions over a fixed collinearity -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

abbrev Vec (K : Type) := K × K

def cross {K : Type} [CommRing K] (x y : Vec K) := x.1*y.2-x.2*y.1

structure Frame (K : Type) where
  p : Vec K
  u : Vec K
  v : Vec K

variable {K : Type} [Field K]

def Frame.det (Y : Frame K) := cross Y.u Y.v

def coupled (Y Z : Frame K) (l : K) :=
  Y.det ≠ 0 ∧ Z.det ≠ 0 ∧ Z.p ≠ Y.p ∧ l ≠ 0 ∧
  cross (Z.p-Y.p) Z.u=l*cross (Z.p-Y.p) Y.u ∧
  cross (Z.p-Y.p) Z.v=l*cross (Z.p-Y.p) Y.v

variable {Y Z : Frame K} {l : K}

lemma coupled.flip (h : coupled Y Z l) : coupled Z Y l⁻¹ := by
  obtain ⟨a,b,c,n,u,v⟩ := h
  have neg (w : Vec K) : cross (Y.p-Z.p) w= -cross (Z.p-Y.p) w := by
    simp only [cross,Prod.fst_sub,Prod.snd_sub]
    ring
  refine ⟨b,a,c.symm,inv_ne_zero n,?_,?_⟩
  · rw [neg,neg Z.u,u,mul_neg,inv_mul_cancel_left₀ n]
  rw [neg,neg Z.v,v,mul_neg,inv_mul_cancel_left₀ n]

lemma cross_test (d w u v : Vec K) :
    cross d w*cross u v=cross d u*cross w v+cross d v*cross u w := by
  unfold cross
  ring

lemma cross_rank {u v d : Vec K} (h : d ≠ 0) (a : cross d u=0) (b : cross d v=0) :
    cross u v=0 := by
  have z (w : Vec K) : cross d w*cross u v=0 := by rw [cross_test,a,b];ring
  by_contra n
  apply h
  have x := (mul_eq_zero.mp (z (0,1))).resolve_right n
  have y := (mul_eq_zero.mp (z (1,0))).resolve_right n
  exact Prod.ext (by simpa [cross] using x) (by simpa [cross] using y)

lemma coupled.root (h : coupled Y Z l) :
    l^2 + Z.det*Y.det⁻¹ = ((cross Z.u Y.v+cross Y.u Z.v)*Y.det⁻¹)*l := by
  obtain ⟨a,b,c,n,u,v⟩ := h
  have p : cross (Z.p-Y.p) (Z.u-l • Y.u)=0 := by
    simp only [cross,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at u ⊢
    linear_combination u
  have q : cross (Z.p-Y.p) (Z.v-l • Y.v)=0 := by
    simp only [cross,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at v ⊢
    linear_combination v
  have r := cross_rank (sub_ne_zero.mpr c) p q
  have eq : l^2*Y.det+Z.det=(cross Z.u Y.v+cross Y.u Z.v)*l := by
    simp only [Frame.det,cross,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at r ⊢
    linear_combination r
  calc
    _ = (l^2*Y.det+Z.det)*Y.det⁻¹ := by rw [add_mul,mul_assoc,mul_inv_cancel₀ a,mul_one]
    _ = _ := by rw [eq];ring

structure stored {k : Type} [Field k] [Algebra k K] (S : Submodule k K)
    (Y : Frame K) : Prop where
  p : Y.p.1 ∈ S ∧ Y.p.2 ∈ S
  u : Y.u.1 ∈ S ∧ Y.u.2 ∈ S
  v : Y.v.1 ∈ S ∧ Y.v.2 ∈ S
  det : Y.det ∈ S
  inv : Y.det⁻¹ ∈ S

variable {k : Type} [Field k] [Algebra k K] {S : Submodule k K}

lemma cross_mem {x y : Vec K} (a : x.1 ∈ S ∧ x.2 ∈ S) (b : y.1 ∈ S ∧ y.2 ∈ S) :
    cross x y ∈ S^2 := by
  rw [sq]
  exact Submodule.sub_mem _ (Submodule.mul_mem_mul a.1 b.2) (Submodule.mul_mem_mul a.2 b.1)

lemma quadratic_of_coupled (h : coupled Y Z l) (a : stored S Y) (b : stored S Z)
    (one : (1:K) ∈ S) : quadratic (S^3) l := by
  have mul {x y : K} (u : x ∈ S^2) (v : y ∈ S) : x*y ∈ S^3 := by
    rw [show (3:ℕ)=2+1 from rfl,pow_succ]
    exact Submodule.mul_mem_mul u v
  have raise {x : K} (u : x ∈ S^2) : x ∈ S^3 := by simpa using mul u one
  have diff : (Z.p-Y.p).1 ∈ S ∧ (Z.p-Y.p).2 ∈ S :=
    ⟨S.sub_mem b.p.1 a.p.1,S.sub_mem b.p.2 a.p.2⟩
  refine ⟨?_,_,mul (Submodule.add_mem _ (cross_mem b.u a.v) (cross_mem a.u b.v)) a.inv,
    _,raise (by rw [sq];exact Submodule.mul_mem_mul b.det a.inv),h.root⟩
  obtain ⟨ny,_,ne,_,u,v⟩ := h
  by_cases z : cross (Z.p-Y.p) Y.u=0
  · have nz : cross (Z.p-Y.p) Y.v ≠ 0 := fun p => ny (cross_rank (sub_ne_zero.mpr ne) z p)
    exact ⟨_,raise (cross_mem diff a.v),nz,by rw [mul_comm,← v];exact raise (cross_mem diff b.v)⟩
  exact ⟨_,raise (cross_mem diff a.u),z,by rw [mul_comm,← u];exact raise (cross_mem diff b.u)⟩

end GreenPivot
end

/- # Lifting frames to an extension or to an ultraproduct -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open Filter
attribute [local instance] limitAlg

variable {k K : Type} [Field k] [Field K]

def embed (f : k →+* K) (Y : Frame k) : Frame K :=
  ⟨(f Y.p.1,f Y.p.2),(f Y.u.1,f Y.u.2),(f Y.v.1,f Y.v.2)⟩

lemma embed_det (f : k →+* K) (Y : Frame k) : (embed f Y).det=f Y.det := by
  simp [Frame.det,cross,embed]

lemma coupled.embed_map (f : k →+* K) {Y Z : Frame k} {l : k} (h : coupled Y Z l) :
    coupled (embed f Y) (embed f Z) (f l) := by
  obtain ⟨a,b,c,n,u,v⟩ := h
  refine ⟨by simpa [embed_det] using a,by simpa [embed_det] using b,?_,
    (map_ne_zero_iff f f.injective).mpr n,?_,?_⟩
  · intro e
    exact c (Prod.ext (f.injective (congrArg Prod.fst e)) (f.injective (congrArg Prod.snd e)))
  · simpa [embed,cross] using congrArg f u
  · simpa [embed,cross] using congrArg f v

def sampled (Y : ℕ → Frame k) : Frame (Limit k) :=
  ⟨(liftSeq (fun i => (Y i).p.1),liftSeq (fun i => (Y i).p.2)),
    (liftSeq (fun i => (Y i).u.1),liftSeq (fun i => (Y i).u.2)),
    (liftSeq (fun i => (Y i).v.1),liftSeq (fun i => (Y i).v.2))⟩

lemma coupled_limit {Y Z : ℕ → Frame k} {l : ℕ → k} (h : ∀ᶠ i in along, coupled (Y i) (Z i) (l i)) :
    coupled (sampled Y) (sampled Z) (liftSeq l) := by
  refine ⟨sample_ne (f:=fun i => (Y i).det) (g:=fun _ => 0) (h.mono fun _ a => a.1),
    sample_ne (f:=fun i => (Z i).det) (g:=fun _ => 0) (h.mono fun _ a => a.2.1),?_,
    sample_ne (f:=l) (g:=fun _ => 0) (h.mono fun _ a => a.2.2.2.1),?_,?_⟩
  · intro e
    have a : ∀ᶠ i in along, (Z i).p.1=(Y i).p.1 :=
      sample_eq.mp (congrArg Prod.fst e)
    have b : ∀ᶠ i in along, (Z i).p.2=(Y i).p.2 :=
      sample_eq.mp (congrArg Prod.snd e)
    obtain ⟨i,p,f,g⟩ := (h.and (a.and b)).exists
    exact p.2.2.1 (Prod.ext f g)
  · exact (sample_eq (f:=fun i => cross ((Z i).p-(Y i).p) (Z i).u)
      (g:=fun i => l i*cross ((Z i).p-(Y i).p) (Y i).u)).mpr (h.mono fun _ a => a.2.2.2.2.1)
  exact (sample_eq (f:=fun i => cross ((Z i).p-(Y i).p) (Z i).v)
    (g:=fun i => l i*cross ((Z i).p-(Y i).p) (Y i).v)).mpr (h.mono fun _ a => a.2.2.2.2.2)

lemma bounded_frame [Algebra k K] (Z : Frame K) :
    ∃ S : Submodule k K, S.FG ∧ (1:K) ∈ S ∧ stored S Z ∧
      ∀ Y : Frame k, stored S (embed (algebraMap k K) Y) := by
  let W : Finset K := {1,Z.p.1,Z.p.2,Z.u.1,Z.u.2,Z.v.1,Z.v.2,Z.det,Z.det⁻¹}
  let S := Submodule.span k (W : Set K)
  have incl (x : K) (h : x ∈ W) : x ∈ S := Submodule.subset_span h
  have one : (1:K) ∈ S := incl _ (by simp [W])
  refine ⟨S,Submodule.fg_span W.finite_toSet,one,?_,?_⟩
  · exact ⟨⟨incl _ (by simp [W]),incl _ (by simp [W])⟩,
      ⟨incl _ (by simp [W]),incl _ (by simp [W])⟩,
      ⟨incl _ (by simp [W]),incl _ (by simp [W])⟩,incl _ (by simp [W]),incl _ (by simp [W])⟩
  have a (x : k) : algebraMap k K x ∈ S := by simpa [Algebra.smul_def] using S.smul_mem x one
  intro Y
  exact ⟨⟨a _,a _⟩,⟨a _,a _⟩,⟨a _,a _⟩,by rw [embed_det];apply a,
    by rw [embed_det,← map_inv₀];apply a⟩

end GreenPivot
end

/- # An absolute bound for complete grids with no factorizable rectangle -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open Filter
attribute [local instance] limitAlg

lemma infinite_rectangle {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (Y Z : ℕ → Frame k) (l : ℕ → ℕ → k)
    (h : ∀ i j, coupled (Y i) (Z j) (l i j)) :
    ∃ a b c d : ℕ, a ≠ b ∧ c ≠ d ∧ l a c*l b d=l a d*l b c := by
  let W := sampled Z
  let x (i : ℕ) := embed (algebraMap k (Limit k)) (Y i)
  let r (i : ℕ) := liftSeq (l i)
  have link (i : ℕ) : coupled (x i) W (r i) :=
    coupled_limit (Y:=fun _ => Y i) (Z:=Z) (l:=l i) (Eventually.of_forall (h i))
  obtain ⟨S,fg,one,a,b⟩ := bounded_frame (k:=k) W
  have one' : (1:Limit k) ∈ S^3 := by
    rw [pow_succ,sq]
    simpa using Submodule.mul_mem_mul (Submodule.mul_mem_mul one one) one
  obtain ⟨i,j,ne,t,e⟩ := quadratic_units (fg.pow 3) one' (w:=r)
    (fun i => (link i).2.2.2.1)
    (fun i => quadratic_of_coupled (link i) (b _) a one)
    (fun i => quadratic_of_coupled (link i).flip a (b _) one)
  have many : ∀ᶠ n in along, l i n=t*l j n :=
    (sample_eq (f:=l i) (g:=fun n => t*l j n)).mp e
  obtain ⟨c,d,cd,u,v⟩ := infinitely_many many
  exact ⟨i,j,c,d,ne,cd,by rw [u,v];ring⟩

def goodGrid (n : ℕ) : Prop :=
  ∀ (Y Z : ℕ → Frame ℝ) (l : ℕ → ℕ → ℝ),
    (∀ i < n, ∀ j < n, coupled (Y i) (Z j) (l i j)) →
    ∃ a < n, ∃ b < n, ∃ c < n, ∃ d < n, a ≠ b ∧ c ≠ d ∧ l a c*l b d=l a d*l b c

/-- Only the existence of this absolute side length is needed. -/
theorem grid_bound : ∃ n : ℕ, 0 < n ∧ goodGrid n := by
  by_contra! no
  have bad (n : ℕ) : ¬goodGrid (n+1) := no _ (Nat.succ_pos _)
  unfold goodGrid at bad
  push Not at bad
  choose Y Z l hit ex using bad
  let k := Limit ℝ
  have : CharZero k := by
    refine ⟨?_⟩
    intro m n e
    have r : (m:ℝ)=n := (constants ℝ).injective (by rw [map_natCast,map_natCast];exact e)
    exact_mod_cast r
  let K := AlgebraicClosure k
  let f := algebraMap k K
  let X (i : ℕ) := sampled fun n => Y n i
  let W (j : ℕ) := sampled fun n => Z n j
  let r (i j : ℕ) := liftSeq fun n => l n i j
  have high (i : ℕ) : ∀ᶠ n in along, i < n+1 :=
    ((eventually_ge_atTop i).filter_mono (Ultrafilter.of_le atTop)).mono
      (fun _ le => Nat.lt_succ_of_le le)
  have good (i j : ℕ) : coupled (X i) (W j) (r i j) := by
    apply coupled_limit
    filter_upwards [high i,high j] with n a b
    exact hit _ _ a _ b
  obtain ⟨a,b,c,d,ab,cd,e⟩ := infinite_rectangle (fun i => embed f (X i))
    (fun i => embed f (W i)) (fun i j => f (r i j))
    (fun i j => (good i j).embed_map f)
  have g : r a c*r b d=r a d*r b c := f.injective (by rw [map_mul,map_mul];exact e)
  have h : ∀ᶠ n in along, l n a c*l n b d=l n a d*l n b c := sample_eq.mp g
  have z : ∀ᶠ _ in along, False := by
    filter_upwards [high a,high b,high c,high d,h] with n ha hb hc hd eq
    exact ex n a ha b hb c hc d hd ab cd eq
  exact z.exists.elim (fun _ t => t)


end GreenPivot
end

/- # Counting all complete grids with repetitions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

variable {I J : Type} [Fintype I] [Fintype J] {C h : ℕ}

def population (r : I → J → Prop) : ℕ := (univ.filter fun p : I × J => r p.1 p.2).card

lemma pop_sum (r : I → J → Prop) : population r = ∑ i, (univ.filter (r i)).card := by
  simp only [population,card_filter,Fintype.sum_prod_type]

lemma pop_flip (r : I → J → Prop) : population (fun j i => r i j) = population r := by
  simp only [pop_sum,card_filter]
  exact sum_comm

def scale (C h : ℕ) := (2*C)^h*(2*C)

/-- Take h independent columns. The reciprocal of the density stays
bounded in terms of h and the old reciprocal density. -/
lemma one_power [Nonempty J] (r : I → J → Prop)
    (dense : Fintype.card I * Fintype.card J ≤ C*population r) (h : ℕ) :
    Fintype.card I * Fintype.card (Fin h → J) ≤
      scale C h * population (fun i (z : Fin h → J) => ∀ j, r i (z j)) := by
  let a := Fintype.card I
  let n := Fintype.card J
  let N (i : I) := univ.filter (r i)
  let d (i : I) := (N i).card
  let S := univ.filter fun i => n ≤ 2*C*d i
  have bound : a ≤ 2*C*S.card := by
    have e (i : I) : 2*C*d i ≤ n+(if n ≤ 2*C*d i then 2*C*n else 0) := by
      split
      · exact le_add_left (Nat.mul_le_mul_left _ (card_le_univ _))
      · omega
    have t := sum_le_sum (s:=univ) (fun i _ => e i)
    rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,card_univ] at t
    change 2*C*(∑ i, d i) ≤ a*n+S.card*(2*C*n) at t
    rw [pop_sum] at dense
    change a*n ≤ C*∑ i, d i at dense
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Fintype.card_pos)
    linarith only [dense,t]
  have count (i : I) :
      (univ.filter fun z : Fin h → J => ∀ j, r i (z j)).card=(d i)^h := by
    have eq : (univ.filter fun z : Fin h → J => ∀ j, r i (z j)) =
        Fintype.piFinset (fun _ : Fin h => N i) := by
      ext z
      simp [Fintype.mem_piFinset,N]
    rw [eq,Fintype.card_piFinset]
    simp [d]
  rw [pop_sum,Fintype.card_fun,Fintype.card_fin]
  have e : population (fun i (z : Fin h → J) => ∀ j, r i (z j))=∑ i, (d i)^h := by
    rw [pop_sum]
    apply sum_congr rfl
    intro i _
    exact (by convert! count i using 2; congr 1)
  rw [pop_sum] at e
  rw [e]
  have lo : S.card*n^h ≤ (2*C)^h*∑ i, (d i)^h := by
    calc
      _ = ∑ _ ∈ S, n^h := by simp
      _ ≤ ∑ i ∈ S, (2*C*d i)^h :=
        sum_le_sum fun i hi => Nat.pow_le_pow_left (mem_filter.mp hi).2 _
      _ ≤ ∑ i, (2*C*d i)^h := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp only [mul_pow,mul_sum]
  apply (Nat.mul_le_mul_right (n^h) bound).trans
  unfold scale
  rw [Nat.mul_assoc (2*C) S.card]
  exact (Nat.mul_le_mul_left _ lo).trans (le_of_eq (by ring))

def block (r : I → J → Prop) (h : ℕ) :
    (Fin h → I) → (Fin h → J) → Prop := fun x z => ∀ i j, r (x i) (z j)

lemma grid_density [Nonempty I] [Nonempty J] (r : I → J → Prop)
    (dense : Fintype.card I * Fintype.card J ≤ C*population r) (h : ℕ) :
    Fintype.card (Fin h → I) * Fintype.card (Fin h → J) ≤
      scale (scale C h) h * population (block r h) := by
  let p := fun i (z : Fin h → J) => ∀ j, r i (z j)
  have a : Fintype.card (Fin h → J)*Fintype.card I ≤
      scale C h * population (fun z i => p i z) := by
    rw [mul_comm,pop_flip p]
    exact one_power r dense h
  have b := one_power (fun z i => p i z) a h
  rw [mul_comm,← pop_flip (block r h)]
  exact b

end GreenPivot
end

/- # Resampling one row index and one column index -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

variable {I J : Type} [Fintype I] [Fintype J] {h C : ℕ}

abbrev Sample (I J : Type) (h : ℕ) := (Fin h → I) × (Fin h → J)

def pick (a b : Fin h) (w : Sample I J h) := (w.1 a,w.2 b)

def patch (a b : Fin h) (w : Sample I J h) (r : I × J) : Sample I J h :=
  (Function.update w.1 a r.1, Function.update w.2 b r.2)

def exchange (a b : Fin h) (s : Sample I J h × (I × J)) :=
  (patch a b s.1 s.2,pick a b s.1)

omit [Fintype I] [Fintype J] in
lemma exchange_twice (a b : Fin h) : Function.Involutive (exchange (I:=I) (J:=J) a b) := by
  intro s
  simp [exchange,pick,patch]

omit [Fintype I] [Fintype J] in
lemma pick_away {a b c d : Fin h} (e : a ≠ b) (g : c ≠ d) (w : Sample I J h) (r : I × J) :
    pick a c (patch b d w r)=pick a c w := by simp [pick,patch,e,g]

lemma density_color {P Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] (S : Finset P) (f : P → Q) :
    ∃ i : Q, S.card ≤ Fintype.card Q*(S.filter fun x => f x=i).card := by
  let a := fun i => (S.filter fun x => f x=i).card
  obtain ⟨i,_,big⟩ := univ.exists_max_image a univ_nonempty
  have eq := card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  refine ⟨i,eq.le.trans ?_⟩
  rw [← card_univ]
  exact sum_le_card_nsmul _ _ _ big

lemma resample [Nonempty I] [Nonempty J] {a b c d : Fin h} (ab : a ≠ b) (cd : c ≠ d)
    (S : Finset (Sample I J h)) (H : (I × J) → (I × J) → Prop)
    (many : Fintype.card (Sample I J h) ≤ C*S.card)
    (good : ∀ w ∈ S, H (pick a c w) (pick b d w)) :
    ∃ z, Fintype.card (I × J) ≤ C*(univ.filter (H z)).card := by
  obtain ⟨z,_,largest⟩ := univ.exists_max_image (fun z => (univ.filter (H z)).card)
    univ_nonempty
  let p := fun w v => H (pick a c (w : Sample I J h)) v
  have cost : S.card*Fintype.card (I × J) ≤ population p := by
    rw [← card_univ,← card_product]
    apply card_le_card_of_injOn (exchange b d)
    · intro t ht
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change H (pick a c (patch b d t.1 t.2)) (pick b d t.1)
      rw [pick_away ab cd]
      exact good _ (mem_product.mp ht).1
    exact (exchange_twice _ _).injective.injOn
  have bound : population p ≤ Fintype.card (Sample I J h)*(univ.filter (H z)).card := by
    rw [pop_sum,← card_univ (α:=Sample I J h)]
    exact sum_le_card_nsmul _ _ _ (fun w _ => largest _ (mem_univ (pick a c w)))
  refine ⟨z,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Sample I J h))
  calc
    _ ≤ C*S.card*Fintype.card (I × J) := Nat.mul_le_mul_right _ many
    _ ≤ _ := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ (cost.trans bound)).trans (le_of_eq (by ring))

end GreenPivot
end

/- # Factoring the ray parameters on a dense set of edges -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {h C : ℕ}

def corner (r : I → J → Prop) (l : I → J → ℝ) (p q : I × J) :=
  r p.1 p.2 ∧ r p.1 q.2 ∧ r q.1 p.2 ∧ r q.1 q.2 ∧
  l p.1 p.2 * l q.1 q.2 = l p.1 q.2 * l q.1 p.2

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
lemma sampled_corner (ph : 0 < h) (g : goodGrid h)
    {r : I → J → Prop} {l : I → J → ℝ} {Y : I → Frame ℝ} {Z : J → Frame ℝ}
    (hit : ∀ i j, r i j → coupled (Y i) (Z j) (l i j))
    (w : Sample I J h) (all : block r h w.1 w.2) :
    ∃ a b c d : Fin h, a ≠ b ∧ c ≠ d ∧ corner r l (pick a c w) (pick b d w) := by
  let k (i : ℕ) : Fin h := ⟨i%h,Nat.mod_lt _ ph⟩
  let x (i : ℕ) := w.1 (k i)
  let z (i : ℕ) := w.2 (k i)
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,e⟩ := g (fun i => Y (x i)) (fun j => Z (z j))
    (fun i j => l (x i) (z j)) (fun i _ j _ => hit _ _ (all _ _))
  have inj {i j : ℕ} (a : i < h) (b : j < h) (m : k i=k j) : i=j := by
    simpa [k,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using congrArg Fin.val m
  exact ⟨k a,k b,k c,k d,fun h => ab (inj ha hb h),fun h => cd (inj hc hd h),
    all _ _,all _ _,all _ _,all _ _,e⟩

def gridCost (C h : ℕ) := scale (scale C h) h * Fintype.card (Fin h × Fin h × Fin h × Fin h)

lemma many_corners (ph : 0 < h) (g : goodGrid h)
    {r : I → J → Prop} {l : I → J → ℝ} {Y : I → Frame ℝ} {Z : J → Frame ℝ}
    (dense : Fintype.card I*Fintype.card J ≤ C*population r)
    (hit : ∀ i j, r i j → coupled (Y i) (Z j) (l i j)) :
    ∃ p, Fintype.card (I × J) ≤ gridCost C h*(univ.filter (corner r l p)).card := by
  have : NeZero h := ⟨ph.ne'⟩
  let G := univ.filter (fun w : Sample I J h => block r h w.1 w.2)
  have size : Fintype.card (Sample I J h) ≤ scale (scale C h) h*G.card := by
    rw [Fintype.card_prod]
    exact grid_density r dense h
  choose! i j a b ij ab c using fun w (hw : w ∈ G) =>
    sampled_corner ph g hit w (mem_filter.mp hw).2
  let code := fun w => (i w,j w,a w,b w)
  obtain ⟨⟨u,v,x,z⟩,s⟩ := density_color G code
  let S := G.filter fun w => code w=(u,v,x,z)
  have enough : Fintype.card (Sample I J h) ≤ gridCost C h*S.card := by
    unfold gridCost
    rw [mul_assoc]
    exact size.trans (Nat.mul_le_mul_left _ s)
  have ne : S.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,mul_zero] at enough
    exact Fintype.card_pos.not_ge enough
  have ok (w : Sample I J h) (hw : w ∈ S) :
      u ≠ v ∧ x ≠ z ∧ corner r l (pick u x w) (pick v z w) := by
    obtain ⟨t,e⟩ := mem_filter.mp hw
    simp only [code,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact ⟨ij _ t,ab _ t,c _ t⟩
  obtain ⟨w,hw⟩ := ne
  exact resample (ok w hw).1 (ok w hw).2.1 S (corner r l) enough (fun w hw => (ok _ hw).2.2)

end GreenPivot
end

/- # Dense collinear triples forbid two independent motions fixing the pivots -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPivot

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web

variable {A : Finset P} {T : Finset (P × P)} {n k C : ℕ}

def ratiosFit (A : Finset P) (T : Finset (P × P))
    (Y Z : P → Frame ℝ) (l : P → P → ℝ) :=
  ∀ x z, (x,z) ∈ T → x ≠ z ∧ coupled (Y x) (Z z) (l x z) ∧
    ∃ b ∈ A, z-b=l x z • (x-b)

lemma fit_dense (h : ℕ) (ph : 0 < h) (g : goodGrid h)
    (an : A.Nonempty) (sub : T ⊆ A ×ˢ A) (d : A.card^2 ≤ C*T.card)
    (Y Z : P → Frame ℝ) (l : P → P → ℝ)
    (nz : ∀ x z, l x z ≠ 0) (fit : ratiosFit A T Y Z l) :
    ∃ s t : P → ℝ, (∀ x ∈ A, s x ≠ 0) ∧ (∀ x ∈ A, t x ≠ 0) ∧
      A.card^2 ≤ gridCost C h*(Spatial.agreements A s t).card := by
  let r (x z : A) := (x.val,z.val) ∈ T
  have : Nonempty ↥A := an.to_subtype
  have den : Fintype.card ↥A*Fintype.card ↥A ≤ C*population r := by
    rw [Fintype.card_coe,← sq]
    apply d.trans
    apply Nat.mul_le_mul_left
    unfold population
    refine le_trans ?_ (card_image_le (f:=fun p : ↥A × ↥A => (p.1.val,p.2.val)))
    apply card_le_card
    intro w hw
    obtain ⟨a,b⟩ := mem_product.mp (sub hw)
    refine mem_image.mpr ⟨(⟨w.1,a⟩,⟨w.2,b⟩),?_,rfl⟩
    exact (@Finset.mem_filter (↥A × ↥A) (fun p => r p.1 p.2)
      (fun p => Classical.propDecidable _) _ _).mpr ⟨mem_univ _,hw⟩
  let m (x z : A) := l x.val z.val
  obtain ⟨p,sz⟩ := many_corners ph g (Y:=fun x : A => Y x.val) (Z:=fun z : A => Z z.val)
    (l:=m) den (fun x z e => (fit _ _ e).2.1)
  let a := p.1.val
  let b := p.2.val
  let s := fun x => l x b
  let t := fun z => l a b / l a z
  refine ⟨s,t,fun x _ => nz _ _,fun z _ => div_ne_zero (nz _ _) (nz _ _),?_⟩
  rw [Fintype.card_prod,Fintype.card_coe,← sq] at sz
  apply sz.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun q : ↥A × ↥A => (q.1.val,q.2.val))
  · intro q hq
    obtain ⟨_,_,_,_,e,eq⟩ := mem_filter.mp hq
    obtain ⟨ne,_,y,hy,rep⟩ := fit q.1.val q.2.val e
    refine mem_filter.mpr ⟨mem_product.mpr ⟨q.1.2,q.2.2⟩,ne,y,hy,?_⟩
    change l a b*l q.1.val q.2.val=l a q.2.val*l q.1.val b at eq
    have same : t q.2.val*l q.1.val q.2.val=s q.1.val := by
      unfold t s
      rw [div_mul_eq_mul_div,eq,mul_comm, mul_div_cancel_right₀ _ (nz _ _)]
    change s q.1.val • (q.1.val-y)=t q.2.val • (q.2.val-y)
    rw [rep,← mul_smul,same]
  intro q _ w _ e
  exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)

-- Uses the agreement bound from the prerequisite in Layers.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L3853
theorem sparse_coupled (k C : ℕ) (hk : 0 < k) (_hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Finset P) (T : Finset (P × P)), A.card ≤ n →
      Capped A k → T ⊆ A ×ˢ A → ∀ Y Z : P → Frame ℝ,
      (∀ x z, (x,z) ∈ T → x ≠ z ∧ ∃ l, coupled (Y x) (Z z) l ∧
        ∃ b ∈ A, z-b=l • (x-b)) → C*T.card < n^2 := by
  obtain ⟨h,hp,g⟩ := grid_bound
  obtain ⟨N,small⟩ := Spatial.agreement_sparse k (C*gridCost C h+1) hk (Nat.succ_pos _)
  refine ⟨N+1,?_⟩
  intro n hn A T le cap sub Y Z moves
  by_contra! d
  have size : T.card ≤ A.card^2 := (card_le_card sub).trans (by rw [card_product,sq])
  have ne : A.Nonempty := by
    by_contra e
    simp [not_nonempty_iff_eq_empty.mp e] at size
    rw [size,card_empty,mul_zero] at d
    exact (pow_pos (show 0 < n by omega) 2).not_ge d
  have some (x z : P) : ∃ l : ℝ, l ≠ 0 ∧ ((x,z) ∈ T → coupled (Y x) (Z z) l ∧
      ∃ b ∈ A, z-b=l • (x-b)) := by
    by_cases hz : (x,z) ∈ T
    · obtain ⟨v,a,b⟩ := (moves _ _ hz).2
      exact ⟨_,a.2.2.2.1,fun _ => ⟨a,b⟩⟩
    exact ⟨1,one_ne_zero,fun h => (hz h).elim⟩
  choose l nz hits using some
  obtain ⟨s,t,ns,nt,e⟩ := fit_dense h hp g ne sub ((Nat.pow_le_pow_left le 2).trans d)
    Y Z l nz (fun x z h => ⟨(moves _ _ h).1,hits x z h⟩)
  apply (small n (by omega) A le cap s t ns nt).not_ge
  apply d.trans
  apply (Nat.mul_le_mul_left C (size.trans e)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end GreenPivot
end

/- # Infinitesimal displacements with all pivots fixed -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {I : Type}

def joins (S : Finset (I × I)) (p : I × I → P) (x : I → P) :=
  ∀ e ∈ S, wedge (x e.1-p e) (x e.2-p e)=0

def motion (S : Finset (I × I)) (p : I × I → P) (x u : I → P) :=
  ∀ e ∈ S, wedge (x e.1-p e) (u e.2)=wedge (x e.2-p e) (u e.1)

def blocked (S : Finset (I × I)) (p : I × I → P) (i : I) (x : I → P) :=
  joins S p x ∧ ∃ v : P, ∀ u : I → P, u i=v → ¬ motion S p x u

open Filter

-- The generic-point argument adapts the method of Motion.exceptional_curve.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L3971-L4212
lemma differentiate {b x y : Pt Limit} (h : wedge (x-b) (y-b)=0)
    (D : Derivation (↥coeffField) Limit Limit) (a : D b.1=0) (c : D b.2=0) :
    wedge (x-b) (D y.1,D y.2)=wedge (y-b) (D x.1,D x.2) := by
  have eq := congrArg D h
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,map_sub,Derivation.leibniz,smul_eq_mul,
    map_zero,a,c,sub_zero] at eq ⊢
  linear_combination eq

lemma frozen_generic (S : Finset (I × I)) (i : I) (p : ℕ → I × I → P)
    (x : Tests → I → P) (h : ∀ s, blocked S (p (cost s)) i (x s))
    (g : AlgebraicIndependent (↥coeffField) (fun j => sample fun s => atPt (x s i) j)) :
    False := by
  choose v hv using fun s => (h s).2
  obtain ⟨D,speed⟩ := Web.assign g (fun j => sample fun s => atPt (v s) j)
  have reps (a : Limit) : ∃ f : Tests → ℝ, a=sample f :=
    Germ.inductionOn a (fun f => ⟨f,rfl⟩)
  choose rep eq using reps
  let X := Motion.sampled x
  let u : Tests → I → P := fun s j => (rep (D (X j).1) s,rep (D (X j).2) s)
  have eu (j : I) : Motion.sampled u j = (D (X j).1,D (X j).2) :=
    Prod.ext (eq _).symm (eq _).symm
  have ev : ∀ᶠ s in along, u s i=v s := by
    have e : Motion.sampled u i=(sample (fun s => (v s).1),sample (fun s => (v s).2)) :=
      (eu i).trans (Prod.ext (speed 0) (speed 1))
    have ea : ∀ᶠ s in along, (u s i).1=(v s).1 := Germ.coe_eq.mp (congrArg Prod.fst e)
    have eb : ∀ᶠ s in along, (u s i).2=(v s).2 := Germ.coe_eq.mp (congrArg Prod.snd e)
    filter_upwards [ea,eb] with s a b
    exact Prod.ext a b
  have mv : ∀ᶠ s in along, motion S (p (cost s)) (x s) (u s) := by
    unfold motion
    refine (eventually_all_finset S).mpr fun e he => ?_
    let b := Motion.sampled (p ∘ cost) e
    have j : wedge (X e.1-b) (X e.2-b)=0 := by
      exact (Germ.coe_eq (f:=fun s => wedge (x s e.1-p (cost s) e)
        (x s e.2-p (cost s) e)) (g:=fun _ => 0)).mpr
          (Eventually.of_forall fun s => (h s).1 e he)
    have a : D b.1=0 := D.map_algebraMap (param fun n => (p n e).1)
    have c : D b.2=0 := D.map_algebraMap (param fun n => (p n e).2)
    have w := differentiate j D a c
    rw [← eu,← eu] at w
    exact Germ.coe_eq.mp w
  obtain ⟨s,a,b⟩ := (ev.and mv).exists
  exact hv _ _ a b

theorem frozen_curve (S : Finset (I × I)) (i : I) :
    ∃ d : ℕ, ∀ p : I × I → P, ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ x, blocked S p i x → value F (x i)=0 := by
  by_contra! no
  choose p h using no
  obtain ⟨x,hx,g⟩ := generic (fun n => {x | blocked S (p n) i x})
    (fun x => atPt (x i)) h
  exact frozen_generic S i p x hx g

end GreenFreeze
end

/- # Choosing one pair of motions independent at all the needed slots -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {I : Type} {S : Finset (I × I)} {p : I × I → P} {x : I → P}

def velocities (S : Finset (I × I)) (p : I × I → P) (x : I → P) : Subspace ℝ (I → P) where
  carrier := {u | motion S p x u}
  zero_mem' := by intro e _;simp [wedge]
  add_mem' := by
    intro u v a b e h
    have d := a _ h
    have g := b _ h
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,wedge] at d g ⊢
    linear_combination d+g
  smul_mem' := by
    intro t u a e h
    simp only [Pi.smul_apply,wedge_smul',a _ h]

lemma simultaneous {V : Subspace ℝ (I → P)} (R : Finset I) (f : I → P →ₗ[ℝ] ℝ)
    (h : ∀ i ∈ R, ∃ u ∈ V, f i (u i) ≠ 0) : ∃ u ∈ V, ∀ i ∈ R, f i (u i) ≠ 0 := by
  let g (i : I) := (f i).comp ((LinearMap.proj i).comp V.subtype)
  let W := R.image fun i => LinearMap.ker (g i)
  have miss : ⊤ ∉ W := by
    intro e
    obtain ⟨i,hi,top⟩ := mem_image.mp e
    obtain ⟨u,hu,off⟩ := h i hi
    have a : (⟨u,hu⟩ : V) ∈ LinearMap.ker (g i) := by rw [top];trivial
    exact off (LinearMap.mem_ker.mp a)
  by_contra! no
  apply Subspace.biUnion_ne_univ_of_top_notMem miss
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨i,hi,e⟩ := no _ u.2
  exact Set.mem_biUnion (mem_image_of_mem _ hi) (LinearMap.mem_ker.mpr e)

def area (u : P) : P →ₗ[ℝ] ℝ where
  toFun v := wedge u v
  map_add' a b := by simp [wedge];ring
  map_smul' t v := by rw [wedge_smul'];rfl

theorem two_motions {R : Finset I} (h : joins S p x)
    (free : ∀ i ∈ R, ¬ blocked S p i x) :
    ∃ u v, motion S p x u ∧ motion S p x v ∧ ∀ i ∈ R, wedge (u i) (v i) ≠ 0 := by
  let V := velocities S p x
  have full (i : I) (hi : i ∈ R) (a : P) : ∃ u ∈ V, u i=a := by
    by_contra! off
    exact free _ hi ⟨h,a,fun u e hu => off u hu e⟩
  let fst := LinearMap.fst ℝ ℝ ℝ
  obtain ⟨u,hu,e⟩ := simultaneous (V:=V) R (fun _ => fst) (by
    intro i hi
    obtain ⟨u,a,b⟩ := full _ hi (1,0)
    exact ⟨_,a,by rw [b];exact one_ne_zero⟩)
  obtain ⟨v,hv,off⟩ := simultaneous (V:=V) R (fun i => area (u i)) (by
    intro i hi
    obtain ⟨v,a,b⟩ := full _ hi (0,1)
    refine ⟨_,a,?_⟩
    rw [b]
    change wedge (u i) ((0,1) : P) ≠ 0
    simpa [wedge] using (show (u i).1 ≠ 0 from e i hi))
  exact ⟨u,v,hu,hv,off⟩


end GreenFreeze
end

/- # Few collinear pairs allow two independent endpoint velocities -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A : Finset P} {k C n : ℕ} {L : Latin} {T : Finset Triple}

lemma velocity_eq {x y z a b : P} {l : ℝ} (e : z-y=l • (x-y))
    (h : wedge (x-y) b=wedge (z-y) a) : wedge (z-x) b=l*wedge (z-x) a := by
  rw [e,wedge_smul] at h
  have q : z-x=(l-1) • (x-y) := by
    rw [sub_smul,one_smul,← e]
    abel
  rw [q,wedge_smul,wedge_smul,h]
  ring

def swings (u : P → P) (t : Triple) :=
  wedge (t.1-t.2.1) (u t.2.2)=wedge (t.2.2-t.2.1) (u t.1)

def framed (u v : P → P) (x : P) : GreenPivot.Frame ℝ := ⟨x,u x,v x⟩

lemma to_frame (o : Planar A k L) {x y z : P} (t : (x,y,z) ∈ L.T)
    {u v : P → P} (a : swings u (x,y,z)) (b : swings v (x,y,z))
    (nx : wedge (u x) (v x) ≠ 0) (nz : wedge (u z) (v z) ≠ 0) :
    x ≠ z ∧ ∃ l : ℝ, GreenPivot.coupled (framed u v x) (framed u v z) l ∧
      z-y=l • (x-y) := by
  have ne : x ≠ z := (o.valid _ t).1.ne (show (0:Fin 3) ≠ 2 by decide)
  obtain ⟨l,e⟩ := of_line (x:=x) (z:=z) (b:=y) (o.col _ t)
  have f : z-y=l • (x-y) := by rw [e,GreenBlocks.ray,add_sub_cancel_left]
  have n : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at f
    exact (fan_data o t).2.2.2.2.1 (sub_eq_zero.mp f)
  exact ⟨ne,l,⟨nx,nz,ne.symm,n,velocity_eq f a,velocity_eq f b⟩,f⟩

def supported (T : Finset Triple) (B : Finset P) :=
  ∀ t ∈ T, t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B

def mobile (T : Finset Triple) :=
  ∃ u v : P → P, ∀ t ∈ T, swings u t ∧ swings v t ∧
    wedge (u t.1) (v t.1) ≠ 0 ∧ wedge (u t.2.2) (v t.2.2) ≠ 0

def tipsOf (t : Triple) : P × P := (t.1,t.2.2)

lemma tips_inj (sub : T ⊆ L.T) : Set.InjOn tipsOf (↑T : Set Triple) :=
  fun _ a _ b e => xz_inj sub a b (Prod.mk.inj e).1 (Prod.mk.inj e).2

theorem mobile_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {A B : Finset P} {L : Latin} {T : Finset Triple},
      Planar A k L → T ⊆ L.T → B ⊆ A → B.card ≤ n → supported T B →
      mobile T → C*T.card < n^2 := by
  obtain ⟨N,h⟩ := GreenPivot.sparse_coupled k C hk hc
  refine ⟨N,?_⟩
  rintro n hn A B L T o sub bs sz sup ⟨u,v,e⟩
  have cap : Capped B k := fun S s => capped_of_green o.cap S (s.trans bs)
  have mem : T.image tipsOf ⊆ B ×ˢ B := by
    intro w hw
    obtain ⟨t,tv,rfl⟩ := mem_image.mp hw
    obtain ⟨a,_,b⟩ := sup _ tv
    exact mem_product.mpr ⟨a,b⟩
  rw [← card_image_of_injOn (tips_inj sub)]
  apply h n hn B _ sz cap mem (framed u v) (framed u v)
  intro x z hx
  obtain ⟨⟨a,b,c⟩,hv,eq⟩ := mem_image.mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨i,j,p,q⟩ := e _ hv
  obtain ⟨ne,l,d,f⟩ := to_frame o (sub hv) i j p q
  exact ⟨ne,l,d,b,(sup _ hv).2.1,f⟩


end GreenFreeze
end

/- # One exceptional curve for every pattern with the same finite set of pivots -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

open MvPolynomial

/-- All shapes with m slots and at most m distinct fixed pivots. -/
abbrev Shape (m : ℕ) := Finset (Fin m × Fin m) × ((Fin m × Fin m) → Fin m) × Fin m

theorem uniform_curve (m : ℕ) : ∃ d : ℕ, ∀ p : Fin m → P,
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ (S : Finset (Fin m × Fin m)) (b : (Fin m × Fin m) → Fin m) (i : Fin m)
      (x : Fin m → P), blocked S (p ∘ b) i x → value F (x i)=0 := by
  choose D get using (fun a : Shape m => frozen_curve a.1 a.2.2)
  refine ⟨∑ a, D a,?_⟩
  intro p
  choose f nz deg kill using fun a : Shape m => get a (p ∘ a.2.1)
  refine ⟨∏ a, f a,prod_ne_zero_iff.mpr (fun a _ => nz a),
    (totalDegree_finsetProd _ _).trans (sum_le_sum (fun a _ => deg a)),?_⟩
  intro S b i x h
  unfold value
  rw [map_prod]
  exact prod_eq_zero (mem_univ (S,b,i)) (kill (S,b,i) x h)

variable {m : ℕ} {S : Finset P}

lemma names (hm : 0 < m) (h : S.card ≤ m) :
    ∃ (i : P → Fin m) (x : Fin m → P), ∀ z ∈ S, x (i z)=z := by
  obtain ⟨e⟩ : Nonempty (↥S ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let i (z : P) := if a : z ∈ S then e ⟨z,a⟩ else ⟨0,hm⟩
  have inj : Set.InjOn i (↑S : Set P) := by
    intro z hz w hw h
    simpa [i,show z ∈ S from hz,show w ∈ S from hw] using h
  exact ⟨i,Function.invFunOn i S,fun _ h => inj.leftInvOn_invFunOn h⟩

def namedEdge (i : P → Fin m) (t : Triple) := (i t.1,i t.2.2)

lemma name_pivots {T : Finset Triple} {B : Finset P} {L : Latin} (hm : 0 < m)
    (sub : T ⊆ L.T) (sup : supported T B)
    {i : P → Fin m} {x : Fin m → P} (recover : ∀ z ∈ B, x (i z)=z)
    {p : Fin m → P} (fixed : ∀ t ∈ T, ∃ j, p j=t.2.1) :
    ∃ b : Fin m × Fin m → Fin m, ∀ t ∈ T, p (b (namedEdge i t))=t.2.1 := by
  have unique : Set.InjOn (namedEdge i) (↑T : Set Triple) := by
    intro t ht r hr e
    obtain ⟨a,c⟩ := Prod.mk.inj e
    apply xz_inj sub ht hr
    · exact (recover _ (sup _ ht).1).symm.trans ((congrArg x a).trans (recover _ (sup _ hr).1))
    · exact (recover _ (sup _ ht).2.2).symm.trans
        ((congrArg x c).trans (recover _ (sup _ hr).2.2))
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  choose! j e using fixed
  refine ⟨j ∘ Function.invFunOn (namedEdge i) T,?_⟩
  intro t ht
  rw [Function.comp_apply,unique.leftInvOn_invFunOn ht,e _ ht]

end GreenFreeze
end

/- # An exceptional curve controls every small supported configuration -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A B W : Finset P} {k C n : ℕ} {L : Latin} {T : Finset Triple}

def tipsOff (F : Curve) (T : Finset Triple) :=
  ∀ t ∈ T, value F t.1 ≠ 0 ∧ value F t.2.2 ≠ 0

def exceptional (n : ℕ) (p : Fin n → P) (F : Curve) :=
  ∀ (S : Finset (Fin n × Fin n)) (b : Fin n × Fin n → Fin n) (i : Fin n) (x : Fin n → P),
    blocked S (p ∘ b) i x → value F (x i)=0

lemma mobile_outside (o : Planar A k L) (sub : T ⊆ L.T)
    (hn : 0 < n) (nw : W.card ≤ n) (sup : supported T W)
    {p : Fin n → P} {F : Curve} (test : exceptional n p F)
    (fixed : ∀ t ∈ T, ∃ j, p j=t.2.1) (off : tipsOff F T) : mobile T := by
  obtain ⟨i,x,recov⟩ := names hn nw
  obtain ⟨b,hb⟩ := name_pivots hn sub sup recov fixed
  let S := T.image (namedEdge i)
  let q := p ∘ b
  have data (t : Triple) (ht : t ∈ T) :
      x (i t.1)=t.1 ∧ x (i t.2.2)=t.2.2 ∧ q (namedEdge i t)=t.2.1 :=
    ⟨recov _ (sup _ ht).1,recov _ (sup _ ht).2.2,hb _ ht⟩
  have on : joins S q x := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    obtain ⟨a,c,g⟩ := data _ ht
    change wedge (x (i t.1)-q (namedEdge i t)) (x (i t.2.2)-q (namedEdge i t))=0
    rw [a,c,g]
    exact valid_lines o (sub ht)
  let R := univ.filter fun j => value F (x j) ≠ 0
  have free : ∀ j ∈ R, ¬ blocked S q j x :=
    fun j hj e => (mem_filter.mp hj).2 (test S b j x e)
  obtain ⟨u,v,mu,mv,w⟩ := two_motions on free
  refine ⟨u ∘ i,v ∘ i,?_⟩
  intro t ht
  obtain ⟨a,c,g⟩ := data _ ht
  have live (r : Fin n → P) (mr : motion S q x r) : swings (r ∘ i) t := by
    have e := mr (namedEdge i t) (mem_image_of_mem _ ht)
    rw [g] at e
    simpa only [namedEdge,a,c,swings,Function.comp_apply] using e
  exact ⟨live _ mu,live _ mv,
    w (i t.1) (mem_filter.mpr ⟨mem_univ _,by rw [a];exact (off t ht).1⟩),
    w (i t.2.2) (mem_filter.mpr ⟨mem_univ _,by rw [c];exact (off t ht).2⟩)⟩

/-- Fix at most n pivots. A single curve of degree bounded only in n
meets an endpoint of every sufficiently dense configuration on at most
n marks with pivots among those fixed. -/
theorem local_barrier (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ d : ℕ, ∀ B : Finset P, B.card ≤ n →
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ {A W : Finset P} {L : Latin} {T : Finset Triple},
          Planar A k L → T ⊆ L.T → W ⊆ A → W.card ≤ n → supported T W →
          (∀ t ∈ T, t.2.1 ∈ B) → tipsOff F T → C*T.card < n^2 := by
  obtain ⟨N,h⟩ := mobile_sparse k C hk hc
  refine ⟨N+1,?_⟩
  intro n big
  obtain ⟨d,test⟩ := uniform_curve n
  refine ⟨d,?_⟩
  intro B size
  have pos : 0 < n := by omega
  obtain ⟨j,p,eq⟩ := names pos size
  obtain ⟨F,nf,df,ex⟩ := test p
  refine ⟨F,nf,df,?_⟩
  intro A W L T o sub ws nw sup piv off
  apply h n (by omega) o sub ws nw sup
  exact mobile_outside o sub pos nw sup ex (fun t ht => ⟨_,eq _ (piv _ ht)⟩) off


end GreenFreeze
end

/- # Angular order between two pivots in a common block -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A M : Finset P} {k m J : ℕ} {U : Partition A m} {L : Latin}
  {j : ℕ} {x w b p z : P}

def joinCut (x z : P) (h : x ≠ z) : Cut :=
  ⟨x.2-z.2,z.1-x.1,wedge x z,by
    by_contra! e
    exact h (Prod.ext (sub_eq_zero.mp e.2).symm (sub_eq_zero.mp e.1))⟩

lemma side_join (x z y : P) (h : x ≠ z) : side (joinCut x z h) y=wedge (x-y) (z-y) := by
  simp only [side,joinCut,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

def tags (M : Finset P) (U : Partition A m) (x w : P) :=
  (crosses M U (vertical x) ∪ crosses M U (vertical w)) ∪
    (if h : x ≠ w then crosses M U (joinCut x w h) else ∅)

lemma tags_card (g : regularBlocks M U J) (x w : P) : (tags M U x w).card ≤ 3*J := by
  unfold tags
  apply (card_union_le ..).trans
  rw [show 3*J=J+J+J by omega]
  apply Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (g.2 _) (g.2 _)))
  split
  · exact g.2 _
  simp

lemma signs_agree (a : b ∈ part M U.group j) (c : p ∈ part M U.group j)
    (u : Cut) (h : j ∉ crosses M U u) : 0 < side u b*side u p := by
  obtain ⟨hb,r⟩ := mem_filter.mp a
  obtain ⟨hp,s⟩ := mem_filter.mp c
  have one (x : P) (hx : x ∈ M) (e : U.group x=j) : side u x ≠ 0 := by
    intro z
    exact h (e ▸ cross_of _ U _ hx hx rfl z.le z.ge)
  rcases lt_or_gt_of_ne (one _ hb r) with l|l <;>
    rcases lt_or_gt_of_ne (one _ hp s) with t|t
  · exact mul_pos_of_neg_of_neg l t
  · exact (h (r ▸ cross_of _ U _ hb hp (s.trans r.symm) l.le t.le)).elim
  · exact (h (s ▸ cross_of _ U _ hp hb (r.trans s.symm) t.le l.le)).elim
  exact mul_pos l t

lemma difference {x w p : P} (a : p.1-x.1 ≠ 0) (b : p.1-w.1 ≠ 0) :
    slope p w-slope p x=wedge (x-p) (w-p)/((p.1-x.1)*(p.1-w.1)) := by
  have u := sub_ne_zero.mpr (sub_ne_zero.mp a).symm
  have v := sub_ne_zero.mpr (sub_ne_zero.mp b).symm
  unfold GreenBlocks.slope wedge
  simp only [Prod.fst_sub,Prod.snd_sub]
  rw [show (p.1-x.1)*(p.1-w.1)=(x.1-p.1)*(w.1-p.1) by ring]
  field_simp

lemma order_preserved (a : b ∈ part M U.group j) (c : p ∈ part M U.group j)
    (ne : x ≠ w) (h : j ∉ tags M U x w) :
    0 < (slope b w-slope b x)*(slope p w-slope p x) := by
  rw [tags,dif_pos ne] at h
  simp only [mem_union,not_or] at h
  have xh := signs_agree a c _ h.1.1
  have wh := signs_agree a c _ h.1.2
  have yh := signs_agree a c _ h.2
  rw [side_vert,side_vert] at xh wh
  rw [side_join,side_join] at yh
  rw [difference (left_ne_zero_of_mul xh.ne') (left_ne_zero_of_mul wh.ne'),
    difference (right_ne_zero_of_mul xh.ne') (right_ne_zero_of_mul wh.ne'),div_mul_div_comm]
  apply div_pos yh
  rw [mul_mul_mul_comm]
  exact mul_pos xh wh

lemma link_tag (a : p ∈ part M U.group j) (ne : x ≠ z)
    (h : wedge (x-p) (z-p)=0) : j ∈ tags M U x z := by
  rw [tags,dif_pos ne]
  obtain ⟨hp,e⟩ := mem_filter.mp a
  have r := (side_join x z p ne).trans h
  exact mem_union_right _ (e ▸ cross_of _ U _ hp hp rfl r.le r.ge)

end GreenFreeze
end

/- # A rank distance bound by crossed cuts -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A M : Finset P} {k m J : ℕ} {U : Partition A m}
  {j : ℕ} {x w b p z : P}

def neighbors (M : Finset P) (U : Partition A m) (j : ℕ) (x : P) :=
  A.filter fun w => j ∈ tags M U x w

def place (A : Finset P) (b x : P) := (A.filter fun w => slope b w < slope b x).card

lemma no_vert (c : p ∈ part M U.group j) (h : j ∉ tags M U x w) :
    p.1-x.1 ≠ 0 := by
  intro e
  apply h
  obtain ⟨a,t⟩ := mem_filter.mp c
  have v := (side_vert x p).trans e
  exact mem_union_left _ (mem_union_left _ (t ▸ cross_of _ U _ a a rfl v.le v.ge))

lemma middle (a : b ∈ part M U.group j) (c : p ∈ part M U.group j)
    (ne : x ≠ z) (on : wedge (x-p) (z-p)=0)
    (lo : slope b x ≤ slope b w) (hi : slope b w ≤ slope b z) :
    j ∈ tags M U x w ∨ j ∈ tags M U z w := by
  by_contra! h
  have xw : x ≠ w := by
    rintro rfl
    exact h.2 (link_tag c ne.symm (by rw [wedge_swap,on,neg_zero]))
  have zw : z ≠ w := by
    rintro rfl
    exact h.1 (link_tag c ne on)
  have f : slope p z=slope p x := sub_eq_zero.mp
    ((difference (no_vert c h.1) (no_vert c h.2)).trans (by rw [on,zero_div]))
  have u := order_preserved a c xw h.1
  have v := order_preserved a c zw h.2
  rw [f] at v
  exact (neg_of_mul_pos_right v (sub_nonpos.mpr hi)).not_ge
    (pos_of_mul_pos_right u (sub_nonneg.mpr lo)).le

lemma spread (a : b ∈ part M U.group j) (c : p ∈ part M U.group j)
    (ne : x ≠ z) (on : wedge (x-p) (z-p)=0) :
    place A b z ≤ place A b x+(neighbors M U j x).card+(neighbors M U j z).card := by
  let X := A.filter fun w => slope b w < slope b x
  have sub : A.filter (fun w => slope b w < slope b z) ⊆
      X ∪ neighbors M U j x ∪ neighbors M U j z := by
    intro w hw
    obtain ⟨m,h⟩ := mem_filter.mp hw
    by_cases q : slope b w < slope b x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,q⟩))
    rcases middle a c ne on (le_of_not_gt q) h.le with r|r
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,r⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨m,r⟩)
  exact (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

lemma place_lt (hx : x ∈ A) (lt : slope b x < slope b z) : place A b x < place A b z := by
  apply card_lt_card
  constructor
  · intro w hw
    obtain ⟨a,c⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨a,c.trans lt⟩
  intro sub
  exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hx,lt⟩))).2

lemma slope_fiber (cap : Capped A k) (b : P) (r : ℝ) :
    (A.filter fun x => slope b x=r).card ≤ 2*k := by
  let Y := A.filter fun x => side (vertical b) x=0
  let Z := A.filter fun x => side (incline b r) x=0
  have sub : A.filter (fun x => slope b x=r) ⊆ Y ∪ Z := by
    intro x hx
    obtain ⟨a,e⟩ := mem_filter.mp hx
    by_cases f : x.1-b.1=0
    · exact mem_union_left _ (mem_filter.mpr ⟨a,(side_vert _ _).trans f⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,by
      rw [side_incline,← e]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ f).symm⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (cut_zero cap Subset.rfl _) (cut_zero cap Subset.rfl _)))

lemma place_fiber (cap : Capped A k) (b : P) (r : ℕ) :
    (part A (place A b) r).card ≤ 2*k := by
  let S := part A (place A b) r
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨a,e⟩ := mem_filter.mp hx
    apply le_trans _ (slope_fiber cap b (slope b x))
    apply card_le_card
    intro z hz
    obtain ⟨c,f⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨c,?_⟩
    exact le_antisymm (le_of_not_gt fun h => (place_lt a h).ne (e.trans f.symm))
      (le_of_not_gt fun h => (place_lt c h).ne (f.trans e.symm))
  change S.card ≤ 2*k
  simp [not_nonempty_iff_eq_empty.mp ne]

end GreenFreeze
end

/- # Charging large angular displacements to individual cuts -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A M X : Finset P} {k m J q : ℕ} {U : Partition A m} {L : Latin} {T : Finset Triple}

def crowded (M : Finset P) (U : Partition A m) (q j : ℕ) :=
  A.filter fun x => q*m < (neighbors M U j x).card

lemma neighbor_sum (h : regularBlocks M U J) (H : Finset ℕ) (x : P) :
    (∑ j ∈ H, (neighbors M U j x).card) ≤ A.card * (3*J) := by
  have eq : (∑ j ∈ H, (neighbors M U j x).card) =
      ∑ w ∈ A, (H.filter fun j => j ∈ tags M U x w).card := by
    simp only [neighbors,card_filter]
    exact sum_comm
  rw [eq]
  apply sum_le_card_nsmul
  intro w _
  exact (card_le_card (fun i hi => (mem_filter.mp hi).2)).trans (tags_card h x w)

lemma crowded_sum (h : regularBlocks M U J) (H : Finset ℕ) (q : ℕ) :
    q*m*(∑ j ∈ H, (crowded M U q j).card) ≤ 3*J*A.card^2 := by
  have cut (j : ℕ) : q*m*(crowded M U q j).card ≤
      ∑ x ∈ A, (neighbors M U j x).card := by
    calc
      _ = ∑ _ ∈ crowded M U q j, q*m := by simp [mul_comm]
      _ ≤ ∑ x ∈ crowded M U q j, (neighbors M U j x).card :=
        sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  rw [mul_sum]
  apply (sum_le_sum (s:=H) (fun j _ => cut j)).trans
  rw [sum_comm]
  apply le_trans _ (show A.card*(A.card*(3*J)) ≤ 3*J*A.card^2 by ring_nf;exact le_rfl)
  exact sum_le_card_nsmul _ _ _ (fun x _ => neighbor_sum h H x)

def pivotKey (U : Partition A m) (t : Triple) := U.group t.2.1

def short (M : Finset P) (U : Partition A m) (T : Finset Triple) (q j : ℕ) :=
  (part T (pivotKey U) j).filter fun t =>
    t.1 ∉ crowded M U q j ∧ t.2.2 ∉ crowded M U q j

lemma bound_first (sub : T ⊆ L.T) (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A)
    (U : Partition A m) (X : Finset P) (j : ℕ) :
    ((part T (pivotKey U) j).filter fun t => t.1 ∈ X).card ≤ X.card*m := by
  apply part_le (f:=Prod.fst) (fun _ h => (mem_filter.mp h).2)
  intro x _
  apply le_trans _ (U.bound j)
  apply card_le_card_of_injOn (fun t : Triple => t.2.1)
  · intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1
    exact mem_filter.mpr ⟨ms (piv _ a),b⟩
  intro t ht u hu e
  obtain ⟨t',a⟩ := mem_filter.mp ht
  obtain ⟨u',b⟩ := mem_filter.mp hu
  have g : (t.1,t.2.1,t.2.2) ∈ L.T := sub (mem_filter.mp (mem_filter.mp t').1).1
  change t.2.1=u.2.1 at e
  rw [a.trans b.symm,e] at g
  exact Prod.ext (a.trans b.symm)
    (Prod.ext e (L.xy _ _ _ _ g (sub (mem_filter.mp (mem_filter.mp u').1).1)))

lemma bound_last (sub : T ⊆ L.T) (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A)
    (U : Partition A m) (X : Finset P) (j : ℕ) :
    ((part T (pivotKey U) j).filter fun t => t.2.2 ∈ X).card ≤ X.card*m := by
  apply part_le (f:=fun t : Triple => t.2.2) (fun _ h => (mem_filter.mp h).2)
  intro x _
  apply le_trans _ (U.bound j)
  apply card_le_card_of_injOn (fun t : Triple => t.2.1)
  · intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1
    exact mem_filter.mpr ⟨ms (piv _ a),b⟩
  intro t ht u hu e
  obtain ⟨t',a⟩ := mem_filter.mp ht
  obtain ⟨u',b⟩ := mem_filter.mp hu
  have g : (t.1,t.2.1,t.2.2) ∈ L.T := sub (mem_filter.mp (mem_filter.mp t').1).1
  change t.2.1=u.2.1 at e
  change t.2.2=x at a
  change u.2.2=x at b
  rw [a.trans b.symm,e] at g
  exact Prod.ext (L.yz _ _ _ _ g (sub (mem_filter.mp (mem_filter.mp u').1).1))
    (Prod.ext e (a.trans b.symm))

end GreenFreeze
end

/- # Finding one pivot block with many short links -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A M X : Finset P} {k m J q C : ℕ} {U : Partition A m} {L : Latin} {T : Finset Triple}

lemma remove_sides (sub : T ⊆ L.T) (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A)
    (U : Partition A m) (X : Finset P) (j : ℕ) :
    (part T (pivotKey U) j).card ≤
    ((part T (pivotKey U) j).filter fun t => t.1 ∉ X ∧ t.2.2 ∉ X).card + 2*m*X.card := by
  let R := part T (pivotKey U) j
  have cover : R ⊆ (R.filter fun t => t.1 ∉ X ∧ t.2.2 ∉ X) ∪
      ((R.filter fun t => t.1 ∈ X) ∪ (R.filter fun t => t.2.2 ∈ X)) := by
    intro t ht
    simp only [mem_union,mem_filter]
    tauto
  apply (card_le_card cover).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply (card_union_le ..).trans
  exact (Nat.add_le_add (bound_first sub piv ms U X j) (bound_last sub piv ms U X j)).trans
    (le_of_eq (by ring))

def stride (C J : ℕ) := 12*C*J+1

lemma short_mass (sub : T ⊆ L.T) (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A)
    (dense : A.card^2 ≤ C*T.card) (h : regularBlocks M U J) :
    A.card^2 ≤ 2*C*∑ j ∈ M.image U.group, (short M U T (stride C J) j).card := by
  let H := M.image U.group
  let q := stride C J
  let d := ∑ j ∈ H, (crowded M U q j).card
  let a := ∑ j ∈ H, (short M U T q j).card
  have cover : T.card ≤ a+2*m*d := by
    have e : T.card=∑ j ∈ H, (part T (pivotKey U) j).card :=
      card_eq_sum_card_fiberwise (s:=T) (t:=H) (f:=pivotKey U)
        (fun _ ht => mem_image_of_mem _ (piv _ ht))
    unfold a d
    rw [e,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => remove_sides sub piv ms U (crowded M U q j) j
  have big : 12*C*J ≤ q := Nat.le_succ _
  have small : q*m*d ≤ 3*J*A.card^2 := crowded_sum h H q
  change A.card^2 ≤ 2*C*a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q by unfold q stride;omega)
  linarith only [Nat.mul_le_mul_left (2*q) dense,Nat.mul_le_mul_left (2*q*C) cover,
    Nat.mul_le_mul_left (4*C) small,Nat.mul_le_mul_right (A.card^2) big]

lemma focus (sub : T ⊆ L.T) (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A)
    (pos : 0 < A.card) (dense : A.card^2 ≤ C*T.card) (h : regularBlocks M U J) :
    ∃ j ∈ M.image U.group,
      m*A.card ≤ 2*C*J*(short M U T (stride C J) j).card := by
  have ne : T.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,mul_zero] at dense
    exact (pow_pos pos _).not_ge dense
  obtain ⟨t,ht⟩ := ne
  let H := M.image U.group
  let S := short M U T (stride C J)
  obtain ⟨j,hj,big⟩ := H.exists_max_image (fun j => (S j).card)
    ⟨_,mem_image_of_mem _ (piv t ht)⟩
  have size : (∑ i ∈ H, (S i).card) ≤ H.card*(S j).card :=
    sum_le_card_nsmul _ _ _ big
  have d := (short_mass sub piv ms dense h).trans (Nat.mul_le_mul_left _ size)
  refine ⟨j,hj,?_⟩
  change m*A.card ≤ 2*C*J*(S j).card
  apply Nat.le_of_mul_le_mul_right _ pos
  have c : m*H.card ≤ J*A.card := h.1
  linarith only [Nat.mul_le_mul_left m d,Nat.mul_le_mul_right (2*C*(S j).card) c]

end GreenFreeze
end

/- # Covering the short links by windows of bounded length -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A M : Finset P} {k m J q C j : ℕ} {U : Partition A m} {L : Latin} {T : Finset Triple}

def index (A : Finset P) (b : P) (m : ℕ) (t : Triple) :=
  min (place A b t.1) (place A b t.2.2) / m

def slice (A : Finset P) (b : P) (m q i : ℕ) :=
  A.filter fun x => place A b x ∈ Ico (i*m) (i*m+(2*q+1)*m)

def boxSize (k q : ℕ) := 1+(2*q+1)*(2*k)

lemma box_pos (k q : ℕ) : 0 < boxSize k q := by unfold boxSize;omega

lemma slice_card (cap : Capped A k) (b : P) (m q i : ℕ) :
    (slice A b m q i).card ≤ (2*q+1)*m*(2*k) := by
  let I := Ico (i*m) (i*m+(2*q+1)*m)
  have size : I.card=(2*q+1)*m := by simp [I]
  rw [← size]
  apply part_le (f:=place A b) (fun x hx => (mem_filter.mp hx).2)
  intro r _
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (place_fiber cap b r)

lemma index_bound (A : Finset P) (b : P) (m : ℕ) (t : Triple) :
    index A b m t ∈ range (A.card/m+1) := by
  have v : place A b t.1 ≤ A.card := card_filter_le ..
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((min_le_left ..).trans v)))

lemma inside {u v : ℕ} (hm : 0 < m) (d : u ≤ v+q*m+q*m) :
    u ∈ Ico (min u v / m*m) (min u v / m*m+(2*q+1)*m) := by
  have e := Nat.div_add_mod (min u v) m
  have r := Nat.mod_lt (min u v) hm
  rw [mul_comm m] at e
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  apply mem_Ico.mpr
  omega

lemma short_in_window (o : Planar A k L) (sub : T ⊆ L.T)
    (piv : ∀ t ∈ T, t.2.1 ∈ M) (hm : 0 < m)
    {b : P} (hb : b ∈ part M U.group j)
    {t : Triple} (ht : t ∈ short M U T q j) :
    let i := index A b m t
    t.1 ∈ slice A b m q i ∧ t.2.1 ∈ part M U.group j ∧ t.2.2 ∈ slice A b m q i := by
  obtain ⟨ht',cx,cz⟩ := mem_filter.mp ht
  obtain ⟨a,e⟩ := mem_filter.mp ht'
  have p : t.2.1 ∈ part M U.group j := mem_filter.mpr ⟨piv _ a,e⟩
  have h := sub a
  obtain ⟨x,_,z⟩ := valid_all o h
  have nx : (neighbors M U j t.1).card ≤ q*m :=
    le_of_not_gt (fun c => cx (mem_filter.mpr ⟨x,c⟩))
  have nz : (neighbors M U j t.2.2).card ≤ q*m :=
    le_of_not_gt (fun c => cz (mem_filter.mpr ⟨z,c⟩))
  have ne : t.1 ≠ t.2.2 := (o.valid _ h).1.ne (show (0:Fin 3) ≠ 2 by decide)
  have col := valid_lines o h
  have sx := spread hb p ne.symm (by rw [wedge_swap,col,neg_zero])
  have sz := spread hb p ne col
  dsimp only [index]
  refine ⟨mem_filter.mpr ⟨x,inside hm (by omega)⟩,p,mem_filter.mpr ⟨z,?_⟩⟩
  rw [min_comm]
  exact inside hm (by omega)

lemma support_window (o : Planar A k L) (sub : T ⊆ L.T)
    (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A) (hm : 0 < m)
    {b : P} (hb : b ∈ part M U.group j)
    {V : Finset Triple} (s : V ⊆ short M U T q j) (i : ℕ) :
    ∃ W ⊆ A, W.card ≤ boxSize k q*m ∧ supported (part V (index A b m) i) W := by
  let B := part M U.group j
  let R := slice A b m q i
  have small : B.card ≤ m :=
    (card_le_card (filter_subset_filter _ ms)).trans (U.bound _)
  have bound : R.card ≤ (2*q+1)*m*(2*k) := slice_card (capped_of_green o.cap) b m q i
  refine ⟨B ∪ R,union_subset ((filter_subset ..).trans ms) (filter_subset ..),?_,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add small bound).trans
      (le_of_eq (by unfold boxSize;ring)))
  intro t ht
  obtain ⟨a,e⟩ := mem_filter.mp ht
  obtain ⟨x,y,z⟩ := short_in_window o sub piv hm hb (s a)
  rw [e] at x z
  exact ⟨mem_union_right _ x,mem_union_left _ y,mem_union_right _ z⟩

end GreenFreeze
end

/- # A pivot block forces many endpoints onto one curve -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks

variable {A M : Finset P} {k m J q C j D : ℕ} {U : Partition A m} {L : Latin} {T : Finset Triple}

def testOn (A : Finset P) (L : Latin) (B : Finset P) (n C : ℕ) (F : Curve) :=
  ∀ {W : Finset P} {V : Finset Triple}, V ⊆ L.T → W ⊆ A → W.card ≤ n → supported V W →
    (∀ t ∈ V, t.2.1 ∈ B) → tipsOff F V → C*V.card < n^2

lemma under_barrier (o : Planar A k L) (sub : T ⊆ L.T)
    (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A) (hm : 0 < m) (le : m ≤ A.card)
    {b : P} (hb : b ∈ part M U.group j)
    {F : Curve} (test : testOn A L (part M U.group j) (boxSize k q*m)
      (4*D*(boxSize k q)^2) F)
    {V : Finset Triple} (s : V ⊆ short M U T q j) (off : tipsOff F V) :
    2*D*V.card ≤ m*A.card := by
  let R := range (A.card/m+1)
  let a := boxSize k q
  have bound (i : ℕ) : 4*D*(part V (index A b m) i).card ≤ m^2 := by
    obtain ⟨W,ws,nw,h⟩ := support_window o sub piv ms hm hb s i
    have vs : part V (index A b m) i ⊆ V := filter_subset ..
    have ps : V ⊆ part T (pivotKey U) j := s.trans (filter_subset ..)
    have st : part V (index A b m) i ⊆ L.T :=
      vs.trans (ps.trans ((filter_subset ..).trans sub))
    have fix (t) (ht : t ∈ part V (index A b m) i) : t.2.1 ∈ part M U.group j := by
      obtain ⟨t',e⟩ := mem_filter.mp (ps (vs ht))
      exact mem_filter.mpr ⟨piv _ t',e⟩
    have z := test st ws nw h fix (fun _ ht => off _ (vs ht))
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (box_pos k q) 2)
    rw [← mul_assoc,mul_comm (boxSize k q^2),← mul_pow]
    exact z.le
  have cost : m*R.card ≤ 2*A.card := by
    unfold R
    rw [card_range,mul_add,mul_one]
    have e := Nat.mul_div_le A.card m
    omega
  have total : 4*D*V.card ≤ R.card*m^2 := by
    have e : V.card=∑ i ∈ R, (part V (index A b m) i).card :=
      card_eq_sum_card_fiberwise (s:=V) (t:=R) (f:=index A b m)
        (fun _ _ => index_bound ..)
    rw [e,mul_sum]
    exact sum_le_card_nsmul _ _ _ (fun i _ => bound i)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*m by omega)
  linarith only [Nat.mul_le_mul_left m total,Nat.mul_le_mul_right (m^2) cost]

def tipsOn (T : Finset Triple) (F : Curve) :=
  T.filter fun t => value F t.1=0 ∨ value F t.2.2=0

lemma many_on_test (o : Planar A k L) (sub : T ⊆ L.T)
    (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A) (hm : 0 < m) (le : m ≤ A.card)
    {b : P} (hb : b ∈ part M U.group j)
    {F : Curve} (test : testOn A L (part M U.group j) (boxSize k q*m)
      (4*D*(boxSize k q)^2) F)
    (many : m*A.card ≤ D*(short M U T q j).card) :
    m*A.card ≤ 2*D*(tipsOn (short M U T q j) F).card := by
  let W := short M U T q j
  let V := W.filter fun t => ¬(value F t.1=0 ∨ value F t.2.2=0)
  have pay : (tipsOn W F).card+V.card=W.card := card_filter_add_card_filter_not ..
  have bound := under_barrier o sub piv ms hm le hb test (V:=V) (filter_subset ..)
    (fun _ h => not_or.mp (mem_filter.mp h).2)
  change m*A.card ≤ D*W.card at many
  change m*A.card ≤ 2*D*(tipsOn W F).card
  linarith only [bound,many,congrArg (2*D*·) pay]

end GreenFreeze
end

/- # A linear set of active ends on an algebraic curve -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks


variable {A M W : Finset P} {k m J q C j D : ℕ} {U : Partition A m} {L : Latin} {T : Finset Triple}

lemma count_ends (sub : T ⊆ L.T) (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A)
    (ends : ∀ t ∈ T, t.1 ∈ W ∧ t.2.2 ∈ W) (U : Partition A m) (q j : ℕ) (F : Curve) :
    (tipsOn (short M U T q j) F).card ≤ 2*m*(W.filter fun x => value F x=0).card := by
  let X := W.filter fun x => value F x=0
  let R := part T (pivotKey U) j
  have cov : tipsOn (short M U T q j) F ⊆
      (R.filter fun t => t.1 ∈ X) ∪ (R.filter fun t => t.2.2 ∈ X) := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    have r : t ∈ R := (mem_filter.mp a).1
    have w := ends _ (mem_filter.mp r).1
    rcases b with b|b
    · exact mem_union_left _ (mem_filter.mpr ⟨r,mem_filter.mpr ⟨w.1,b⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨r,mem_filter.mpr ⟨w.2,b⟩⟩)
  apply (card_le_card cov).trans
  apply (card_union_le ..).trans
  exact (Nat.add_le_add (bound_first sub piv ms U X j) (bound_last sub piv ms U X j)).trans
    (le_of_eq (by unfold X;ring))

theorem pivot_concentration (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ N d : ℕ, ∀ {A M W : Finset P} {L : Latin} {T : Finset Triple},
      N ≤ A.card → Planar A k L → T ⊆ L.T → (∀ t ∈ T, t.2.1 ∈ M) → M ⊆ A →
      (∀ t ∈ T, t.1 ∈ W ∧ t.2.2 ∈ W) → A.card^2 ≤ C*T.card → bounded_crossings A M J →
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        A.card ≤ 4*(2*C*J)*(W.filter fun x => value F x=0).card := by
  let D := 2*C*J
  let q := stride C J
  let a := boxSize k q
  have ap : 0 < a := box_pos k q
  obtain ⟨N,h⟩ := local_barrier k (4*D*a^2) hk (by unfold D;positivity)
  let m := N+1
  have mp : 0 < m := Nat.succ_pos _
  have small : m ≤ a*m := Nat.le_mul_of_pos_left _ ap
  obtain ⟨d,test⟩ := h (a*m) (le_trans (Nat.le_succ _) small)
  refine ⟨m,d,?_⟩
  intro A M W L T big o sub piv ms ends dense bc
  obtain ⟨U,u⟩ := bc m mp big
  obtain ⟨j,hj,many⟩ := focus sub piv ms (mp.trans_le big) dense u
  obtain ⟨b,hb,eq⟩ := mem_image.mp hj
  have sz : (part M U.group j).card ≤ a*m :=
    (card_le_card (filter_subset_filter _ ms)).trans ((U.bound j).trans small)
  obtain ⟨F,nf,df,hF⟩ := test (part M U.group j) sz
  have tb : testOn A L (part M U.group j) (boxSize k q*m) (4*D*(boxSize k q)^2) F :=
    fun sub' ws nw sup fix off => hF o sub' ws nw sup fix off
  have on := many_on_test o sub piv ms mp big (b:=b) (mem_filter.mpr ⟨hb,eq⟩) tb many
  have cnt := count_ends sub piv ms ends U q j F
  refine ⟨F,nf,df,Nat.le_of_mul_le_mul_left ?_ mp⟩
  apply on.trans
  apply (Nat.mul_le_mul_left _ cnt).trans
  unfold D
  exact le_of_eq (by ring)



end GreenFreeze
end

/- # Trimming the two unconstrained roles -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks


variable {A M X : Finset P} {k C : ℕ} {L : Latin} {T : Finset Triple}

def highEnds (A M : Finset P) (C : ℕ) :=
  A.filter fun x => A.card ≤ 4*C*(part (rich A A M) Prod.fst x).card

lemma high_cost (sub : X ⊆ highEnds A M C) :
    X.card*A.card ≤ 4*C*(rich A X M).card := by
  have e : (rich A X M).card=∑ x ∈ X, (part (rich A X M) Prod.fst x).card :=
    card_eq_sum_card_fiberwise (s:=rich A X M) (t:=X) (f:=Prod.fst)
      (fun _ hw => (mem_filter.mp hw).2.1)
  rw [e,mul_sum,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  apply (mem_filter.mp (sub hx)).2.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨pw,g⟩ := mem_filter.mp hw
  obtain ⟨r,_,m⟩ := mem_filter.mp pw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,g.symm ▸ hx,m⟩,g⟩

lemma low_cost (A M : Finset P) (C : ℕ) :
    4*C*(rich A (A \ highEnds A M C) M).card ≤ A.card^2 := by
  let X := A \ highEnds A M C
  have e : (rich A X M).card=∑ x ∈ X, (part (rich A X M) Prod.fst x).card :=
    card_eq_sum_card_fiberwise (s:=rich A X M) (t:=X) (f:=Prod.fst)
      (fun _ hw => (mem_filter.mp hw).2.1)
  rw [e,mul_sum,sq]
  apply le_trans _ (Nat.mul_le_mul_right A.card (card_le_card (show X ⊆ A from sdiff_subset)))
  apply sum_le_card_nsmul
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  have h : ¬ A.card ≤ 4*C*(part (rich A A M) Prod.fst x).card :=
    fun m => hb (mem_filter.mpr ⟨ha,m⟩)
  apply le_trans _ (lt_of_not_ge h).le
  apply Nat.mul_le_mul_left
  apply card_le_card
  apply filter_subset_filter
  intro w hw
  obtain ⟨r,t,m⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨r,(mem_sdiff.mp t).1,m⟩

lemma leg_pivots (o : Planar A k L) {t : Triple} (h : t ∈ L.T) :
    (t.1,t.2.1) ∈ Roles.S A ∧ (t.2.2,t.2.1) ∈ Roles.S A := by
  obtain ⟨u,v,_⟩ := o.valid _ h
  have x : t.1 ∈ A := (v 0).1
  have y : t.2.1 ∈ A := (v 1).1
  have z : t.2.2 ∈ A := (v 2).1
  have a : t.1 ≠ t.2.1 := u.ne (show (0:Fin 3) ≠ 1 by decide)
  have b : t.1 ≠ t.2.2 := u.ne (show (0:Fin 3) ≠ 2 by decide)
  have c : t.2.2 ≠ t.2.1 := u.ne (show (2:Fin 3) ≠ 1 by decide)
  have g : line[ℝ,t.2.2,t.2.1]=lineOf t :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (o.col _ h) (right_mem_affineSpan_pair ..) c
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,a,_,z,b.symm,c,o.col _ h⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨z,y⟩,c,_,x,b,a,
      show t.1 ∈ line[ℝ,t.2.2,t.2.1] by rw [g];exact left_mem_affineSpan_pair ..⟩⟩

lemma ends_cost (o : Planar A k L) (X : Finset P) :
    (L.T.filter fun t => t.1 ∈ X).card ≤ (rich A X L.B).card ∧
    (L.T.filter fun t => t.2.2 ∈ X).card ≤ (rich A X L.B).card := by
  have bp (t : Triple) (ht : t ∈ L.T) : t.2.1 ∈ L.B := (mem_product.mp (mem_product.mp (L.sub ht)).2).1
  constructor
  · apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.1))
    · intro t h
      obtain ⟨ht,x⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(leg_pivots o ht).1,x,bp _ ht⟩
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ m eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact congrArg (fun w => (x,y,w)) (L.xy _ _ _ _ (mem_filter.mp h).1 (mem_filter.mp m).1)
  apply card_le_card_of_injOn (fun t : Triple => (t.2.2,t.2.1))
  · intro t h
    obtain ⟨ht,x⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(leg_pivots o ht).2,x,bp _ ht⟩
  rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ m eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact congrArg (fun w => (w,y,z)) (L.yz _ _ _ _ (mem_filter.mp h).1 (mem_filter.mp m).1)

lemma trim_ends (o : Planar A k L) (dense : A.card^2 ≤ C*L.T.card) :
    ∃ T ⊆ L.T, A.card^2 ≤ (2*C)*T.card ∧
      ∀ t ∈ T, t.1 ∈ highEnds A L.B C ∧ t.2.2 ∈ highEnds A L.B C := by
  let W := highEnds A L.B C
  let X := A \ W
  let T := L.T.filter fun t => t.1 ∈ W ∧ t.2.2 ∈ W
  have cov : L.T ⊆ T ∪ ((L.T.filter fun t => t.1 ∈ X) ∪ (L.T.filter fun t => t.2.2 ∈ X)) := by
    intro t ht
    have x : t.1 ∈ A := ((o.valid _ ht).2.1 0).1
    have z : t.2.2 ∈ A := ((o.valid _ ht).2.1 2).1
    simp only [T,X,mem_union,mem_filter,mem_sdiff]
    tauto
  obtain ⟨a,b⟩ := ends_cost o X
  have s : L.T.card ≤ T.card + ((rich A X L.B).card + (rich A X L.B).card) :=
    (card_le_card cov).trans ((card_union_le ..).trans
      (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add a b)) _))
  refine ⟨T,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have e : 4*C*(rich A X L.B).card ≤ A.card^2 := low_cost ..
  linarith only [dense,Nat.mul_le_mul_left C s,e]


end GreenFreeze
end

/- # One role with bounded crossing number is enough -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks


variable {A M X : Finset P} {k C : ℕ} {L : Latin} {T : Finset Triple}

lemma rich_captured (k J D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A X M : Finset P}, Green69.AtMostOnLine k A →
      bounded_crossings A X J → bounded_crossings A M J →
      A.card^2 ≤ D*(rich A X M).card → captured A c := by
  obtain ⟨c,hc,h⟩ := crossing_cubic k J ((D:ℝ)+1)⁻¹ (by positivity)
  refine ⟨c,hc,?_⟩
  intro A X M cap x y d
  apply h A X M cap x y
  apply (inv_mul_le_iff₀ (by positivity : 0 < (D:ℝ)+1)).mpr
  exact_mod_cast d.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

lemma small_captured {N : ℕ} (a : A.card ≤ N) : captured A ((N:ℝ)+1)⁻¹ := by
  apply small_capture
  rw [inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ)+1),mul_one]
  exact_mod_cast a.trans (Nat.le_succ _)

/-- It suffices to control the support of a single role of the table. -/
theorem one_role (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Finset P} {L : Latin}, Planar A k L →
      A.card^2 ≤ C*L.T.card → bounded_crossings A L.B J → captured A c := by
  obtain ⟨N,d,conc⟩ := pivot_concentration k (2*C) J hk (by positivity) hj
  let R := 4*(2*(2*C)*J)
  let K := max (curveBound k d) J
  obtain ⟨c,hc',h⟩ := rich_captured k K (R*(4*C))
  refine ⟨min c ((N:ℝ)+1)⁻¹,by positivity,?_⟩
  intro A L o dense bc
  by_cases big : N ≤ A.card
  · obtain ⟨T,sub,sz,ends⟩ := trim_ends o dense
    have piv (t : Triple) (ht : t ∈ T) : t.2.1 ∈ L.B :=
      (mem_product.mp (mem_product.mp (L.sub (sub ht))).2).1
    obtain ⟨F,nf,df,num⟩ := conc big o sub piv o.cols ends sz bc
    let X := (highEnds A L.B C).filter fun x => value F x=0
    have w : X ⊆ highEnds A L.B C := filter_subset ..
    have xs : X ⊆ A := w.trans (filter_subset ..)
    have m := curve_partitions (capped_of_green o.cap) xs nf df (fun _ hx => (mem_filter.mp hx).2)
    have p : A.card ≤ R*X.card := num
    have d' : A.card^2 ≤ (R*(4*C))*(rich A X L.B).card := by
      rw [sq,mul_assoc R]
      apply (Nat.mul_le_mul_right A.card p).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left R (high_cost w)
    exact (h o.cap (m.mono Subset.rfl (le_max_left ..))
      (bc.mono Subset.rfl (le_max_right ..)) d').mono (min_le_left ..)
  exact (small_captured (lt_of_not_ge big).le).mono (min_le_right ..)

/-- A positive proportion of rich ordered pairs can be prescribed by
their first endpoint alone. All other marks are uncontrolled. -/
theorem one_crossing (k J : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A X : Finset P), Green69.AtMostOnLine k A →
      bounded_crossings A X J → δ*(A.card:ℝ)^2 ≤ (rich A X A).card →
        ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨D,mass⟩ := density_integer hd
  let t := k+1
  let C := D*27*(t*(t-1))
  obtain ⟨c,hc,h⟩ := one_role t (C+1) (J+1) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨c,hc,?_⟩
  intro A X cap x m
  have cap' : Green69.AtMostOnLine t A := fun S hs a => (cap S hs a).trans (Nat.le_succ _)
  obtain ⟨L,o,xs,_,d⟩ := marked_latin X A cap'
  have dense : A.card^2 ≤ (C+1)*L.T.card := by
    apply (mass _ _ m).trans
    apply (Nat.mul_le_mul_left _ d).trans
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ C))
    unfold C
    exact le_of_eq (by ring)
  apply h (next_planar (next_planar o)) _ (x.mono xs (Nat.le_succ _))
  change A.card^2 ≤ (C+1)*(spin (spin L.T)).card
  rwa [spin_card,spin_card]

theorem one_curve (k d : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A X : Finset P) (F : Curve), Green69.AtMostOnLine k A →
      X ⊆ A → F ≠ 0 → F.totalDegree ≤ d → (∀ x ∈ X, value F x=0) →
      δ*(A.card:ℝ)^2 ≤ (rich A X A).card →
        ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨c,hc,h⟩ := one_crossing k (curveBound k d) δ hd
  refine ⟨c,hc,?_⟩
  intro A X F cap xs nf df z m
  exact h A X cap (curve_partitions (capped_of_green cap) xs nf df z) m

theorem one_cover (k r : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A X : Finset P), Green69.AtMostOnLine k A →
      X ⊆ A → convexCover X r → δ*(A.card:ℝ)^2 ≤ (rich A X A).card →
        ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨c,hc,h⟩ := one_crossing k (r*(4*k+4)) δ hd
  refine ⟨c,hc,?_⟩
  intro A X cap xs x m
  exact h A X cap (x.crossings (capped_of_green cap) xs) m



end GreenFreeze
end

/- # Transporting a bounded crossing condition to a larger ambient set -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks


variable {A W X : Finset P} {D m : ℕ}

def carry (A : Finset P) (U : Partition W m) : Partition A m where
  group x := if x ∈ W then 2*U.group x else 2*position A x+1
  slot := U.slot
  separate x hx y hy e f := by
    by_cases u : x ∈ W <;> by_cases v : y ∈ W <;> simp only [u,v,if_true,if_false] at e
    · exact U.separate x u y v (by omega) f
    · omega
    · omega
    exact position_inj hx hy (by omega)

lemma carry_card (A : Finset P) (s : X ⊆ W) (U : Partition W m) :
    (X.image (carry A U).group).card ≤ (X.image U.group).card := by
  apply le_trans _ (card_image_le (s:=X.image U.group) (f:=fun i => 2*i))
  apply card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨_,mem_image_of_mem _ hx,by simp [carry,s hx]⟩

lemma carry_cross (A : Finset P) (s : X ⊆ W) (U : Partition W m) (u : Cut) :
    (crosses X (carry A U) u).card ≤ (crosses X U u).card := by
  apply le_trans _ (card_image_le (s:=crosses X U u) (f:=fun i => 2*i))
  apply card_le_card
  intro i hi
  obtain ⟨_,⟨x,hx,e,a⟩,⟨z,hz,f,b⟩⟩ := mem_filter.mp hi
  simp only [carry,s hx,s hz,if_true] at e f
  exact mem_image.mpr ⟨_,cross_of X U _ hx hz (by omega) a b,e⟩

lemma enlarge (s : X ⊆ W) (wa : W ⊆ A) (h : bounded_crossings W X D) :
    bounded_crossings A X (D+1) := by
  intro m hm le
  by_cases sm : m ≤ W.card
  · obtain ⟨U,sz,c⟩ := h m hm sm
    refine ⟨carry A U,(Nat.mul_le_mul_left _ (carry_card A s U)).trans
      (sz.trans (Nat.mul_le_mul (Nat.le_succ _) (card_le_card wa))),?_⟩
    exact fun u => (carry_cross A s U u).trans ((c u).trans (Nat.le_succ _))
  let U := consecutive W m hm
  have one : (X.image (carry A U).group).card ≤ 1 := by
    apply (carry_card A s U).trans
    apply le_trans _ (card_singleton (0:ℕ)).le
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have q : position W x ≤ W.card := card_filter_le ..
    exact mem_singleton.mpr (Nat.div_eq_of_lt (q.trans_lt (lt_of_not_ge sm)))
  refine ⟨carry A U,?_,fun u => (card_filter_le ..).trans (one.trans (by omega))⟩
  rw [mul_comm m]
  exact Nat.mul_le_mul (one.trans (by omega)) le


end GreenFreeze
end

/- # Every marked subset in a dense core carries many records -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks


variable {A W X : Finset P} {k C : ℕ} {L : Latin} {T : Finset Triple}

def internalRecords (T : Finset Triple) (W : Finset P) :=
  T.filter fun t => t.1 ∈ W ∧ t.2.1 ∈ W ∧ t.2.2 ∈ W

def incident (T : Finset Triple) (X : Finset P) :=
  T.filter fun t => t.1 ∈ X ∨ t.2.1 ∈ X ∨ t.2.2 ∈ X

def core (A : Finset P) (T : Finset Triple) (C : ℕ) :=
  ∀ X ⊆ A, A.card * X.card ≤ C*(incident T X).card

def trimTable (L : Latin) (W : Finset P) : Latin where
  A := L.A ∩ W
  B := L.B ∩ W
  C := L.C ∩ W
  T := internalRecords L.T W
  sub := by
    intro t ht
    obtain ⟨h,x,y,z⟩ := mem_filter.mp ht
    obtain ⟨a,b,c⟩ := (mem_product.mp (L.sub h)).imp_right mem_product.mp
    exact mem_product.mpr ⟨mem_inter.mpr ⟨a,x⟩,mem_product.mpr
      ⟨mem_inter.mpr ⟨b,y⟩,mem_inter.mpr ⟨c,z⟩⟩⟩
  xy _ _ _ _ a b := L.xy _ _ _ _ (mem_filter.mp a).1 (mem_filter.mp b).1
  xz _ _ _ _ a b := L.xz _ _ _ _ (mem_filter.mp a).1 (mem_filter.mp b).1
  yz _ _ _ _ a b := L.yz _ _ _ _ (mem_filter.mp a).1 (mem_filter.mp b).1

lemma trim_planar (o : Planar A k L) (s : W ⊆ A) :
    Planar W k (trimTable L W) :=
  ⟨fun _ ss h => o.cap _ (ss.trans s) h,inter_subset_right,inter_subset_right,inter_subset_right,
    Disjoint.mono inter_subset_left inter_subset_left o.one,
    Disjoint.mono inter_subset_left inter_subset_left o.two,
    Disjoint.mono inter_subset_left inter_subset_left o.three,fun _ h => o.col _ (mem_filter.mp h).1⟩

lemma all_internalRecords (o : Planar A k L) : internalRecords L.T A = L.T := by
  apply filter_true_of_mem
  intro t ht
  have v := (o.valid _ ht).2.1
  exact ⟨(v 0).1,(v 1).1,(v 2).1⟩

lemma internalRecords_drop (T : Finset Triple) (W X : Finset P) :
    (internalRecords T W).card ≤ (internalRecords T (W \ X)).card+(incident (internalRecords T W) X).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro t ht
  simp only [internalRecords,incident,mem_union,mem_filter,mem_sdiff] at ht ⊢
  tauto

lemma find_core (o : Planar A k L) (d : A.card^2 ≤ C*L.T.card) :
    ∃ W ⊆ A, A.card^2 ≤ (2*C)*(internalRecords L.T W).card ∧ core W (internalRecords L.T W) (2*C) := by
  let score (W : Finset P) := (↑((2*C)*(internalRecords L.T W).card):ℤ)-↑(A.card*W.card)
  obtain ⟨W,hw,mx⟩ := A.powerset.exists_max_image score
    ⟨A,mem_powerset.mpr Subset.rfl⟩
  have ws := mem_powerset.mp hw
  have opt (Y : Finset P) (s : Y ⊆ A) :
      (2*C)*(internalRecords L.T Y).card+A.card*W.card ≤
      (2*C)*(internalRecords L.T W).card+A.card*Y.card := by
    have e := mx Y (mem_powerset.mpr s)
    unfold score at e
    omega
  refine ⟨W,ws,?_,?_⟩
  · have f := opt A Subset.rfl
    rw [all_internalRecords o] at f
    linarith only [f,d,Nat.zero_le (A.card*W.card)]
  intro X xs
  have p := opt (W \ X) (sdiff_subset.trans ws)
  have cost := Nat.mul_le_mul_left (2*C) (internalRecords_drop L.T W X)
  have sz : (W \ X).card+X.card=W.card := card_sdiff_add_card_eq_card xs
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card ws))
  linarith only [p,cost,congrArg (A.card*·) sz]


end GreenFreeze
end

/- # Dense cores with few returns retain many incident rich pairs -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks


variable {A W X : Finset P} {k C D n m : ℕ} {L : Latin} {T U : Finset Triple}

lemma rich_right_le (s : W ⊆ A) (X : Finset P) :
    (rich A X W).card ≤ (rich A X A).card := by
  apply card_le_card
  intro t ht
  obtain ⟨r,x,y⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨r,x,s y⟩

lemma core_pairs (o : Planar A k L) (c : core A L.T C) (xs : X ⊆ A) :
    A.card*X.card ≤ (3*C)*(rich A X A).card := by
  let R := rich A X A
  let U := L.T.filter fun t => t.1 ∈ X
  let V := L.T.filter fun t => t.2.1 ∈ X
  let W := L.T.filter fun t => t.2.2 ∈ X
  obtain ⟨a,b⟩ := ends_cost o X
  have f : U.card ≤ R.card := a.trans (rich_right_le o.cols X)
  have w : W.card ≤ R.card := b.trans (rich_right_le o.cols X)
  have v : V.card ≤ R.card := by
    have e : spin V ⊆ (nextTable L).T.filter (fun t => t.1 ∈ X) := by
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      obtain ⟨g,i⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ g,i⟩
    rw [← spin_card]
    exact (card_le_card e).trans (((ends_cost (next_planar o) X).1).trans (rich_right_le o.out X))
  have cover : incident L.T X ⊆ U ∪ (V ∪ W) := by
    intro t ht
    simp only [incident,U,V,W,mem_union,mem_filter] at ht ⊢
    tauto
  have le : (incident L.T X).card ≤ R.card+(R.card+R.card) :=
    (card_le_card cover).trans ((card_union_le ..).trans
      (Nat.add_le_add f ((card_union_le ..).trans (Nat.add_le_add v w))))
  exact (c _ xs).trans ((Nat.mul_le_mul_left C le).trans (le_of_eq (by unfold R;ring)))

lemma quiet_down (h : quiet T n (C*D)) (s : U ⊆ T) (sz : n^2 ≤ C*m^2) (cp : 0 < C) :
    quiet U m D := by
  intro f g
  apply Nat.le_of_mul_le_mul_left _ cp
  rw [← mul_assoc]
  exact ((h.sub s) _ _).trans sz

lemma reduced_core (o : Planar A k L) (sep : separateLines L) (cp : 0 < C)
    (d : A.card^2 ≤ C*L.T.card) (q : quietAll L.T A.card ((2*C)*D)) :
    ∃ W ⊆ A, ∃ M : Latin, Planar W k M ∧ separateLines M ∧
      A.card^2 ≤ (2*C)*M.T.card ∧ W.card^2 ≤ (2*C)*M.T.card ∧
      core W M.T (2*C) ∧ quietAll M.T W.card D := by
  obtain ⟨W,ws,big,c⟩ := find_core o d
  let M := trimTable L W
  have sub : M.T ⊆ L.T := filter_subset ..
  have p := trim_planar o ws
  have le : M.T.card ≤ W.card^2 := by
    rw [sq,← card_product]
    apply card_le_card_of_injOn tipsOf _ (tips_inj (L:=M) Subset.rfl)
    intro t ht
    have v := (p.valid _ ht).2.1
    exact mem_product.mpr ⟨(v 0).1,(v 2).1⟩
  have z : A.card^2 ≤ (2*C)*W.card^2 := big.trans (Nat.mul_le_mul_left _ le)
  have s : 0 < 2*C := by positivity
  exact ⟨W,ws,M,p,fun _ a _ b => sep (sub a) (sub b),big,
    (Nat.pow_le_pow_left (card_le_card ws) 2).trans big,c,quiet_down q.1 sub z s,
    quiet_down q.2.1 (spin_sub sub) z s,quiet_down q.2.2 (spin_sub (spin_sub sub)) z s⟩


end GreenFreeze
end

/- # A reformulation with no cubic in the assertion -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenFreeze

open GreenBlocks


def crossingCase : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ D : ℕ,
    ∀ (A : Finset P) (L : Latin), Planar A k L → separateLines L →
      A.card^2 ≤ C*L.T.card → core A L.T C → quietAll L.T A.card D →
      ∃ X ⊆ A, A.card ≤ D*X.card ∧ bounded_crossings A X D

lemma more_pairs {A W X : Finset P} (s : W ⊆ A) :
    (rich W X W).card ≤ (rich A X A).card := by
  apply card_le_card
  intro t ht
  obtain ⟨r,x,y⟩ := mem_filter.mp ht
  obtain ⟨p,h,z,m,e⟩ := mem_filter.mp r
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨product_subset_product s s p,h,z,s m,e⟩,x,s y⟩

lemma crossing_implies_quiet (r : crossingCase) : quietCase := by
  intro k C hk
  by_cases cp : 0 < C
  · obtain ⟨D,h⟩ := r k (2*C) hk (by positivity)
    let B := (2*C)*D*(3*(2*C))
    obtain ⟨c,hc,m⟩ := one_crossing k (D+1) ((B:ℝ)+1)⁻¹ (by positivity)
    refine ⟨(2*C)*D,c,hc,?_⟩
    intro A L o sep d q
    obtain ⟨W,ws,M,p,s,big,dense,coreW,quietW⟩ := reduced_core o sep cp d q
    obtain ⟨X,xs,sz,cross⟩ := h W M p s dense coreW quietW
    have le : M.T.card ≤ W.card^2 := by
      rw [sq,← card_product]
      apply card_le_card_of_injOn tipsOf _ (tips_inj (L:=M) Subset.rfl)
      intro t ht
      have v := (p.valid _ ht).2.1
      exact mem_product.mpr ⟨(v 0).1,(v 2).1⟩
    have many : A.card^2 ≤ B*(rich A X A).card := calc
      _ ≤ (2*C)*W.card^2 := big.trans (Nat.mul_le_mul_left _ le)
      _ ≤ (2*C)*(W.card*(D*X.card)) := by rw [sq];gcongr
      _ = (2*C)*D*(W.card*X.card) := by ring
      _ ≤ (2*C)*D*((3*(2*C))*(rich W X W).card) :=
        Nat.mul_le_mul_left _ (core_pairs p coreW xs)
      _ ≤ B*(rich A X A).card := by
        unfold B
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ (more_pairs ws)
    apply m A X o.cap (enlarge xs ws cross)
    apply (inv_mul_le_iff₀ (by positivity : 0 < (B:ℝ)+1)).mpr
    exact_mod_cast many.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine ⟨1,1,one_pos,?_⟩
  intro A L o sep d q
  rw [Nat.eq_zero_of_not_pos cp,zero_mul] at d
  have e : A.card=0 := by nlinarith
  exact small_capture (by simp [e])

lemma crossing_of_green (g : type_of% @Green69.green_69) : crossingCase := by
  intro k C hk hc
  obtain ⟨c,hc',h⟩ := g k ((C:ℝ)+1)⁻¹ (by positivity)
  obtain ⟨N,hn⟩ := exists_nat_gt c⁻¹
  let D := max N (curveBound k 3)
  refine ⟨D,?_⟩
  intro A L o sep d cr q
  have e : ((C:ℝ)+1)⁻¹*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A := by
    apply (inv_mul_le_iff₀ (by positivity : 0 < (C:ℝ)+1)).mpr
    exact_mod_cast d.trans (Nat.mul_le_mul (Nat.le_succ _) (table_rich o))
  obtain ⟨X,xs,sz,F,nf,df,z⟩ := h A o.cap e
  have i : (1:ℝ) ≤ N*c := (div_le_iff₀ hc').mp (by rw [one_div]; exact hn.le)
  have f : (A.card:ℝ) ≤ N*X.card := by
    apply (le_mul_of_one_le_left (by positivity) i).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left sz (by positivity)
  have n : A.card ≤ N*X.card := by exact_mod_cast f
  refine ⟨X,xs,n.trans (Nat.mul_le_mul_right _ (le_max_left ..)),?_⟩
  exact (curve_partitions (capped_of_green o.cap) xs nf df z).mono Subset.rfl (le_max_right ..)

/-- It suffices to find a linear subset with bounded crossing number in
each dense core with sufficiently few returns. -/
theorem crossing_equivalent : crossingCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => of_quiet (crossing_implies_quiet h),crossing_of_green⟩



end GreenFreeze
end
