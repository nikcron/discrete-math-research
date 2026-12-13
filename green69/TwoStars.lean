import GroupLabels

/-! # From row and column equations to a single polynomial

Use after GroupLabels preserving the credits in all preceding files.
For a dense partial grid of pairs (x,z) of planar marks, attach an
arbitrary scalar t at each edge. At each x assume a private polynomial
of degree at most d in (t,z) vanishes along that row. At each z assume
the analogous condition in (t,x). All polynomials are nonzero.
A single nonzero polynomial of bounded degree in all five parameters
then vanishes at a positive proportion of the edges. See two_stars.

No collinearity assumptions are required for this transfer. Taking
y = x + t (z - x) gives a sufficient condition for the additional
equation criterion in the accompanying written proof on Green 69.
-/

/- # A span obstruction over an intermediate field -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {I J R S : Type} [Fintype I] [Fintype J]

/-- Distinct monomials at an independent point are linearly independent. -/
def vector (e : I → S →₀ ℕ) (u : S → E) (i : I) := (e i).prod fun j m => u j ^ m

open MvPolynomial in
lemma independent_vector {u : S → E} (a : AlgebraicIndependent K u)
    {e : I → S →₀ ℕ} (inj : Function.Injective e) : LinearIndependent K (vector e u) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  have v : ∑ l, monomial (e l) (c l) = (0 : MvPolynomial S K) := by
    apply a
    rw [map_sum,map_zero]
    simpa only [aeval_monomial,vector,Algebra.smul_def] using zero
  have w := congrArg (coeff (e i)) v
  simpa only [coeff_sum,coeff_monomial,inj.eq_iff,sum_ite_eq',mem_univ,if_true,coeff_zero] using w

lemma coefficient_transfer (p : E →ₗ[K] K) (c : I → E) (v : I → K)
    (h : ∑ i, c i*algebraMap K E (v i)=0) : ∑ i, p (c i)*v i=0 := by
  have g : ∀ i, p (c i)*v i=p (c i*algebraMap K E (v i)) := by
    intro i
    rw [mul_comm (c i),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rw [← map_zero p,← h,map_sum]
  exact sum_congr rfl fun i _ => g i

lemma nested_span {y : I → E} (li : LinearIndependent K y) (c : I → E)
    (nz : c ≠ 0) (v : J → I → E) (w : J → E)
    (base : ∀ j i, v j i ∈ Set.range (algebraMap K E))
    (kill : ∀ j, ∑ i, c i*v j i=0) (comb : ∀ i, ∑ j, w j*v j i=y i) : False := by
  choose b hb using base
  apply nz
  funext i
  let D := Module.Free.chooseBasis K E
  apply D.ext_elem
  intro l
  let p := D.coord l
  have z (j) : ∑ i, p (c i)*b j i=0 := by
    apply coefficient_transfer
    simp only [hb,kill]
  have zero : ∑ i, p (c i) • y i=0 := by
    simp_rw [← comb,Finset.smul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    have n := congrArg (algebraMap K E) (z j)
    rw [map_zero,map_sum] at n
    rw [← mul_zero (w j),← n,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,hb,Algebra.smul_def]
    ring
  rw [← D.coord_apply]
  exact (Fintype.linearIndependent_iff.mp li (fun a => p (c a)) zero i).trans (map_zero p).symm

end GreenStars
end

/- # Elimination of the auxiliary coordinates of a finite list of columns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open scoped IntermediateField.algebraAdjoinAdjoin
abbrev Site := Fin 2
abbrev Star := Unit ⊕ Site
abbrev All := Star ⊕ Site

def star {E : Type} (t : E) (x : Site → E) : Star → E := Sum.elim (fun _ => t) x

def point {E : Type} (x z : Site → E) (t : E) : All → E := Sum.elim (star t z) x

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    {I J R S : Type} [Fintype I] [Fintype J]

lemma relation_dependence {u : S → E} {e : I → S →₀ ℕ} (inj : Function.Injective e)
    (c : I → K) (nz : c ≠ 0) (h : ∑ i, algebraMap K E (c i)*vector e u i=0) :
    ¬ AlgebraicIndependent K u := by
  intro ind
  have d := independent_vector ind inj
  apply nz
  exact funext (Fintype.linearIndependent_iff.mp d c (by simpa only [Algebra.smul_def] using h))

lemma anchor_algebraic {x : Site → E} (a : AlgebraicIndependent K x) {u : E}
    (d : ¬ AlgebraicIndependent K (star u x)) :
    IsAlgebraic (IntermediateField.adjoin K (Set.range x)) u := by
  by_contra h
  apply d
  apply AlgebraicIndependent.sumElim_iff.mpr
  refine ⟨a,?_⟩
  apply IntermediateField.algebraicIndependent_adjoin_iff.mp
  exact algebraicIndependent_unique_type_iff.mpr h

lemma star_impossible {x z : Site → E} {t : E} (a : AlgebraicIndependent K (point x z t))
    {e : I → Star →₀ ℕ} (inj : Function.Injective e)
    (u : J → E) (b : J → Site → K)
    (dep : ∀ j, ¬ AlgebraicIndependent K (star (u j) x))
    (c : I → E) (nz : c ≠ 0) (w : J → E)
    (kill : ∀ j, ∑ i, c i*vector e (star (u j) (algebraMap K E ∘ b j)) i=0)
    (comb : ∀ i, ∑ j, w j*vector e (star (u j) (algebraMap K E ∘ b j)) i =
      vector e (star t z) i) : False := by
  let L := IntermediateField.adjoin K (Set.range x)
  let W := algebraicClosure L E
  obtain ⟨ix,iv⟩ := AlgebraicIndependent.sumElim_iff.mp a
  have v : AlgebraicIndependent L (star t z) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr iv
  have ind : AlgebraicIndependent W (star t z) := v.algebraicClosure
  apply nested_span (independent_vector ind inj) c nz
    (fun j => vector e (star (u j) (algebraMap K E ∘ b j))) w _ kill comb
  intro j i
  have d (k : Star) : star (u j) (algebraMap K E ∘ b j) k ∈ W := by
    cases k with
    | inl l => exact mem_algebraicClosure_iff.mpr (anchor_algebraic ix (dep j))
    | inr l =>
      have p := W.algebraMap_mem (algebraMap K L (b j l))
      rw [← IsScalarTower.algebraMap_apply] at p
      exact p
  have g : vector e (star (u j) (algebraMap K E ∘ b j)) i ∈ W := by
    unfold vector Finsupp.prod
    exact prod_mem fun k _ => pow_mem (d k) _
  exact ⟨⟨_,g⟩,rfl⟩

end GreenStars
end

/- # Generic points with all five record coordinates -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open MvPolynomial Filter

-- Adapted from CongressionalInsights. Use the five joint coordinates instead of a single mark.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L3970-L4062

abbrev Joint := MvPolynomial (All) ℝ
abbrev Family := MvPolynomial (All) (ℕ → ℝ)

def spec (p : Family) (n : ℕ) : Joint :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n) p

def cost (s : Finset Family) := ∑ p ∈ s, p.totalDegree

lemma select_point {X : Type} (S : ℕ → Set X) (x : X → All → ℝ)
    (esc : ∀ n, ∀ F : Joint, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, (MvPolynomial.eval) (x t) F ≠ 0) (s : Finset Family) :
    ∃ t ∈ S (cost s), ∀ p ∈ s, spec p (cost s) ≠ 0 →
      (MvPolynomial.eval) (x t) (spec p (cost s)) ≠ 0 := by
  let T := s.filter fun p => spec p (cost s) ≠ 0
  let F := ∏ p ∈ T, spec p (cost s)
  have nz : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : F.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    calc
      _ ≤ ∑ p ∈ T, p.totalDegree := by
        exact Finset.sum_le_sum fun p _ => Finset.sup_mono
          (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) p)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  obtain ⟨t,ht,e⟩ := esc _ F nz small
  unfold F at e
  rw [map_prod] at e
  exact ⟨t,ht,fun p hp hn => Finset.prod_ne_zero_iff.mp e p
    (Finset.mem_filter.mpr ⟨hp,hn⟩)⟩

abbrev Tests := Finset Family

def observer : Ultrafilter Tests := Ultrafilter.of atTop

abbrev along : Filter Tests := (observer : Ultrafilter Tests)

abbrev Limit := Germ along ℝ

def sample (f : Tests → ℝ) : Limit := Germ.ofFun f

def coeffField : Subfield Limit where
  carrier := Set.range fun f : ℕ → ℝ => sample (f ∘ cost)
  zero_mem' := ⟨0,rfl⟩
  one_mem' := ⟨1,rfl⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f+g,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f*g,rfl⟩
  neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨-f,rfl⟩
  inv_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨f⁻¹,rfl⟩

def param : (ℕ → ℝ) →+* coeffField where
  toFun f := ⟨sample (f ∘ cost),f,rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma onto : Function.Surjective param := by
  rintro ⟨_,f,rfl⟩
  exact ⟨f,rfl⟩

lemma test (p : Family) : ∀ᶠ s in along, p ∈ s :=
  (eventually_ge_atTop ({p} : Finset Family)).filter_mono
    (Ultrafilter.of_le atTop) |>.mono fun _ h => h (Finset.mem_singleton_self p)

lemma pass (x : Tests → All → ℝ) (p : Family) :
    aeval (fun i => sample fun s => x s i) (MvPolynomial.map param p) =
    sample fun s => (MvPolynomial.eval) (x s) (spec p (cost s)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C, aeval_C, spec, eval_C]; rfl
  | add p q hp hq => simp only [spec, map_add, hp, hq]; rfl
  | mul_X p i h => simp only [spec, map_mul, map_X, aeval_X, eval_X, h]; rfl

lemma generic {X : Type} (S : ℕ → Set X) (x : X → All → ℝ)
    (esc : ∀ n, ∀ F : Joint, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, (MvPolynomial.eval) (x t) F ≠ 0) :
    ∃ y : Tests → X, (∀ s, y s ∈ S (cost s)) ∧
      AlgebraicIndependent (↥coeffField) (fun i => sample fun s => x (y s) i) := by
  choose y hy good using select_point S x esc
  refine ⟨y,hy,algebraicIndependent_iff.mpr ?_⟩
  intro F zero
  obtain ⟨p,rfl⟩ := map_surjective param onto F
  rw [pass (fun s => x (y s))] at zero
  have he : ∀ᶠ s in along, (MvPolynomial.eval) (x (y s)) (spec p (cost s)) = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp zero
  ext m
  rw [coeff_map, coeff_zero]
  change sample (coeff m p ∘ cost) = sample (fun _ => 0)
  apply Germ.coe_eq.mpr
  filter_upwards [he, test p] with s hs hp
  have ez := not_ne_iff.mp (mt (good s p hp) (not_not.mpr hs))
  have h := congrArg (coeff m) ez
  rw [spec,coeff_map,coeff_zero] at h
  exact h

end GreenStars
end

/- # Lifting fixed lists and their polynomial tests -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open Filter
variable {I J R S : Type} [Fintype I] [Fintype J] {e : I → Star →₀ ℕ}

def lift : (Tests → ℝ) →+* Limit where
  toFun := sample
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma lift_sum (a : Tests → I → ℝ) :
    (∑ i, sample fun s => a s i) = sample (fun s => ∑ i, a s i) := by
  have v := map_sum lift (fun i s => a s i) univ
  have q : ∑ i, (fun s => a s i)=(fun s => ∑ i, a s i) := by
    funext s
    rw [Finset.sum_apply]
  rw [q] at v
  exact v.symm

omit [Fintype I] in
lemma lift_vector (y : Tests → S → ℝ) (e : I → S →₀ ℕ) (i : I) :
    vector e (fun j => sample fun s => y s j) i = sample (fun s => vector e (y s) i) := by
  let d := e i
  have v := map_prod lift (fun j => (fun s => y s j) ^ d j) d.support
  have q : ∏ j ∈ d.support, (fun s => y s j) ^ d j =
      (fun s => ∏ j ∈ d.support, (y s j) ^ d j) := by
    funext s
    simp only [prod_apply,Pi.pow_apply]
  simp only [q,map_pow] at v
  exact v.symm

lemma lift_nonzero (c : Tests → I → ℝ) (nz : ∀ s, c s ≠ 0) :
    (fun i => sample fun s => c s i) ≠ 0 := by
  intro zero
  have q (i) : ∀ᶠ s in along, c s i=0 := Germ.coe_eq.mp (congrFun zero i)
  obtain ⟨s,h⟩ := (eventually_all.mpr q).exists
  exact nz s (funext h)

lemma lift_inner (c v : Tests → I → ℝ) (h : ∀ s, ∑ i, c s i*v s i=0) :
    ∑ i, (sample fun s => c s i)*(sample fun s => v s i)=0 := by
  change ∑ i, sample (fun s => c s i*v s i)=0
  rw [lift_sum (fun s i => c s i*v s i)]
  exact Germ.coe_eq.mpr (Eventually.of_forall h)

lemma lift_param (c : ℕ → I → ℝ) (nz : ∀ n, c n ≠ 0) :
    (fun i => param fun n => c n i) ≠ 0 := by
  intro e
  apply lift_nonzero (fun s => c (cost s)) (fun s => nz _)
  exact funext fun i => congrArg Subtype.val (congrFun e i)

end GreenStars
end

/- # A bounded-degree equation for all rows explained by fixed columns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open Filter
abbrev SitePt := Site → ℝ
abbrev Entry := SitePt × SitePt × ℝ

def coord (p : Entry) := point p.1 p.2.1 p.2.2

variable {I J R S : Type} [Fintype I] [Fintype J] {e : I → Star →₀ ℕ}

def framed (e : I → Star →₀ ℕ) (b : J → SitePt) (q : J → I → ℝ) (p : Entry) : Prop :=
  ∃ (u : J → ℝ) (c : I → ℝ) (w : J → ℝ), c ≠ 0 ∧
    (∀ j, ∑ i, q j i*vector e (star (u j) p.1) i=0) ∧
    (∀ j, ∑ i, c i*vector e (star (u j) (b j)) i=0) ∧
    ∀ i, ∑ j, w j*vector e (star (u j) (b j)) i=vector e (star p.2.2 p.2.1) i

def cuts (p : Joint) (a : Entry) := (MvPolynomial.eval) (coord a) p=0

omit [Fintype I] in
lemma evaluate_lift (u : Tests → ℝ) (x : Tests → SitePt) (e : I → Star →₀ ℕ) (i : I) :
    vector e (star (sample u) (fun k => sample fun s => x s k)) i =
      sample (fun s => vector e (star (u s) (x s)) i) := by
  rw [← lift_vector (fun s => star (u s) (x s)) e]
  congr 1
  funext k
  cases k <;> rfl

theorem envelope (J : Type) [Fintype J] (inj : Function.Injective e) :
    ∃ d : ℕ, ∀ (b : J → SitePt) (q : J → I → ℝ), (∀ j, q j ≠ 0) →
      ∃ P : Joint, P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ p : Entry, framed e b q p → cuts P p := by
  by_contra! h
  choose b q nz bad using h
  obtain ⟨p,hp,ind⟩ := generic (fun n => {w | framed e (b n) (q n) w}) coord
    (fun n F nf fd => bad n F nf fd)
  choose u c w hc right left weights using
    (show ∀ s, framed e (b (cost s)) (q (cost s)) (p s) from hp)
  let x (i : Site) := sample fun s => (p s).1 i
  let z (i : Site) := sample fun s => (p s).2.1 i
  let t := sample fun s => (p s).2.2
  have a : AlgebraicIndependent (↥coeffField) (point x z t) := by
    convert! ind using 1
    funext l
    rcases l with ((i|k)|j) <;> rfl
  let U (j) := sample fun s => u s j
  let B (j) (i) := param fun n => b n j i
  let Q (j) (i) := param fun n => q n j i
  have dep (j) : ¬ AlgebraicIndependent (↥coeffField) (star (U j) x) := by
    apply relation_dependence inj (Q j) (lift_param (fun n => q n j) (fun n => nz _ j))
    simp_rw [show ∀ i, vector e (star (U j) x) i =
        sample (fun s => vector e (star (u s j) (p s).1) i) from
      evaluate_lift (fun s => u s j) (fun s => (p s).1) e]
    exact lift_inner (fun s => q (cost s) j) (fun s => vector e (star (u s j) (p s).1))
      (fun s => right s j)
  let V (s : Tests) (j) := vector e (star (u s j) (b (cost s) j))
  have ev (j i) : vector e (star (U j) (algebraMap (↥coeffField) Limit ∘ B j)) i =
      sample (fun s => V s j i) :=
    evaluate_lift (fun s => u s j) (fun s => b (cost s) j) e i
  apply star_impossible a inj U B dep _ (lift_nonzero c hc) (fun j => sample fun s => w s j)
  · intro j
    simp_rw [ev]
    exact lift_inner c (fun s => V s j) (fun s => left s j)
  intro i
  simp_rw [ev]
  change ∑ j, sample (fun s => w s j*V s j i)=_
  rw [lift_sum (fun s j => w s j*V s j i)]
  refine Eq.trans ?_ (evaluate_lift (fun s => (p s).2.2) (fun s => (p s).2.1) e i).symm
  exact Germ.coe_eq.mpr (Eventually.of_forall (fun s => weights s i))


end GreenStars
end

/- # Sampling columns for row-dependent vector spaces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open OrchardRoots.Motion
variable {I X Z V : Type} [AddCommGroup V] [Module ℝ V]
-- Adapted from CongressionalInsights. Raise the generated rank in every surviving row.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L4418-L4479

theorem row_selection (x : I → X) (z : I → Z) (f : X → Z → V) [FiniteDimensional ℝ V]
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∀ (B : Finset Z) (S : Finset I) (C : ℕ),
      (∀ u ∈ S, Module.finrank ℝ V ≤ Module.finrank ℝ (generated (f (x u)) B) + m) →
      n^2 ≤ C * S.card → (S.image x).card ≤ n → (S.image z).card ≤ n →
      (∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) →
      ∃ H : Finset Z, H.card ≤ B.card + m ∧ ∃ T ⊆ S, n^2 ≤ budget m C * T.card ∧
        ∀ u ∈ T, f (x u) (z u) ∈ generated (f (x u)) H ∧
          ∀ b ∈ H, b ∉ B → ∃ v ∈ S, x v = x u ∧ z v = b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B S C dim dense xn zn pair
    let cover := fun u => f (x u) (z u) ∈ generated (f (x u)) B
    by_cases many : n^2 ≤ 2*C * (S.filter cover).card
    · refine ⟨B,Nat.le_add_right .., S.filter cover, filter_subset .., ?_, ?_⟩
      · refine many.trans (Nat.mul_le_mul_right _ ?_)
        cases m <;> simp [budget]
      exact fun _ hu => ⟨(mem_filter.mp hu).2,fun _ hb nb => (nb hb).elim⟩
    let R := S.filter fun u => ¬ cover u
    have sub : R ⊆ S := filter_subset ..
    have dr : n^2 ≤ 2*C * R.card := by
      have count : (S.filter cover).card + R.card = S.card := card_filter_add_card_filter_not _
      have e := Nat.mul_le_mul_left 2 dense
      rw [← count,Nat.mul_add] at e
      rw [mul_assoc] at many ⊢
      omega
    have ne : R.Nonempty := by
      by_contra! he
      rw [he,card_empty,mul_zero] at dr
      exact (by positivity : 0 < n^2).not_ge dr
    have xb := (card_le_card (image_mono x sub)).trans xn
    have zb := (card_le_card (image_mono z sub)).trans zn
    obtain ⟨b,_,T,st,mass,adj⟩ := many_neighbors x z ne xb zb
      (fun u hu v hv => pair u (sub hu) v (sub hv))
    have step (u) (hu : u ∈ T) : f (x u) b ∉ generated (f (x u)) B := by
      obtain ⟨v,hv,e,rfl⟩ := adj u hu
      rw [← e]
      exact (mem_filter.mp hv).2
    have ts := st.trans sub
    cases m with
    | zero =>
      obtain ⟨u,hu⟩ := dense_nonempty hn (kept_size hn dr mass)
      have inc := gen_step (f (x u)) B (step u hu)
      have le := Submodule.finrank_le (generated (f (x u)) (insert b B))
      have old := dim _ (ts hu)
      omega
    | succ m =>
      have more (u) (hu : u ∈ T) : Module.finrank ℝ V ≤
          Module.finrank ℝ (generated (f (x u)) (insert b B)) + m := by
        have inc := gen_step (f (x u)) B (step u hu)
        have old := dim _ (ts hu)
        omega
      obtain ⟨H,hH,U,su,dm,ok⟩ := ih m (Nat.lt_succ_self _) (insert b B) T ((2*C)^2)
        more (kept_size hn dr mass) ((card_le_card (image_mono x ts)).trans xn)
        ((card_le_card (image_mono z ts)).trans zn)
        (fun u hu v hv => pair u (ts hu) v (ts hv))
      refine ⟨H,?_,U,su.trans ts,dm.trans (Nat.mul_le_mul_right _ ?_),?_⟩
      · have := card_insert_le b B
        omega
      · rw [budget]
        exact le_max_right ..
      intro u hu
      refine ⟨(ok u hu).1,?_⟩
      intro a ha nb
      by_cases e : a=b
      · obtain ⟨v,hv,g,h⟩ := adj u (su hu)
        exact ⟨v,sub hv,g,h.trans e.symm⟩
      obtain ⟨v,hv,g,h⟩ := (ok _ hu).2 a ha (fun h => (mem_insert.mp h).elim e nb)
      exact ⟨v,ts hv,g,h⟩

end GreenStars
end

/- # Putting the finite column sample into the algebraic envelope -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open OrchardRoots.Motion (generated budget)
abbrev Cell := SitePt × SitePt
abbrev Param := SitePt → SitePt → ℝ

def feature {I : Type} (e : I → Star →₀ ℕ) (t : Param) (x z : SitePt) :=
  vector e (star (t x z) z)

def data (t : Param) (c : Cell) : Entry := (c.1,c.2,t c.1 c.2)

variable {I : Type} [Fintype I] {e : I → Star →₀ ℕ}
    {t : Param} {T U : Finset Cell} {H : Finset SitePt} {n C : ℕ}

def rows (e : I → Star →₀ ℕ) (t : Param) (T : Finset Cell) :=
  ∀ x : SitePt, ∃ c : I → ℝ, c ≠ 0 ∧ ∀ z, (x,z) ∈ T →
    ∑ i, c i*feature e t x z i=0

def cols (e : I → Star →₀ ℕ) (t : Param) (T : Finset Cell) :=
  ∀ z : SitePt, ∃ q : I → ℝ, q ≠ 0 ∧ ∀ x, (x,z) ∈ T →
    ∑ i, q i*vector e (star (t x z) x) i=0

def spanned (e : I → Star →₀ ℕ) (t : Param) (T : Finset Cell)
    (H : Finset SitePt) (v : Cell) :=
  feature e t v.1 v.2 ∈ generated (feature e t v.1) H ∧ ∀ z ∈ H, (v.1,z) ∈ T

def rankBudget (I : Type) [Fintype I] := Module.finrank ℝ (I → ℝ)

lemma pick_columns (e : I → Star →₀ ℕ) (t : Param) (hn : 0 < n)
    (xn : (T.image Prod.fst).card ≤ n) (zn : (T.image Prod.snd).card ≤ n)
    (den : n^2 ≤ C*T.card) :
    ∃ H, H.card ≤ rankBudget I ∧
      ∃ U ⊆ T, n^2 ≤ budget (rankBudget I) C * U.card ∧ ∀ v ∈ U, spanned e t T H v := by
  obtain ⟨H,sz,U,sub,ds,v⟩ :=
    row_selection Prod.fst Prod.snd (feature e t) hn (rankBudget I) ∅ T C
      (fun _ _ => Nat.le_add_left _ _) den (by convert! xn using 1; congr 1; ext; simp)
      (by convert! zn using 1; congr 1; ext; simp) (fun _ _ _ _ => Prod.ext)
  refine ⟨H,by simpa using sz,U,sub,ds,?_⟩
  intro u hu
  refine ⟨(v _ hu).1,?_⟩
  intro z hz
  obtain ⟨w,hw,q,rfl⟩ := (v _ hu).2 z hz (notMem_empty _)
  rw [← q]
  exact hw

lemma frame_rows (r : rows e t T) (g : cols e t T)
    (hs : ∀ w ∈ U, spanned e t T H w) :
    ∃ (b : Fin H.card → SitePt) (q : Fin H.card → I → ℝ), (∀ j, q j ≠ 0) ∧
      ∀ p ∈ U, framed e b q (data t p) := by
  let a := H.equivFin.symm
  let b (i : Fin H.card) : SitePt := (a i).val
  have bmem (i) : b i ∈ H := (a i).property
  choose q nz kill using g
  refine ⟨b,q ∘ b,fun _ => nz _,?_⟩
  intro p hp
  obtain ⟨s,u⟩ := hs _ hp
  have eq : Set.range (fun j => feature e t p.1 (b j)) = feature e t p.1 '' (↑H : Set SitePt) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨b j,bmem _,rfl⟩
    rintro ⟨z,hz,rfl⟩
    refine ⟨a.symm ⟨z,hz⟩,?_⟩
    simp [b]
  unfold generated at s
  rw [← eq,Submodule.mem_span_range_iff_exists_fun] at s
  obtain ⟨w,hw⟩ := s
  obtain ⟨c,cn,z⟩ := r p.1
  refine ⟨fun i => t p.1 (b i),c,w,cn,fun j => kill _ _ (u _ (bmem j)),
    fun j => z _ (u _ (bmem j)),?_⟩
  intro i
  have k := congrFun hw i
  rw [Finset.sum_apply] at k
  exact k

end GreenStars
end

/- # Private equations in two roles force a common polynomial -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open OrchardRoots.Motion (budget budget_pos)
variable {I : Type} [Fintype I] {e : I → Star →₀ ℕ}
    {t : Param} {T U : Finset Cell} {H : Finset SitePt} {n C d : ℕ}

/-- The monomial list is fixed. The coefficients in each row and column can vary arbitrarily. -/
theorem joint (e : I → Star →₀ ℕ) (inj : Function.Injective e) (C : ℕ) (cp : 0 < C) :
    ∃ B d : ℕ, 0 < B ∧ ∀ {n : ℕ} {T : Finset Cell} {t : Param}, 0 < n →
      (T.image Prod.fst).card ≤ n → (T.image Prod.snd).card ≤ n → n^2 ≤ C*T.card →
      rows e t T → cols e t T → ∃ P : Joint, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        ∃ U ⊆ T, n^2 ≤ B*U.card ∧ ∀ w ∈ U, cuts P (data t w) := by
  choose D test using fun m : ℕ => envelope (Fin m) inj
  let d := (range (rankBudget I+1)).sup D
  refine ⟨budget (rankBudget I) C,d,budget_pos _ _ cp,?_⟩
  intro n T t pos xn zn den r c
  obtain ⟨H,sz,U,sub,large,h⟩ := pick_columns e t pos xn zn den
  obtain ⟨b,q,nz,all⟩ := frame_rows r c h
  obtain ⟨P,p,le,v⟩ := test H.card b q nz
  have bnd : D H.card ≤ d :=
    Finset.le_sup (f:=D) (mem_range.mpr (Nat.lt_succ_of_le sz))
  exact ⟨P,p,le.trans bnd,U,sub,large,fun w hw => v _ (all _ hw)⟩


end GreenStars
end

/- # Writing the two families of hypotheses in polynomial form -/

noncomputable section
open scoped Classical
open Finset

namespace GreenStars

open MvPolynomial
variable {I : Type} [Fintype I] {e : I → Star →₀ ℕ}
    {t : Param} {T U : Finset Cell} {H : Finset SitePt} {n C d : ℕ}

abbrev Test := MvPolynomial Star ℝ

abbrev Index (d : ℕ) := {m : Star →₀ ℕ // ∀ i, m i ≤ d}

instance finiteIndex (d : ℕ) : Fintype (Index d) := by
  let f (m : Index d) (i : Star) : Fin (d+1) := ⟨m.val i,Nat.lt_succ_of_le (m.property i)⟩
  apply Fintype.ofInjective f
  intro m s p
  apply Subtype.ext
  exact Finsupp.ext (fun i => congrArg Fin.val (congrFun p i))

def indices (d : ℕ) (i : Index d) := i.val

lemma coefficients {P : Test} (nz : P ≠ 0) (deg : P.totalDegree ≤ d) :
    ∃ c : Index d → ℝ, c ≠ 0 ∧ ∀ x : Star → ℝ, ∑ i, c i*vector (indices d) x i = eval x P := by
  let c (i : Index d) := coeff i.val P
  have eq : ∑ i, monomial (indices d i) (c i)=P := by
    ext a
    rw [coeff_sum]
    simp_rw [coeff_monomial]
    by_cases h : ∀ i, a i ≤ d
    · let j : Index d := ⟨a,h⟩
      rw [sum_eq_single j]
      · simp [c,indices,j]
      · intro i _ ne
        exact if_neg (fun e => ne (Subtype.ext e))
      simp
    have q : ∀ i : Index d, indices d i ≠ a := fun i e =>
      h (e ▸ (show ∀ l, indices d i l ≤ d from i.property))
    simp only [q,if_false,sum_const_zero]
    symm
    by_contra v
    exact h fun i => (degreeOf_le_iff.mp (degreeOf_le_totalDegree P i) a
      (mem_support_iff.mpr v)).trans deg
  refine ⟨c,fun z => nz (eq.symm.trans (by simp [z])),?_⟩
  intro x
  rw [← eq,map_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_monomial]
  rfl

def rowEquations (d : ℕ) (t : Param) (T : Finset Cell) :=
  ∀ x : SitePt, ∃ P : Test, P ≠ 0 ∧ P.totalDegree ≤ d ∧
    ∀ z, (x,z) ∈ T → (MvPolynomial.eval) (star (t x z) z) P=0

def colEquations (d : ℕ) (t : Param) (T : Finset Cell) :=
  ∀ z : SitePt, ∃ P : Test, P ≠ 0 ∧ P.totalDegree ≤ d ∧
    ∀ x, (x,z) ∈ T → (MvPolynomial.eval) (star (t x z) x) P=0

lemma rowEquations.to_rows (h : rowEquations d t T) : rows (indices d) t T := by
  intro x
  obtain ⟨P,u,v,a⟩ := h x
  obtain ⟨c,cn,b⟩ := coefficients u v
  exact ⟨c,cn,fun z hz => (b _).trans (a z hz)⟩

lemma colEquations.to_cols (h : colEquations d t T) : cols (indices d) t T := by
  intro z
  obtain ⟨P,u,v,a⟩ := h z
  obtain ⟨q,qn,b⟩ := coefficients u v
  exact ⟨q,qn,fun x hx => (b _).trans (a x hx)⟩

/-- Two separate bounded-degree descriptions force one bounded-degree
equation in all five parameters on a positive proportion of the grid. -/
theorem two_stars (d C : ℕ) (cp : 0 < C) :
    ∃ B D : ℕ, 0 < B ∧ ∀ {n : ℕ} {T : Finset Cell} {t : Param}, 0 < n →
      (T.image Prod.fst).card ≤ n → (T.image Prod.snd).card ≤ n → n^2 ≤ C*T.card →
      rowEquations d t T → colEquations d t T →
      ∃ P : Joint, P ≠ 0 ∧ P.totalDegree ≤ D ∧
        ∃ U ⊆ T, n^2 ≤ B*U.card ∧ ∀ w ∈ U, cuts P (data t w) := by
  obtain ⟨B,D,p,h⟩ := joint (indices d) (fun _ _ => Subtype.ext) C cp
  exact ⟨B,D,p,fun pos xn zn den r c => h pos xn zn den r.to_rows c.to_cols⟩


end GreenStars
end
