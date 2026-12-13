import SquareRoot

/-! # Fixing middle marks in the inverse orchard problem

Use after Layers, Returns, OnePivot, FourCycles, LocalPairs, CubicPieces
and SquareRoot, preserving all credits in those files.
The main statements are seven_cubic, finite_barrier and finite_control.
The first applies to seven realizations of one incidence pattern with
identical middle marks and distinct carriers in each of the seven slots.
The last controls all realizations with a given set of middle marks by
one finite set of exceptional points and a bounded list of cubics.
The cap on collinear points is imposed separately in each realization.
These are unconditional partial results on Green 69.
-/

/- # Inverse multipliers in the finite grid argument -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenPivot

variable {A : Finset P} {T : Finset (P × P)} {n k C : ℕ}

def dualFit (A : Finset P) (T : Finset (P × P))
    (Y Z : P → GreenPivot.Frame ℝ) (l : P → P → ℝ) :=
  ∀ x z, (x,z) ∈ T → x ≠ z ∧ coupled (Y x) (Z z) (l x z)⁻¹ ∧
    ∃ b ∈ A, z-b=l x z • (x-b)

lemma dual_dense (h : ℕ) (ph : 0 < h) (g : goodGrid h)
    (an : A.Nonempty) (sub : T ⊆ A ×ˢ A) (d : A.card^2 ≤ C*T.card)
    (Y Z : P → GreenPivot.Frame ℝ) (l : P → P → ℝ)
    (nz : ∀ x z, l x z ≠ 0) (fit : dualFit A T Y Z l) :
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
  let m (x z : A) := (l x.val z.val)⁻¹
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
    change (l a b)⁻¹*(l q.1.val q.2.val)⁻¹=(l a q.2.val)⁻¹*(l q.1.val b)⁻¹ at eq
    rw [← mul_inv,← mul_inv,inv_inj] at eq
    have same : t q.2.val*l q.1.val q.2.val=s q.1.val := by
      unfold t s
      rw [div_mul_eq_mul_div,eq,mul_comm, mul_div_cancel_right₀ _ (nz _ _)]
    change s q.1.val • (q.1.val-y)=t q.2.val • (q.2.val-y)
    rw [rep,← mul_smul,same]
  intro q _ w _ e
  exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)

-- Uses the agreement bound from the prerequisite in Layers.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L3853
theorem sparse_dual (k C : ℕ) (hk : 0 < k) (_hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Finset P) (T : Finset (P × P)), A.card ≤ n →
      Capped A k → T ⊆ A ×ˢ A → ∀ Y Z : P → GreenPivot.Frame ℝ,
      (∀ x z, (x,z) ∈ T → x ≠ z ∧ ∃ l, coupled (Y x) (Z z) l⁻¹ ∧
        ∃ b ∈ A, z-b=l • (x-b)) → C*T.card < n^2 := by
  obtain ⟨h,hp,g⟩ := GreenPivot.grid_bound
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
  have some (x z : P) : ∃ l : ℝ, l ≠ 0 ∧ ((x,z) ∈ T → coupled (Y x) (Z z) l⁻¹ ∧
      ∃ b ∈ A, z-b=l • (x-b)) := by
    by_cases hz : (x,z) ∈ T
    · obtain ⟨v,a,b⟩ := (moves _ _ hz).2
      exact ⟨_,by simpa only [ne_eq,inv_eq_zero] using a.2.2.2.1,fun _ => ⟨a,b⟩⟩
    exact ⟨1,one_ne_zero,fun h => (hz h).elim⟩
  choose l nz hits using some
  obtain ⟨s,t,ns,nt,e⟩ := dual_dense h hp g ne sub ((Nat.pow_le_pow_left le 2).trans d)
    Y Z l nz (fun x z h => ⟨(moves _ _ h).1,hits x z h⟩)
  apply (small n (by omega) A le cap s t ns nt).not_ge
  apply d.trans
  apply (Nat.mul_le_mul_left C (size.trans e)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end GreenChanges
end

/- # Two projective changes as normalized vector identities -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze

variable {x a b z u v y : P} {r s t l m : ℝ}

def normal (x a : P) := (wedge x a)⁻¹ • (x-a)
def leg (x a : P) := (wedge x a)⁻¹ • a

lemma moved {d e : P} (p : e-y=l • (d-y)) : e=y+l • (d-y) := by
  rw [← p]
  abel

lemma wedge_sub_left (a b c : P) : wedge (a-b) c=wedge a c-wedge b c := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma normalized (nz : wedge z b ≠ 0) : wedge (normal z b) b=1 := by
  rw [normal,wedge_smul,wedge_sub_left,self_wedge,sub_zero,inv_mul_cancel₀ nz]

lemma left_cross (na : wedge x a ≠ 0) (nb : wedge z b ≠ 0)
    (ez : z-y=l • (x-y)) (eb : b-y=m • (a-y)) :
    wedge x a*wedge z b*wedge (normal z b-normal x a) (leg x a) =
      l*(1-m)*wedge (x-y) (a-y) := by
  rw [leg,wedge_smul',wedge_sub_left,normalized na,normal,wedge_smul]
  field_simp
  rw [moved ez,moved eb]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

lemma right_cross (na : wedge x a ≠ 0) (nb : wedge z b ≠ 0)
    (eb : b-y=m • (a-y)) :
    wedge x a*wedge z b*wedge (normal z b-normal x a) (leg z b) =
      (1-m)*wedge (x-y) (a-y) := by
  rw [leg,wedge_smul',wedge_sub_left,normalized nb,normal,wedge_smul]
  field_simp
  rw [moved eb]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

lemma along_normal (na : wedge x a ≠ 0) (nb : wedge z b ≠ 0)
    (ez : z-y=l • (x-y)) (eb : b-y=m • (a-y)) :
    wedge (normal z b-normal x a) (leg x a) =
      l*wedge (normal z b-normal x a) (leg z b) := by
  apply mul_left_cancel₀ (mul_ne_zero na nb)
  rw [left_cross na nb ez eb,mul_left_comm (wedge x a*wedge z b),right_cross na nb eb]
  ring

lemma normal_sym (x a : P) : normal a x=normal x a := by
  rw [normal,normal,wedge_swap,inv_neg,neg_smul,← smul_neg,neg_sub]

end GreenChanges
end

/- # The multiplier identity from a third collinear entry -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze

variable {x a b z u v y : P} {r s t l m : ℝ}

def weight (r : ℝ) := (1-r)/r

def bundleFrame (x a : P) (r : ℝ) : GreenPivot.Frame ℝ :=
  ⟨normal x a,leg x a,weight r • leg a x⟩

lemma reversed (h : wedge x a ≠ 0) : wedge a x ≠ 0 := by
  rwa [wedge_swap,neg_ne_zero]

lemma frame_det (na : wedge x a ≠ 0) (nr : weight r ≠ 0) :
    (bundleFrame x a r).det ≠ 0 := by
  change wedge (leg x a) (weight r • leg a x) ≠ 0
  rw [leg,leg,wedge_smul,wedge_smul',wedge_smul']
  exact mul_ne_zero (inv_ne_zero na) (mul_ne_zero nr
    (mul_ne_zero (inv_ne_zero (reversed na)) (reversed na)))

lemma dual_frame (na : wedge x a ≠ 0) (nb : wedge z b ≠ 0)
    (ez : z-y=l • (x-y)) (eb : b-y=m • (a-y))
    (nz : wedge (x-y) (a-y) ≠ 0) (neg : 1-m ≠ 0) (nl : l ≠ 0)
    (nr : weight r ≠ 0) (ns : weight s ≠ 0) (eq : l*weight s=m*weight r) :
    GreenPivot.coupled (bundleFrame x a r) (bundleFrame z b s) l⁻¹ := by
  refine ⟨frame_det na nr,frame_det nb ns,?_,inv_ne_zero nl,?_,?_⟩
  · intro e
    change normal z b = normal x a at e
    have q := right_cross na nb eb
    rw [e,sub_self,show wedge 0 (leg z b)=0 from by simp [wedge],mul_zero] at q
    exact mul_ne_zero neg nz q.symm
  · change wedge (normal z b-normal x a) (leg z b) =
      l⁻¹*wedge (normal z b-normal x a) (leg x a)
    rw [along_normal na nb ez eb,inv_mul_cancel_left₀ nl]
  change wedge (normal z b-normal x a) (weight s • leg b z) =
    l⁻¹*wedge (normal z b-normal x a) (weight r • leg a x)
  have f := along_normal (reversed na) (reversed nb) eb ez
  rw [normal_sym x a,normal_sym z b] at f
  rw [wedge_smul',wedge_smul',f]
  apply mul_left_cancel₀ nl
  rw [mul_inv_cancel_left₀ nl,← mul_assoc,eq]
  ring

lemma carrier_weights {p q : P}
    (ez : z-y=l • (x-y)) (eb : b-y=m • (a-y))
    (ep : p-y=(1-r) • (x-y)+r • (a-y)) (eq : q-y=(1-s) • (z-y)+s • (b-y))
    (join : wedge (p-y) (q-y)=0) (nz : wedge (x-y) (a-y) ≠ 0)
    (nr : r ≠ 0) (ns : s ≠ 0) : l*weight s=m*weight r := by
  rw [ep,eq,ez,eb] at join
  have g : (l*(1-s)*r-m*(1-r)*s)*wedge (x-y) (a-y)=0 := by
    simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at join ⊢
    linear_combination -join
  have e := (mul_eq_zero.mp g).resolve_right nz
  unfold weight
  field_simp
  linear_combination e

end GreenChanges
end

/- # Affine coefficients on a trajectory and a common origin -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze

variable {ι : Type} {X Z : ι → P} {y o : P} {s : ι → ℝ} {i j l : ι}

lemma good_origin (A : Finset P) :
    ∃ o : P, ∀ x ∈ A, ∀ a ∈ A, x ≠ a → wedge (x-o) (a-o) ≠ 0 := by
  let T := (A ×ˢ A).filter fun w => w.1 ≠ w.2
  let F : Curve := ∏ w ∈ T, edge w.1 w.2
  have n : F ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (edge_prime (mem_filter.mp h).2).ne_zero
  obtain ⟨o,_,v⟩ := horizontal_test 0 n
  unfold F value at v
  rw [map_prod] at v
  refine ⟨o,?_⟩
  intro x hx a ha neq
  rw [← edge_value]
  exact prod_ne_zero_iff.mp v (x,a) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,ha⟩,neq⟩)

def lined (X : ι → P) (i j l : ι) :=
  ∃ r : ℝ, X l=GreenBlocks.ray (X i) (X j) r

def atLine (X : ι → P) (i j l : ι) :=
  if g : lined X i j l then g.choose else 0

def fromLine (o : P) (X : ι → P) (i j l : ι) :=
  bundleFrame (X i-o) (X j-o) (atLine X i j l)

lemma atLine_eq (inj : Function.Injective X) (g : lined X i j l)
    (il : i ≠ l) (jl : j ≠ l) (y : P) :
    let r := atLine X i j l
    r ≠ 0 ∧ weight r ≠ 0 ∧ X l-y=(1-r) • (X i-y)+r • (X j-y) := by
  have e : X l=GreenBlocks.ray (X i) (X j) (atLine X i j l) := by
    rw [atLine,dif_pos g]
    exact g.choose_spec
  have n : atLine X i j l ≠ 0 := by
    intro w
    rw [w] at e
    exact inj.ne il (by simpa [GreenBlocks.ray] using e.symm)
  have f : 1-atLine X i j l ≠ 0 := by
    intro w
    rw [← sub_eq_zero.mp w] at e
    exact inj.ne jl (by simpa [GreenBlocks.ray] using e.symm)
  refine ⟨n,div_ne_zero f n,?_⟩
  rw [e]
  unfold GreenBlocks.ray
  module

lemma cell_ratio (c : Cell X Z y s) (i : ι) :
    ∃ r : ℝ, r ≠ 0 ∧ 1-r ≠ 0 ∧ Z i-y=r • (X i-y) := by
  have n := c.nt i
  refine ⟨(-s i)/(1-s i),div_ne_zero (neg_ne_zero.mpr (c.nz i)) n,?_,?_⟩
  · field_simp
    ring_nf
    simp [n]
  rw [(c.on i).1,(c.on i).2,smul_smul,div_mul_cancel₀ _ n]

lemma translated {x z : P} {r : ℝ} (e : z-y=r • (x-y)) (o : P) :
    (z-o)-(y-o)=r • ((x-o)-(y-o)) := by simpa only [sub_sub_sub_cancel_right] using e

end GreenChanges
end

/- # Three simultaneous joins with collinear endpoints on each side are sparse -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze

variable {ι : Type} {X Z : ι → P} {y o : P} {s : ι → ℝ} {i j l : ι}

lemma axis_coupled (c : Cell X Z y s) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (u : lined X i j l) (v : lined Z i j l)
    (na : wedge (X i-o) (X j-o) ≠ 0) (nb : wedge (Z i-o) (Z j-o) ≠ 0) :
    X i ≠ Z i ∧ ∃ r : ℝ, GreenPivot.coupled (fromLine o X i j l) (fromLine o Z i j l) r⁻¹ ∧
      Z i-y=r • (X i-y) := by
  obtain ⟨r,nr,_,ez⟩ := cell_ratio c i
  obtain ⟨m,_,nm,eb⟩ := cell_ratio c j
  have n : X i ≠ Z i := by
    intro w
    have e := (c.on i).1
    rw [w,sub_self,smul_zero] at e
    exact (swap_cell c).apart ij (sub_eq_zero.mp e)
  obtain ⟨h,g,ep⟩ := atLine_eq c.distinct u il jl y
  obtain ⟨h',g',eq⟩ := atLine_eq (swap_cell c).distinct v il jl y
  have rate := carrier_weights ez eb ep eq (c.on.col l) (c.sep i j ij) h h'
  refine ⟨n,r,dual_frame na nb (translated ez o) (translated eb o) ?_ nm nr g g' rate,ez⟩
  simpa only [sub_sub_sub_cancel_right] using c.sep i j ij


variable {ι I : Type} {A : Finset P} {S T : Finset I}
    {x z : I → ι → P} {y : I → P} {s d : I → ι → ℝ}
    {n k K C : ℕ} {i j l : ι}

lemma tab_maps (g : Table A S x z y s) (i : ι) :
    ∃ B D : P → ι → P, ∀ h ∈ S, B (x h i) = x h ∧ D (z h i)=z h := by
  have a (p) (hp : p ∈ S.image fun a => x a i) :
      ∃ w ∈ S, x w i=p := mem_image.mp hp
  have b (p) (hp : p ∈ S.image fun a => z a i) :
      ∃ w ∈ S, z w i=p := mem_image.mp hp
  by_cases ne : S.Nonempty
  · have _ : Nonempty I := ⟨ne.choose⟩
    choose! f hf e using a
    choose! u hu t using b
    refine ⟨x ∘ f,z ∘ u,?_⟩
    intro w hw
    have vx : x w i ∈ S.image fun a => x a i := mem_image_of_mem _ hw
    have vz : z w i ∈ S.image fun a => z a i := mem_image_of_mem _ hw
    exact ⟨g.sameX _ (hf _ vx) _ hw i (e _ vx),g.sameZ _ (hu _ vz) _ hw i (t _ vz)⟩
  exact ⟨0,0,fun h hh => (ne ⟨h,hh⟩).elim⟩

lemma axis_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ {I ι : Type} {A : Finset P} {n : ℕ} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s → i ≠ j → i ≠ l → j ≠ l →
      (∀ a ∈ S, lined (x a) i j l ∧ lined (z a) i j l) → C*S.card < n^2 := by
  obtain ⟨N,h⟩ := sparse_dual k C hk hc
  refine ⟨N,?_⟩
  intro I ι A n S x z y s i j l big an cap g ij il jl line
  obtain ⟨B,D,w⟩ := tab_maps g i
  obtain ⟨o,good⟩ := good_origin A
  let f (a : I) := (x a i,z a i)
  have inj : Set.InjOn f (↑S : Set I) := fun _ p _ q e =>
    g.pair _ p _ q (g.sameX _ p _ q i (Prod.mk.inj e).1) (g.sameZ _ p _ q i (Prod.mk.inj e).2)
  have sub : S.image f ⊆ A ×ˢ A := image_subset_iff.mpr fun _ p =>
    mem_product.mpr ⟨g.mx _ p i,g.mz _ p i⟩
  rw [← card_image_of_injOn inj]
  refine h _ big A _ an cap sub (fun p => fromLine o (B p) i j l)
    (fun p => fromLine o (D p) i j l) ?_
  intro p q hp
  obtain ⟨a,ha,e⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [(w _ ha).1,(w _ ha).2]
  have c := g.cell a ha
  have vx := good _ (g.mx _ ha i) _ (g.mx _ ha j) (c.distinct.ne ij)
  have vz := good _ (g.mz _ ha i) _ (g.mz _ ha j) ((swap_cell c).distinct.ne ij)
  obtain ⟨ne,r,fr,eq⟩ := axis_coupled c ij il jl (line _ ha).1 (line _ ha).2 vx vz
  exact ⟨ne,r,fr,_,g.my _ ha,eq⟩


end GreenChanges
end

/- # Separating the row geometry from the cap on the full point set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze

variable {ι I : Type} {A : Finset P} {S T : Finset I}
    {x z : I → ι → P} {y : I → P} {s d : I → ι → ℝ}
    {n k K C : ℕ} {i j l : ι}

variable {J : Type} {anchors : J → ι → P} [Fintype ι]

-- Adapted from CongressionalInsights. Assume Room on the actual rows, independently of the cap.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8518-L8587
omit [Fintype ι] in
lemma room_row (o : Table A S x z y s) (rooms : ∀ a ∈ S, Room (x a))
    {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) (w : ι → P) :
    ∃ r t : ι, r ≠ t ∧ ∃ f : ℝ, f ≠ 0 ∧
      2*K * ((sectionAt S x w).filter fun a => ¬ s a r = f * s a t).card ≤ n := by
  let T := sectionAt S x w
  have sub : T ⊆ S := fun _ h => (row_mem.mp h).1
  have same : ∀ a ∈ T, x a = w := fun _ h => (row_mem.mp h).2
  by_cases tiny : 2*K*T.card ≤ n
  · exact ⟨i,j,ij,1,one_ne_zero,(Nat.mul_le_mul_left _ (card_filter_le ..)).trans tiny⟩
  have piv : determines T y := by
    intro F hF vant
    by_contra nz
    exact tiny (av.few le_rfl F nz hF y (section_inj o w)
      (fun _ ha => my _ (sub ha)) vant)
  have ne : T.Nonempty := by
    by_contra! e
    simp [e] at tiny
  obtain ⟨a,ha⟩ := ne
  have hwa := same a ha
  have room : Room w := by
    rw [← hwa]
    exact rooms a (sub ha)
  obtain ⟨r,t,rt,f,nf,Q,nq,qd,holds⟩ :=
    row_theorem ⟨a,ha⟩ room piv same (fun b hb => pre b (sub hb))
      (fun b hb => o.cell b (sub hb)) i j l ij il jl (hwa ▸ ok a (sub ha))
  refine ⟨r,t,rt,f,nf,?_⟩
  apply av.few le_rfl Q nq (qd.trans (by omega)) y
    ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
  · exact fun a ha => my a (sub (mem_filter.mp ha).1)
  intro b hb
  exact not_ne_iff.mp fun e => (mem_filter.mp hb).2 (holds b (mem_filter.mp hb).1 e)

lemma room_rows (o : Table A S x z y s) (rooms : ∀ a ∈ S, Room (x a)) (hn : 0 < n) (an : A.card ≤ n)
    (dense : n^2 ≤ K * S.card) {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) :
    ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ (2*K) * Fintype.card (ι × ι) * T.card ∧
      ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  choose r t rt f nf hit using room_row o rooms av my pre i j l ij il jl ok
  let keep := fun a => s a (r (x a)) = f (x a) * s a (t (x a))
  have ds : n^2 ≤ 2*K * (S.filter keep).card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    apply le_trans _ (hit w)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro a ha
    obtain ⟨h,fail⟩ := mem_filter.mp ha
    have e : x a = w := (row_mem.mp h).2
    exact mem_filter.mpr ⟨h,by simpa only [keep,e] using fail⟩
  obtain ⟨⟨u,v⟩,T,ts,mass,h⟩ :=
    color (fun a => (r (x a),t (x a))) hn ds
  obtain ⟨a,ha⟩ := dense_nonempty hn mass
  have diff : u ≠ v := by
    have e := h a ha
    rw [← show r (x a) = u from congrArg Prod.fst e,← show t (x a) = v from congrArg Prod.snd e]
    exact rt _
  refine ⟨u,v,diff,T,ts.trans (filter_subset ..),mass,f,nf,?_⟩
  intro b hb
  obtain ⟨eu,ev⟩ := Prod.mk.inj (h b hb)
  rw [← eu,← ev]
  exact (mem_filter.mp (ts hb)).2

-- Adapted from CongressionalInsights for the independent Room condition.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8589-L8640
theorem room_ratio (ι : Type) [Fintype ι]
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (C : ℕ) (hc : 0 < C) :
    ∃ D L B : ℕ, 0 < L ∧ 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      0 < n → A.card ≤ n → ∀ {X Y : Finset P}, avoids X n L D →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → (∀ a ∈ S, Room (x a)) → n^2 ≤ C * S.card →
      ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧
        ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  obtain ⟨M,select⟩ := prepare ι
  obtain ⟨d,exception⟩ := exceptional_curve (Fin M) i
  have pos := budget_pos M C hc
  have pc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨max 6 d,4*budget M C,rowCost ι M C,by positivity,?_,?_⟩
  · rw [rowCost,Fintype.card_prod]
    positivity
  intro I n A S x z y s hn an X Y av ay mx my o rooms ds
  obtain ⟨R,rs,dr,g,pre⟩ := select hn x z ds ((o.xn i).trans an) ((o.zn i).trans an)
    o.pair (fun a ha => (o.cell a ha).on.perspective)
  obtain ⟨F,nf,sf,van⟩ := exception g
  obtain ⟨T,tr,dt,ok⟩ := remove_first (anchors := g) (o.sub rs) an i dr av (fun _ h => mx _ (rs h)) F nf
    (sf.trans (le_max_right ..)) van
  have dbl : 2 * (2 * budget M C) = 4 * budget M C := by ring
  obtain ⟨r,t,rt,U,ut,du,f,nf',eq⟩ :=
    room_rows (o.sub (tr.trans rs)) (fun _ q => rooms _ (rs (tr q))) hn an dt
      (by rw [dbl]; exact ay : avoids Y n (2*(2*budget M C)) 6)
      (fun _ h => my _ (rs (tr h)))
      (fun _ h => pre _ (tr h)) i j l ij il jl ok
  rw [dbl] at du
  exact ⟨r,t,rt,U,ut.trans (tr.trans rs),du,f,nf',eq⟩

theorem room_sparse (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) :
    ∃ d L N : ℕ, 0 < L ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → ∀ {X Y : Finset P}, avoids X n L d →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → (∀ a ∈ S, Room (x a)) → K*S.card < n^2 := by
  obtain ⟨d,L,B,lp,bp,force⟩ := room_ratio ι i j l ij il jl K hK
  have cp : 0 < colCost B * 3 := by unfold colCost; positivity
  obtain ⟨M,small⟩ := Spatial.agreement_sparse k (colCost B * 3) hk cp
  refine ⟨d,L,M + colCost B * k + 1,lp,?_⟩
  intro I n A S x z y s hn an cap X Y ax ay mx my o rooms
  have h : 0 < n := by omega
  by_contra! dense
  obtain ⟨i,j,ij,T,ts,dt,f,_,eq⟩ := force h an ax ay mx my o rooms dense
  obtain ⟨U,ut,du,g,gg⟩ :=
    paired_ratios (o.sub ts) h an cap (by omega) dt i j ij f eq
  obtain ⟨u,v,nu,nv,bound⟩ :=
    separate (o.sub (ut.trans ts)) h du i j ij f g (fun a ha => eq a (ut ha)) gg
  exact bound.not_gt (small n (by omega) A an cap u v (fun p _ => nu p) (fun p _ => nv p))

-- Adapted from CongressionalInsights. Use room_sparse for arbitrary cap.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8712-L8732
theorem room_endpoint (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) :
    ∃ d B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s → (∀ a ∈ S, Room (x a)) → n^2 ≤ K*S.card →
      Held S (fun a => x a i) n B d ∨ Held S y n B 6 := by
  obtain ⟨d,L,N,lp,few⟩ := room_sparse ι k (2*(2*K)) i j l ij il jl hk (by omega)
  refine ⟨d,max (L*(2*K)*2^d) (L*(2*(2*K))*2^6),N,lt_max_of_lt_left (by positivity),?_⟩
  intro I n A S x z y s hn an cap o rooms mass
  let p := fun a => x a i
  obtain ⟨X,U,us,du,hx,mx⟩ := keep_heavy p an (fun _ h => o.mx _ h i) mass
  by_cases ax : avoids X n L d
  · obtain ⟨Y,V,vu,dv,hy,my⟩ := keep_heavy y an (o.sub us).my du
    have ay : ¬ avoids Y n L 6 := fun e =>
      dv.not_gt (few hn an cap ax e (fun _ h => mx _ (vu h)) my (o.sub (vu.trans us))
        (fun _ z => rooms _ (us (vu z))))
    obtain ⟨G,gd,T,tu,dt,reg⟩ := (held_of_fail hy ay).enlarge (le_max_right
      (L*(2*K)*2^d) _) le_rfl
    exact Or.inr ⟨G,gd,T,tu.trans us,dt,reg⟩
  exact Or.inl ((held_of_fail hx ax).enlarge (le_max_left ..) le_rfl)


end GreenChanges
end

/- # Finding three common slots when each tuple has few points off one line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze

variable {ι : Type} {X Z : ι → P} {y o : P} {s : ι → ℝ} {i j l : ι}

lemma five [Fintype ι] (size : 7 ≤ Fintype.card ι)
    (inj : Function.Injective X) (h : ¬Room X) :
    ∃ B : Finset ι, Fintype.card ι ≤ B.card+2 ∧
      ∀ i ∈ B, ∀ j ∈ B, ∀ l ∈ B, i ≠ j → lined X i j l := by
  have large : 3 < (univ : Finset ι).card := by rw [card_univ];omega
  obtain ⟨i,j,ne,few⟩ :
      ∃ i j, i ≠ j ∧ (univ.filter fun p => value (sec X i j) (X p) ≠ 0).card ≤ 2 := by
    by_contra! e
    apply h
    constructor
    · obtain ⟨i,j,a,b,_,_,_,_,ij,ia,ib,ja,jb,ab⟩ := three_lt_card_iff.mp large
      exact ⟨i,j,a,b,ij,ia,ib,ja,jb,ab⟩
    intro i j ij
    obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := two_lt_card.mp (e i j ij)
    exact ⟨p,q,r,pq,pr,qr,(mem_filter.mp hp).2,(mem_filter.mp hq).2,(mem_filter.mp hr).2⟩
  let B := univ.filter fun p => value (sec X i j) (X p)=0
  have f : B.card + (univ.filter fun p => value (sec X i j) (X p) ≠ 0).card =
      Fintype.card ι := (card_filter_add_card_filter_not ..).trans card_univ
  have mem (p) (hp : p ∈ B) : X p ∈ line[ℝ,X i,X j] := by
    have g := (mem_filter.mp hp).2
    rw [sec,edge_value] at g
    obtain ⟨r,k⟩ := det_line (inj.ne ne) g
    rw [k]
    exact affine_mem ..
  refine ⟨B,by omega,?_⟩
  intro p hp q hq r hr pq
  have e : line[ℝ,X q,X p]=line[ℝ,X i,X j] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (mem q hq) (mem p hp) (inj.ne pq.symm)
  exact of_line (show X r ∈ line[ℝ,X q,X p] by rw [e];exact mem _ hr)

lemma common_three [Fintype ι] (size : 7 ≤ Fintype.card ι)
    (c : Cell X Z y s) (h : ¬Room X) (g : ¬Room Z) :
    ∃ i j l : ι, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ lined X i j l ∧ lined Z i j l := by
  obtain ⟨B,b,f⟩ := five size c.distinct h
  obtain ⟨D,d,t⟩ := five size (swap_cell c).distinct g
  have eq := card_union_add_card_inter B D
  have l := card_le_univ (B ∪ D)
  obtain ⟨i,hi,j,hj,u,hu,ij,iu,ju⟩ := two_lt_card.mp (show 2 < (B ∩ D).card by omega)
  obtain ⟨a,w⟩ := mem_inter.mp hi
  obtain ⟨p,q⟩ := mem_inter.mp hj
  obtain ⟨r,z⟩ := mem_inter.mp hu
  exact ⟨i,j,u,ij,iu,ju,f _ a _ p _ r ij,t _ w _ q _ z ij⟩

end GreenChanges
end

/- # Seven simultaneous endpoint changes force a controlled original role -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze

variable {I : Type} {A : Finset P} {S T : Finset I}
    {x z : I → Fin 7 → P} {y : I → P} {s d : I → Fin 7 → ℝ}
    {n k K C : ℕ}

lemma bad_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ {I : Type} {A : Finset P} {n : ℕ} {S : Finset I}
      {x z : I → Fin 7 → P} {y : I → P} {s : I → Fin 7 → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s →
      (∀ a ∈ S, ¬Room (x a) ∧ ¬Room (z a)) → C*S.card < n^2 := by
  let B := Fin 7 × Fin 7 × Fin 7
  have b : 0 < Fintype.card B := Fintype.card_pos
  obtain ⟨N,h⟩ := axis_sparse k (C*Fintype.card B) hk (Nat.mul_pos hc b)
  refine ⟨N+1,?_⟩
  intro I A n S x z y s big le cap o w
  have own (a) (ha : a ∈ S) : ∃ t : B, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      lined (x a) t.1 t.2.1 t.2.2 ∧ lined (z a) t.1 t.2.1 t.2.2 := by
    obtain ⟨i,j,l,f⟩ := common_three (by simp) (o.cell _ ha) (w _ ha).1 (w _ ha).2
    exact ⟨(i,j,l),f⟩
  choose! f hf using own
  by_contra! mass
  obtain ⟨t,U,us,du,u⟩ := color f (by omega) mass
  obtain ⟨a,ha⟩ := dense_nonempty (by omega) du
  have q := hf a (us ha)
  rw [u a ha] at q
  apply du.not_gt
  apply h (by omega) le cap (o.sub us) q.1 q.2.1 q.2.2.1
  intro b hb
  rw [← u b hb]
  exact (hf _ (us hb)).2.2.2

def heldRole (S : Finset I) (x z : I → Fin 7 → P) (y : I → P) (n B D : ℕ) :=
  Held S (fun a => x a 0) n B D ∨ Held S (fun a => z a 0) n B D ∨ Held S y n B 6

/-- The number of simultaneous changes is independent of the ambient cap. -/
theorem seven (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ D B N : ℕ, 0 < B ∧ ∀ {I : Type} {A : Finset P} {n : ℕ} {S : Finset I}
      {x z : I → Fin 7 → P} {y : I → P} {s d : I → Fin 7 → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s → Table A S z x y d →
      n^2 ≤ C*S.card → heldRole S x z y n B D := by
  obtain ⟨D,B,N,bp,h⟩ := room_endpoint (Fin 7) k (3*C) 0 1 2
    (by decide) (by decide) (by decide) hk (by positivity)
  obtain ⟨M,small⟩ := bad_sparse k (3*C) hk (by positivity)
  refine ⟨D,B,N+M,bp,?_⟩
  intro I A n S x z y s d big le cap o f dense
  let X := S.filter fun a => Room (x a)
  let Z := S.filter fun a => Room (z a)
  let U := S.filter fun a => ¬Room (x a) ∧ ¬Room (z a)
  have xs : X ⊆ S := filter_subset ..
  have zs : Z ⊆ S := filter_subset ..
  have us : U ⊆ S := filter_subset ..
  have tiny := small (show M ≤ n by omega) le cap (o.sub us) (fun _ q => (mem_filter.mp q).2)
  by_cases a : n^2 ≤ 3*C*X.card
  · rcases h (by omega) le cap (o.sub xs) (fun _ q => (mem_filter.mp q).2) a with e|e
    · exact .inl (retained xs e)
    exact .inr (.inr (retained xs e))
  have b : n^2 ≤ 3*C*Z.card := by
    have cover : S ⊆ X ∪ (Z ∪ U) := by
      intro i hi
      simp only [X,Z,U,mem_union,mem_filter]
      tauto
    have count := (card_le_card cover).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le ..) _))
    linarith only [Nat.mul_le_mul_left C count,lt_of_not_ge a,tiny,dense]
  rcases h (by omega) le cap (f.sub zs) (fun _ q => (mem_filter.mp q).2) b with e|e
  · exact .inr (.inl (retained zs e))
  exact .inr (.inr (retained zs e))


end GreenChanges
end

/- # Representations of one incidence pattern with the same pivot labels -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf Line)
open GreenRecords GreenFreeze

abbrev Label (m : ℕ) := Fin m × Fin m × Fin m
abbrev Mask (m : ℕ) := Finset (Label m)

def record {m : ℕ} (x p z : Fin m → P) (a : Label m) : Triple :=
  (x a.1,p a.2.1,z a.2.2)

structure Copy (k m : ℕ) (p : Fin m → P) (M : Mask m) where
  x : Fin m → P
  z : Fin m → P
  A : Finset P
  L : Latin
  planar : Planar A k L
  size : A.card ≤ m
  placed : ∀ a ∈ M, record x p z a ∈ L.T
  row : ∀ a ∈ M, ∀ b ∈ M, x a.1=x b.1 → a.1=b.1
  column : ∀ a ∈ M, ∀ b ∈ M, z a.2.2=z b.2.2 → a.2.2=b.2.2
  inj : Set.InjOn (record x p z) (↑M : Set (Label m))

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

def Copy.entry (c : Copy k m p M) := record c.x p c.z

def Copy.rows (c : Copy k m p M) := M.image c.entry

lemma Copy.allow (c : Copy k m p M) : c.rows ⊆ c.L.T := image_subset_iff.mpr c.placed

lemma Copy.count (c : Copy k m p M) : c.rows.card = M.card := card_image_of_injOn c.inj

def Copy.allLines (c : Copy k m p M) := c.rows.image lineOf

lemma Copy.line_count (c : Copy k m p M) : c.allLines.card ≤ m^2 := by
  apply card_image_le.trans
  have sup := (triples.of_table c.planar c.allow).support
  exact (GreenSweep.sup_count c.allow sup).trans (Nat.pow_le_pow_left c.size 2)

abbrev SevenCopies (k m : ℕ) (p : Fin m → P) (M : Mask m) := Fin 7 → Copy k m p M

def sites (R : SevenCopies k m p M) : Finset P := univ.biUnion fun i => (R i).A

lemma sites_count (R : SevenCopies k m p M) : (sites R).card ≤ 7*m := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (univ : Finset (Fin 7)) (fun i => (R i).A.card) m
    (fun i _ => (R i).size)

lemma sites_cap (R : SevenCopies k m p M) : Capped (sites R) (7*k) := by
  intro B bs b v h
  let I (i : Fin 7) := B ∩ (R i).A
  have sub : B ⊆ univ.biUnion I := by
    intro x hx
    obtain ⟨i,u,g⟩ := mem_biUnion.mp (bs hx)
    exact mem_biUnion.mpr ⟨i,u,mem_inter.mpr ⟨hx,g⟩⟩
  have cnt (i : Fin 7) : (I i).card ≤ k :=
    capped_of_green (R i).planar.cap _ inter_subset_right b v
      (fun x hx => h _ (mem_inter.mp hx).1)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (univ : Finset (Fin 7)) (fun i => (I i).card) k (fun i _ => cnt i)

end GreenChanges
end

/- # Simultaneously evaluating one pattern in seven realizations -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

def XC (R : SevenCopies k m p M) (a : Label m) (i : Fin 7) := (R i).x a.1
def ZC (R : SevenCopies k m p M) (a : Label m) (i : Fin 7) := (R i).z a.2.2
def YC (p : Fin m → P) (a : Label m) := p a.2.1

def distinctCarriers (R : SevenCopies k m p M) :=
  ∀ a ∈ M, ∀ i j, i ≠ j → lineOf ((R i).entry a) ≠ lineOf ((R j).entry a)

-- As in GreenBlocks.move_tables, now over seven separate configurations.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L9163-L9240
lemma copy_tables (R : SevenCopies k m p M) (sep : distinctCarriers R) :
    ∃ s t : Label m → Fin 7 → ℝ,
      Table (sites R) M (XC R) (ZC R) (YC p) s ∧
      Table (sites R) M (ZC R) (XC R) (YC p) t := by
  let X := XC R
  let Z := ZC R
  let Y := YC p
  have data (a : Label m) (ha : a ∈ M) (i : Fin 7) :
      X a i ∈ sites R ∧ Z a i ∈ sites R ∧ Y a ∈ sites R ∧
      X a i ≠ Y a ∧ Z a i ≠ Y a ∧ Y a ∈ line[ℝ,Z a i,X a i] := by
    have le : (R i).A ⊆ sites R := subset_biUnion_of_mem (fun j => (R j).A) (mem_univ i)
    obtain ⟨x,z,y,w⟩ := fan_data (R i).planar ((R i).placed _ ha)
    exact ⟨le x,le z,le y,w⟩
  have scalar (a : Label m) (ha : a ∈ M) (i : Fin 7) :
      ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧
      X a i-Y a=(1-s) • (X a i-Z a i) ∧ Z a i-Y a=(-s) • (X a i-Z a i) := by
    obtain ⟨_,_,_,x,z,q⟩ := data _ ha i
    exact coefficient x z q
  choose! s hs using scalar
  let c := R 0
  have ve (a) (ha : a ∈ M) : (X a 0,Y a,Z a 0) ∈ c.L.T := c.placed a ha
  have table : Table (sites R) M X Z Y s := by
    refine ⟨fun _ h i => (data _ h i).1,fun _ h i => (data _ h i).2.1,
      fun _ h => (data _ h 0).2.2.1,?_,?_,?_,?_,?_⟩
    · intro a ha
      refine ⟨fun i => (hs _ ha i).2.2,fun i => (hs _ ha i).1,fun i => (hs _ ha i).2.1,?_⟩
      intro i j ij
      exact distinct_fan (data _ ha i).2.2.2.1 (data _ ha j).2.2.2.1 (sep a ha i j ij)
    · intro a ha b hb i e
      exact funext fun j => congrArg (R j).x ((R i).row _ ha _ hb e)
    · intro a ha b hb i e
      exact funext fun j => congrArg (R j).z ((R i).column _ ha _ hb e)
    · intro a ha b hb dx dz
      apply c.inj ha hb
      exact xz_inj c.allow (mem_image_of_mem c.entry ha) (mem_image_of_mem c.entry hb)
        (congrFun dx 0) (congrFun dz 0)
    intro a ha b hb dx dy
    have ex := congrFun dx 0
    have f := ve _ ha
    rw [ex,dy] at f
    exact c.inj ha hb (Prod.ext ex (Prod.ext dy (c.L.xy _ _ _ _ f (ve _ hb))))
  refine ⟨s,fun a i => 1-s a i,table,table.mz,table.mx,table.my,
    fun _ h => swap_cell (table.cell _ h),table.sameZ,table.sameX,
    fun _ ha _ hb ez ex => table.pair _ ha _ hb ex ez,?_⟩
  intro a ha b hb dz dy
  change Y a=Y b at dy
  have ez : Z a 0=Z b 0 := congrFun dz 0
  have f := ve _ ha
  rw [ez,dy] at f
  exact c.inj ha hb (Prod.ext (c.L.yz _ _ _ _ f (ve _ hb)) (Prod.ext dy ez))

end GreenChanges
end

/- # Capturing complete records of the first realization -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

lemma copy_bound (c : Copy k m p M) (d : m^2 ≤ C*M.card) :
    m^2 ≤ C*c.A.card^2 ∧ m ≤ C*c.A.card := by
  rw [← c.count] at d
  have v := d.trans (Nat.mul_le_mul_left _
    (GreenSweep.sup_count c.allow (triples.of_table c.planar c.allow).support))
  refine ⟨v,?_⟩
  rcases Nat.eq_zero_or_pos m with e|pos
  · omega
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← sq,mul_assoc]
  rw [sq c.A.card] at v
  exact v.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c.size))

def onRecord (t : Triple) (x : P) := x=t.1 ∨ x=t.2.1 ∨ x=t.2.2

lemma held_contact (c : Copy k m p M) {B D : ℕ} (pos : 0 < m)
    (f : Label m → P) (mem : ∀ a ∈ M, onRecord (c.entry a) (f a))
    (h : Held M f (7*m) B D) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧
      c.A.card^2 ≤ B*(incident c.rows (GreenRect.zerosIn c.A F)).card := by
  obtain ⟨F,u,S,sm,num,z⟩ := h
  obtain ⟨i,hi⟩ := dense_nonempty (show 0 < 7*m by omega) num
  refine ⟨F,regular_ne (z i hi),u,?_⟩
  apply ((Nat.pow_le_pow_left (show c.A.card ≤ 7*m from c.size.trans (by omega)) 2).trans num).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn c.entry _ (c.inj.mono (coe_subset.mpr sm))
  intro a ha
  have g : c.entry a ∈ c.rows := mem_image_of_mem c.entry (sm ha)
  have w := (z a ha).1
  obtain ⟨x,y,t⟩ := valid_all c.planar (c.allow g)
  apply mem_filter.mpr
  refine ⟨g,?_⟩
  rcases mem a (sm ha) with e|e|e <;> rw [e] at w
  · exact .inl (mem_filter.mpr ⟨x,w⟩)
  · exact .inr (.inl (mem_filter.mpr ⟨y,w⟩))
  exact .inr (.inr (mem_filter.mpr ⟨t,w⟩))

lemma contact (R : SevenCopies k m p M) {B D : ℕ} (pos : 0 < m)
    (h : heldRole M (XC R) (ZC R) (YC p) (7*m) B D) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ max D 6 ∧
      (R 0).A.card^2 ≤ B*(incident (R 0).rows (GreenRect.zerosIn (R 0).A F)).card := by
  rcases h with a|a|a
  · exact held_contact (R 0) pos _ (fun _ _ => .inl rfl) (a.enlarge le_rfl (le_max_left ..))
  · exact held_contact (R 0) pos _ (fun _ _ => .inr (.inr rfl)) (a.enlarge le_rfl (le_max_left ..))
  exact held_contact (R 0) pos _ (fun _ _ => .inr (.inl rfl)) (a.enlarge le_rfl (le_max_right ..))

def richCopy (T : Finset Triple) (m K : ℕ) :=
  ∃ F, trueCubic F ∧ m^2 ≤ K*(GreenRecords.hits T F).card

theorem seven_cubic (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {m : ℕ} {p : Fin m → P} {M : Mask m} (R : SevenCopies k m p M),
      N ≤ m → m^2 ≤ C*M.card → distinctCarriers R → richCopy (R 0).rows m K := by
  obtain ⟨D,B,N,bp,h⟩ := seven (7*k) (49*C) (by positivity) (by positivity)
  obtain ⟨H,U,hp,v⟩ := selected_capture k B (curveBound k (max D 6)+1) hk bp (by positivity)
  refine ⟨C*H,N+C*U+1,by positivity,?_⟩
  intro m p M R big d sep
  obtain ⟨s,t,o,q⟩ := copy_tables R sep
  have dn : (7*m)^2 ≤ 49*C*M.card := by nlinarith only [d]
  have held := h (by omega) (sites_count R) (sites_cap R) o q dn
  obtain ⟨F,nf,fd,a⟩ := contact R (by omega) held
  let c := R 0
  obtain ⟨w,z⟩ := copy_bound c d
  have b : U ≤ c.A.card := Nat.le_of_mul_le_mul_left (le_trans
    (show C*U ≤ m by omega) z) hc
  have xs : GreenRect.zerosIn c.A F ⊆ c.A := filter_subset ..
  have bc := curve_partitions (capped_of_green c.planar.cap) xs nf fd (fun _ y => (mem_filter.mp y).2)
  obtain ⟨G,ir,y⟩ := v b c.planar.cap (triples.of_table c.planar c.allow) a
    (bc.mono Subset.rfl (Nat.le_succ _)) xs
  refine ⟨G,ir,?_⟩
  rw [mul_assoc]
  exact w.trans (Nat.mul_le_mul_left C (y.trans (Nat.mul_le_mul_left H
    (card_le_card (filter_subset_filter _ (filter_subset ..))))))


end GreenChanges
end

/- # A finite list of lines hitting all exceptional realizations of one pattern -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

/-- Either a small set meets every admissible configuration, or some
specified number of admissible configurations have disjoint supports. -/
lemma matching {α β : Type} (ok : α → Prop) (lines : α → Finset β) (m : ℕ)
    (bound : ∀ a, (lines a).card ≤ m) (n : ℕ) :
    (∃ Q : Finset β, Q.card ≤ n*m ∧ ∀ a, ok a → ∃ w ∈ lines a, w ∈ Q) ∨
    (∃ f : Fin n → α, (∀ i, ok (f i)) ∧ ∀ i j, i ≠ j → Disjoint (lines (f i)) (lines (f j))) := by
  induction n with
  | zero => exact .inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases ih with ⟨Q,s,h⟩|⟨f,good,dis⟩
    · exact .inl ⟨Q,s.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),h⟩
    let Q := univ.biUnion fun i => lines (f i)
    by_cases h : ∀ a, ok a → ∃ w ∈ lines a, w ∈ Q
    · refine .inl ⟨Q,?_,h⟩
      have u : Q.card ≤ n*m := by
        apply card_biUnion_le.trans
        simpa using sum_le_card_nsmul (univ : Finset (Fin n)) (fun i => (lines (f i)).card) m
          (fun i _ => bound _)
      exact u.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    push Not at h
    obtain ⟨a,p,r⟩ := h
    have d (i : Fin n) : Disjoint (lines a) (lines (f i)) :=
      disjoint_left.mpr fun w u v => r w u (mem_biUnion.mpr ⟨i,mem_univ _,v⟩)
    refine .inr ⟨Fin.cons a f,?_,?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨p,fun i => by simpa using good i⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun ne => (ne rfl).elim
    · rename_i j
      intro _
      simpa using d j
    · rename_i i
      intro _
      simpa using (d i).symm
    rename_i i j
    simpa using dis i j

def obstruction (C K : ℕ) (u : Copy k m p M) :=
  m^2 ≤ C*M.card ∧ ¬ richCopy u.rows m K

def uniformCopies (k C K m : ℕ) :=
  ∀ {p : Fin m → P} {M : Mask m} (R : SevenCopies k m p M),
    m^2 ≤ C*M.card → distinctCarriers R → richCopy (R 0).rows m K

lemma line_list (p : Fin m → P) (M : Mask m) (imp : uniformCopies k C K m) :
    ∃ Q : Finset Line, Q.card ≤ 7*m^2 ∧
      ∀ a : Copy k m p M, obstruction C K a → ∃ t ∈ a.rows, lineOf t ∈ Q := by
  rcases matching (obstruction C K (k:=k) (p:=p) (M:=M)) Copy.allLines (m^2)
      Copy.line_count 7 with ⟨Q,s,h⟩|⟨R,g,d⟩
  · refine ⟨Q,s,?_⟩
    intro a v
    obtain ⟨l,u,w⟩ := h a v
    obtain ⟨t,tv,rfl⟩ := mem_image.mp u
    exact ⟨t,tv,w⟩
  apply False.elim
  apply (g 0).2
  apply imp R (g 0).1
  intro t ht i j ij e
  have v (l) : lineOf ((R l).entry t) ∈ (R l).allLines :=
    mem_image_of_mem _ (mem_image_of_mem _ ht)
  exact disjoint_left.mp (d i j ij) (v i) (e.symm ▸ v j)

end GreenChanges
end

/- # A common list of exceptional lines for all incidence patterns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}


lemma named_copy (hm : 0 < m) (size : A.card ≤ m) (o : Planar A k L) (sub : T ⊆ L.T)
    (fixed : ∀ t ∈ T, ∃ i, p i=t.2.1) :
    ∃ (M : Mask m) (u : Copy k m p M), u.rows=T := by
  obtain ⟨i,x,recov⟩ := names hm size
  let _ : NeZero m := ⟨hm.ne'⟩
  choose! j jp using fixed
  let f (t : Triple) : Label m := (i t.1,j t,i t.2.2)
  let M := T.image f
  let g := record x p x
  have gf (t) (ht : t ∈ T) : g (f t)=t := by
    obtain ⟨a,_,b⟩ := valid_all o (sub ht)
    simp only [g,f,record,recov _ a,jp t ht,recov _ b]
  have fg (a) (ha : a ∈ M) : f (g a)=a := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    rw [gf t ht]
  have valid (a) (ha : a ∈ M) : g a ∈ T := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    rw [gf t ht]
    exact ht
  have row (a) (ha : a ∈ M) (b) (hb : b ∈ M) (e : x a.1=x b.1) : a.1=b.1 :=
    (congrArg Prod.fst (fg a ha)).symm.trans ((congrArg i e).trans (congrArg Prod.fst (fg b hb)))
  have col (a) (ha : a ∈ M) (b) (hb : b ∈ M) (e : x a.2.2=x b.2.2) : a.2.2=b.2.2 :=
    (congrArg (fun t : Label m => t.2.2) (fg a ha)).symm.trans
      ((congrArg i e).trans (congrArg (fun t : Label m => t.2.2) (fg b hb)))
  have inj : Set.InjOn g (↑M : Set (Label m)) :=
    fun a ha b hb e => (fg a ha).symm.trans ((congrArg f e).trans (fg b hb))
  refine ⟨M,⟨x,x,A,L,o,size,fun a ha => sub (valid a ha),row,col,inj⟩,?_⟩
  change M.image g=T
  apply Subset.antisymm (image_subset_iff.mpr valid)
  exact fun t ht => mem_image.mpr ⟨f t,mem_image_of_mem f ht,gf t ht⟩

def lineBound (m : ℕ) := Fintype.card (Mask m)*(7*m^2)

def fixedAt (T : Finset Triple) (B : Finset P) := ∀ t ∈ T, t.2.1 ∈ B

lemma universal_lines {B : Finset P} (hm : 0 < m) (bp : B.card ≤ m)
    (imp : uniformCopies k C K m) :
    ∃ Q : Finset Line, Q.card ≤ lineBound m ∧
      ∀ {A : Finset P} {L : Latin} {T : Finset Triple}, A.card ≤ m → Planar A k L →
        T ⊆ L.T → fixedAt T B → (∀ t ∈ T, lineOf t ∉ Q) →
        m^2 ≤ C*T.card → richCopy T m K := by
  obtain ⟨i,p,hp⟩ := names hm bp
  choose Q sz u using fun M : Mask m => line_list p M imp
  refine ⟨univ.biUnion Q,?_,?_⟩
  · apply card_biUnion_le.trans
    simpa only [card_univ,smul_eq_mul,lineBound] using
      sum_le_card_nsmul univ (fun M => (Q M).card) (7*m^2) (fun M _ => sz M)
  intro A L T h o sub f avoid den
  obtain ⟨M,a,rfl⟩ := named_copy (p:=p) hm h o sub (fun t ht => ⟨_,hp _ (f _ ht)⟩)
  by_contra fail
  rw [a.count] at den
  obtain ⟨t,ht,w⟩ := u M a ⟨den,fail⟩
  exact avoid _ ht (mem_biUnion.mpr ⟨M,mem_univ _,w⟩)

end GreenChanges
end

/- # Replacing exceptional lines with a finite set of points -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)
open OrchardRoots.Energy (onLine)
open GreenRect

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

    {Q : Finset Line} {B : Finset P} {t u : Triple} {x : P}

def crossing (l l' : Line) : P :=
  if h : ∃ x : P, x ∈ l ∧ x ∈ l' then h.choose else 0

def crossings (Q : Finset Line) := (Q ×ˢ Q).image fun t => crossing t.1 t.2

lemma count_crossings (Q : Finset Line) : (crossings Q).card ≤ Q.card^2 := by
  apply card_image_le.trans
  rw [card_product,sq]

lemma equal_lines (a : lineOf t ∈ Q) (b : lineOf u ∈ Q) (hx : x ∉ crossings Q)
    (ht : x ∈ lineOf t) (hu : x ∈ lineOf u) : lineOf t=lineOf u := by
  let c := crossing (lineOf t) (lineOf u)
  have hc : c ∈ crossings Q := mem_image.mpr
    ⟨(lineOf t,lineOf u),mem_product.mpr ⟨a,b⟩,rfl⟩
  have ne : x ≠ c := fun e => hx (e.symm ▸ hc)
  have p : ∃ y : P, y ∈ lineOf t ∧ y ∈ lineOf u := ⟨x,ht,hu⟩
  have u' : c ∈ lineOf t ∧ c ∈ lineOf u := by
    unfold c crossing
    rw [dif_pos p]
    exact p.choose_spec
  have line {v : Triple} (w : x ∈ lineOf v) (g : c ∈ lineOf v) :
      line[ℝ,x,c]=lineOf v := affineSpan_pair_eq_of_mem_of_mem_of_ne w g ne
  exact (line ht u'.1).symm.trans (line hu u'.2)

lemma bounded_star (o : Planar A k L) (sub : T ⊆ L.T)
    (w : ∀ t ∈ T, lineOf t ∈ Q) (hx : x ∉ crossings Q)
    (role : (∀ t ∈ T, t.1=x) ∨ (∀ t ∈ T, t.2.2=x)) : T.card ≤ k := by
  have mem (t) (ht : t ∈ T) : x ∈ lineOf t := by
    rcases role with q|q
    · rw [← q _ ht]
      exact left_mem_affineSpan_pair ..
    rw [← q _ ht]
    exact o.col _ (sub ht)
  rcases T.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  have line (t) (ht : t ∈ T) : lineOf t=lineOf a :=
    equal_lines (w _ ht) (w _ ha) hx (mem _ ht) (mem _ ha)
  have fixed (t) (ht : t ∈ T) : t.2.1 ∈ onLine A L (lineOf a) :=
    (o.first_two (sub ht) (line _ ht)).2
  apply le_trans _ (o.cap_line (lineOf a))
  rcases role with q|q
  · exact (card_le_card (show T ⊆ leftStar T x from fun t ht => mem_filter.mpr ⟨ht,q _ ht⟩)).trans
      (left_bound sub fixed x)
  exact (card_le_card (show T ⊆ rightStar T x from fun t ht => mem_filter.mpr ⟨ht,q _ ht⟩)).trans
    (right_bound sub fixed x)

def out (E : Finset P) (t : Triple) := t.1 ∉ E ∨ t.2.2 ∉ E

lemma crossing_bound (o : Planar A k L) (sub : T ⊆ L.T)
    (w : ∀ t ∈ T, lineOf t ∈ Q) (off : ∀ t ∈ T, out (crossings Q) t) :
    T.card ≤ 2*A.card*k := by
  let X := T.filter fun t => t.1 ∉ crossings Q
  let Z := T.filter fun t => t.2.2 ∉ crossings Q
  have cov : T ⊆ X ∪ Z := by
    intro t ht
    rcases off _ ht with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,a⟩)
  have a : X.card ≤ A.card*k := by
    apply part_le (f:=Prod.fst) (fun _ h => (valid_all o (sub (mem_filter.mp h).1)).1)
    intro x _
    by_cases h : x ∈ crossings Q
    · have e : part X Prod.fst x = ∅ := by
        ext t
        simp only [part,X,mem_filter,notMem_empty,iff_false]
        rintro ⟨⟨_,u⟩,rfl⟩
        exact u h
      rw [e,card_empty]
      exact Nat.zero_le _
    have s : part X Prod.fst x ⊆ T := (filter_subset ..).trans (filter_subset ..)
    exact bounded_star o (s.trans sub) (fun _ ht => w _ (s ht)) h
      (.inl (fun _ ht => (mem_filter.mp ht).2))
  have b : Z.card ≤ A.card*k := by
    let f (t : Triple) := t.2.2
    apply part_le (f:=f) (fun _ h => (valid_all o (sub (mem_filter.mp h).1)).2.2)
    intro x _
    by_cases h : x ∈ crossings Q
    · have e : part Z f x = ∅ := by
        ext t
        simp only [part,Z,f,mem_filter,notMem_empty,iff_false]
        rintro ⟨⟨_,u⟩,rfl⟩
        exact u h
      rw [e,card_empty]
      exact Nat.zero_le _
    have s : part Z f x ⊆ T := (filter_subset ..).trans (filter_subset ..)
    exact bounded_star o (s.trans sub) (fun _ ht => w _ (s ht)) h
      (.inr (fun _ ht => (mem_filter.mp ht).2))
  rw [two_mul,add_mul]
  exact (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add a b))

end GreenChanges
end

/- # Universal finite exceptions when middle marks stay fixed -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)
open GreenRect

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

    {Q : Finset Line} {B : Finset P} {t u : Triple} {x : P}

def pointBound (m : ℕ) := (lineBound m)^2

def barrier (k C K m : ℕ) (B E : Finset P) :=
  ∀ {A : Finset P} {L : Latin} {T : Finset Triple}, A.card ≤ m → Planar A k L →
    T ⊆ L.T → fixedAt T B → (∀ t ∈ T, out E t) → m^2 ≤ C*T.card → richCopy T m K

lemma universal_points (hm : 0 < m) (big : 4*C*k ≤ m) (bp : B.card ≤ m)
    (imp : uniformCopies k (2*C) K m) :
    ∃ E : Finset P, E.card ≤ pointBound m ∧ barrier k C K m B E := by
  obtain ⟨Q,sz,h⟩ := universal_lines hm bp imp
  refine ⟨crossings Q,(count_crossings Q).trans (Nat.pow_le_pow_left sz 2),?_⟩
  intro A L T size o sub f outside den
  let V := T.filter fun t => lineOf t ∈ Q
  let W := T.filter fun t => lineOf t ∉ Q
  have vs : V ⊆ T := filter_subset ..
  have ws : W ⊆ T := filter_subset ..
  have vc := crossing_bound (Q:=Q) o (vs.trans sub) (fun _ q => (mem_filter.mp q).2)
      (fun _ q => outside _ (vs q))
  have cov : T ⊆ V ∪ W := by
    intro t ht
    by_cases q : lineOf t ∈ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,q⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,q⟩)
  have both := (card_le_card cov).trans (card_union_le ..)
  have d : m^2 ≤ 2*C*W.card := by
    have z := vc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size))
    linarith only [Nat.mul_le_mul_left C z,Nat.mul_le_mul_left C both,den,
      Nat.mul_le_mul_right m big]
  obtain ⟨F,u,g⟩ := h size o (ws.trans sub) (fun _ q => f _ (ws q))
    (fun _ q => (mem_filter.mp q).2) d
  exact ⟨F,u,g.trans (Nat.mul_le_mul_left K (card_le_card (filter_subset_filter _ ws)))⟩

theorem finite_barrier (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {m : ℕ} {B : Finset P}, N ≤ m → B.card ≤ m →
      ∃ E : Finset P, E.card ≤ pointBound m ∧ barrier k C K m B E := by
  obtain ⟨K,N,pos,h⟩ := seven_cubic k (2*C) hk (by positivity)
  refine ⟨K,N+4*C*k+1,pos,?_⟩
  intro m B big sz
  exact universal_points (by omega) (by omega) sz (fun R => h R (by omega))

lemma many_pivots (hm : 0 < m) (size : A.card ≤ m) (o : Planar A k L)
    (sub : T ⊆ L.T) (f : fixedAt T B) {F : Curve} (mass : m^2 ≤ K*(GreenRecords.hits T F).card) :
    m ≤ K*(zerosIn B F).card := by
  have v := size_le o (T:=GreenRecords.hits T F) (B:=zerosIn B F) ((filter_subset ..).trans sub)
    (fun _ q => mem_filter.mpr ⟨f _ (mem_filter.mp q).1,(mem_filter.mp q).2.2.1⟩)
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [← sq,mul_assoc,mul_comm (zerosIn B F).card]
  exact mass.trans (Nat.mul_le_mul_left _ (v.trans (Nat.mul_le_mul_right _ size)))


end GreenChanges
end

/- # A bounded list of irreducible cubics determined by pivot traces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)
open GreenRect GreenGrowth

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

    {B E : Finset P} {F G : Curve} {H : Finset Curve} {s : ℕ}

lemma ten (ir : trueCubic F) (ig : trueCubic G) (eq : zerosIn B F=zerosIn B G)
    (many : 10 ≤ (zerosIn B F).card) : F ∣ G := by
  by_contra nd
  have v := bezout (U:=zerosIn B F) ir.1 nd (fun _ q => (mem_filter.mp q).2)
    (fun x q => (mem_filter.mp (show x ∈ zerosIn B G from eq ▸ q)).2)
  rw [ig.2,ir.2] at v
  omega

lemma trace_threshold (pos : 0 < K) (hm : 0 < m) (large : 18*K^2 ≤ m)
    (bp : B.card ≤ m) :
    ∃ s : ℕ, 10 ≤ s ∧ 18*B.card ≤ s^2 ∧ ∀ x : ℕ, s ≤ x ↔ m ≤ K*x := by
  let s := (m-1)/K+1
  have go (x : ℕ) : s ≤ x ↔ m ≤ K*x := by
    change (m-1)/K < x ↔ _
    rw [Nat.div_lt_iff_lt_mul pos, mul_comm x]
    omega
  have small := (go s).mp le_rfl
  have v : 18*K ≤ m := (Nat.mul_le_mul_left 18
    (show K ≤ K^2 by nlinarith only [pos])).trans large
  have w : 18 ≤ s := Nat.le_of_mul_le_mul_left (by rw [mul_comm K 18];exact v.trans small) pos
  refine ⟨s,by omega,?_,go⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n:=2))
  rw [← mul_pow]
  apply le_trans _ (Nat.pow_le_pow_left small 2)
  rw [show K^2*(18*B.card)=18*K^2*B.card by ring,sq m]
  exact Nat.mul_le_mul large bp

def catalogue (K m : ℕ) (B : Finset P) (H : Finset Curve) :=
  H.card ≤ 2*K ∧ (∀ F ∈ H, trueCubic F ∧ m ≤ K*(zerosIn B F).card) ∧
  ∀ F, trueCubic F → m ≤ K*(zerosIn B F).card → ∃ G ∈ H, F ∣ G

lemma small_catalogue (pos : 0 < K) (hm : 0 < m) (large : 18*K^2 ≤ m)
    (bp : B.card ≤ m) : ∃ H, catalogue K m B H := by
  obtain ⟨s,ten',scale,cut⟩ := trace_threshold pos hm large bp
  let Q := traces B s m
  have v (X) (hx : X ∈ Q) : ∃ F, trueCubic F ∧ X=zerosIn B F := (mem_filter.mp hx).2.2.2
  choose! f hf using v
  have count : Q.card ≤ 2*K := by
    have z : Q.card*m ≤ K*∑ X ∈ Q, X.card := by
      rw [mul_sum,← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun X hx => (cut _).mp (mem_filter.mp hx).2.1)
    have t : ∑ X ∈ Q, X.card ≤ 2*m := (trace_sum scale m).trans (Nat.mul_le_mul_left 2 bp)
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [mul_comm 2 K,mul_assoc]
    exact z.trans (Nat.mul_le_mul_left _ t)
  refine ⟨Q.image f,card_image_le.trans count,?_,?_⟩
  · intro F hF
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hF
    obtain ⟨ir,e⟩ := hf _ hx
    refine ⟨ir,?_⟩
    rw [← e]
    exact (cut _).mp (mem_filter.mp hx).2.1
  intro F ir d
  have g : zerosIn B F ∈ Q := mem_filter.mpr
    ⟨mem_powerset.mpr (filter_subset ..),(cut _).mpr d,
      (card_filter_le ..).trans bp,F,ir,rfl⟩
  exact ⟨_,mem_image_of_mem f g,ten ir (hf _ g).1 (hf _ g).2 (ten'.trans ((cut _).mpr d))⟩

end GreenChanges
end

/- # Uniform finite control of the endpoints of almost all records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChanges

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open OrchardRoots.Energy (lineOf Line)
open GreenRect GreenGrowth

variable {k C K m : ℕ} {p : Fin m → P} {M : Mask m} {A : Finset P}
    {L : Latin} {T : Finset Triple}

    {B E : Finset P} {F G : Curve} {H : Finset Curve} {s : ℕ}

def escape (E : Finset P) (H : Finset Curve) (t : Triple) : Prop :=
  out E t ∧ ∀ F ∈ H, ¬ carried t F

def exceptions (T : Finset Triple) (E : Finset P) (H : Finset Curve) :=
  T.filter (escape E H)

def control (k C m : ℕ) (B E : Finset P) (H : Finset Curve) :=
  ∀ {A : Finset P} {L : Latin} {T : Finset Triple}, A.card ≤ m → Planar A k L →
    T ⊆ L.T → fixedAt T B → C*(exceptions T E H).card < m^2

lemma barrier.controls (h : barrier k C K m B E) (hm : 0 < m) (q : catalogue K m B H) :
    control k C m B E H := by
  intro A L T size o sub f
  let V := exceptions T E H
  have vs : V ⊆ T := filter_subset ..
  have fixed : fixedAt V B := fun _ g => f _ (vs g)
  by_contra! d
  obtain ⟨F,u,w⟩ := h size o (vs.trans sub) fixed (fun _ g => (mem_filter.mp g).2.1) d
  obtain ⟨G,hg,a⟩ := q.2.2 _ u (many_pivots hm size o (vs.trans sub) fixed w)
  obtain ⟨t,ht⟩ := dense_nonempty hm w
  exact (mem_filter.mp (mem_filter.mp ht).1).2.2 G hg (hit_dvd a (mem_filter.mp ht).2)

/-- The endpoints of almost all records are determined up to a finite set
depending only on the middle marks, with the exception of a bounded list
of irreducible cubics, each containing a positive fraction of those marks.
The statement holds simultaneously for all tables and all supports, with
the line cap imposed only on an individual support. -/
theorem finite_control (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {m : ℕ} {B : Finset P}, N ≤ m → B.card ≤ m →
      ∃ (E : Finset P) (H : Finset Curve), E.card ≤ pointBound m ∧
        catalogue K m B H ∧ control k C m B E H := by
  obtain ⟨K,N,pos,h⟩ := finite_barrier k C hk hc
  refine ⟨K,N+18*K^2+1,pos,?_⟩
  intro m B big sz
  obtain ⟨E,s,u⟩ := h (by omega) sz
  obtain ⟨H,q⟩ := small_catalogue pos (by omega) (by omega) sz
  exact ⟨E,H,s,q,u.controls (by omega) q⟩


end GreenChanges
end
