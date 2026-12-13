import SumRectangles

/-! # Complete triples on one irreducible cubic graph

Start with two ends of each collinear triple on the zero set of F. The
pivots can be arbitrary. The projection property in Profile suffices
for an explicit lower bound on the number of triples with all three marks
on one irreducible cubic factor G of F, with G defining a polynomial
graph. Profile is checked here for short sumsets and integer columns.
The argument uses the earlier pivot exchange to force the pivot onto G.
Group surviving records by their common assigned surface, so there is no
loss from counting individual irreducible factors in the final selection.

See Profile.complete and captures for the bound. Drawing.same_label uses
injectivity of the pair of ends in the partial table.
-/

/- # Recovering an incident pivot and isolating the projection hypothesis -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}
theorem Drawing.pivot_hit (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (a : followsMap S x y z α η) (u : α ≠ 0)
    (many : matchCost k d*A.card < S.card) :
    ∃ i ∈ S, sameGraph F G ∧ value F (z i)=0 := by
  have fg : sameGraph F G := (h.single_slope f l a u many).2
  let R := admitted S z F G d
  let g (i : I) := (kind F (z i),kind G (z i))
  obtain ⟨b,hb⟩ := big_part R g
  let W := part R g b
  have sub : W ⊆ S := (filter_subset _ R).trans (filter_subset ..)
  have size : listCost k d*A.card < W.card := by
    have q : R.card ≤ 4*W.card := by simpa [W] using hb
    have v : S.card ≤ R.card+4*d^2*A.card := h.admitted_bound f.left f.right f.ldeg f.rdeg
    unfold matchCost at many
    linarith only [v,q,many]
  have laws (i) (hi : i ∈ W) : traceLaw F G (z i) α (η (z i)) := by
    obtain ⟨_,r,s,z⟩ := mem_filter.mp (show i ∈ R from (mem_filter.mp hi).1)
    exact h.law f.left f.right f.ldeg f.rdeg l a u r s z
  have stat (i) (hi : i ∈ W) : g i=b := (mem_filter.mp hi).2
  have e (i) (hi : i ∈ W) : incidence F (z i)=b.1.val :=
    congrArg (fun w : Fin 2 × Fin 2 => w.1.val) (stat i hi)
  have v (i) (hi : i ∈ W) : incidence G (z i)=b.2.val :=
    congrArg (fun w : Fin 2 × Fin 2 => w.2.val) (stat i hi)
  have w := h.mono sub
  have t := (w.classify f (l.mono sub) (a.mono sub) u size laws e v).1
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt size)
  exact ⟨i,sub hi,fg,by simpa [incidence] using (e i hi).trans t⟩

/-- A common set of slopes for the whole configuration. At any fixed pivot, on each irreducible
curve of the relevant degree, either there are few projected pairs or the
curve gives a single affine match with one of these slopes. -/
structure Profile (A : Finset P) (L : Finset ℝ) (D e : ℕ) : Prop where
  one : (1:ℝ) ∈ L
  nz : ∀ a ∈ L, a ≠ 0
  curve : ∀ {I : Type} {S : Finset I} {x y z : I → P} {k : ℕ} {p : P} {F : Curve},
    Drawing A k S x y z → (∀ i ∈ S, z i=p) → Irreducible F → F.totalDegree ≤ D →
    (∀ i ∈ S, value F (projected x y i)=0) → e < S.card →
      ∃ α ∈ L, ∃ β : ℝ, ∀ i ∈ S, (y i).1=α*(x i).1+β

lemma Drawing.pairs_inside (h : Drawing A k S x y z) :
    S.image (projected x y) ⊆ A.image Prod.fst ×ˢ A.image Prod.fst := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr ⟨mem_image.mpr ⟨x i,h.fst i hi,rfl⟩,mem_image.mpr ⟨y i,h.snd i hi,rfl⟩⟩

end GreenAxis
end

/- # Profiles for short sumsets and integer columns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}

def gridAllowance (C r D : ℕ) := curveCost C r D + longLine r

lemma SumGrid.profile (g : SumGrid (A.image Prod.fst) Y C r) (D : ℕ) :
    Profile A (slopeList (A.image Prod.fst) r) D (gridAllowance C r D) := by
  refine ⟨slopeList_one _ _,fun _ z => (mem_erase.mp z).1,?_⟩
  intro I S x y z k p F h hz ir fd u many
  have inj : Set.InjOn (projected x y) (↑S) := h.pairs
  have e := card_image_of_injOn inj
  unfold gridAllowance at many
  by_cases big : 2 ≤ F.totalDegree
  · have t := g.curve h.pairs_inside ir fd big (by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact u i hi)
    omega
  have deg : F.totalDegree ≤ 1 := by omega
  have nz := ir.ne_zero
  obtain ⟨a,b,t,rfl⟩ := as_aff deg
  have v (i) (hi : i ∈ S) : a+b*(x i).1+t*(y i).1=0 := by
    have e := u i hi
    rw [aff_value] at e
    exact e
  have big' : 1 < S.card := lt_of_le_of_lt (by unfold longLine;omega) many
  have ne : t ≠ 0 := by
    intro ht
    by_cases q : b=0
    · obtain ⟨i,hi⟩ := card_pos.mp (lt_trans (by decide) big')
      have e : a=0 := by simpa [ht,q] using v i hi
      exact nz (by simp [aff,e,ht,q])
    apply big'.not_ge
    apply h.fixed_small hz (α:= -a/b)
    intro i hi
    apply (eq_div_iff q).mpr
    have := v i hi
    rw [ht,zero_mul,add_zero] at this
    linarith
  have w (i) (hi : i ∈ S) : (y i).1= -b/t*(x i).1+(-a/t) := by
    field_simp
    linarith only [v i hi]
  have nz' : -b/t ≠ 0 := by
    intro e
    apply big'.not_ge
    exact h.flip.fixed_small hz (α:= -a/t) (fun i hi => by simpa [e] using w i hi)
  refine ⟨_,slopeList_has nz' g.rp ⟨-a/t,?_⟩,-a/t,w⟩
  apply le_trans (show longLine r ≤ S.card by omega)
  apply card_le_card_of_injOn (projected x y) _ inj
  exact fun i hi => mem_filter.mpr ⟨h.pairs_inside (mem_image_of_mem (projected x y) hi),w i hi⟩

lemma Columns.profile {w₀ : P → ℕ} (a : Columns A N w₀) (rp : 2 ≤ r) (D : ℕ) :
    Profile A (slopes r) D (projectedCost N r D) := by
  have ne : (1:ℝ) ∈ GreenGrid.signs r :=
    mem_union_left _ (mem_image.mpr ⟨1,mem_range.mpr rp,by simp⟩)
  have one : (1:ℝ) ∈ slopes r := mem_erase.mpr ⟨one_ne_zero,mem_image.mpr
    ⟨(1,1),mem_product.mpr ⟨ne,ne⟩,by simp⟩⟩
  refine ⟨one,fun _ z => (mem_erase.mp z).1,?_⟩
  intro I S x y z k p F h hz ir fd u many
  unfold projectedCost at many
  by_cases b : 2 ≤ F.totalDegree
  · have := h.nonlinear a ⟨ir,b⟩ fd (by omega : 0 < r) u
    omega
  exact h.line hz a (by omega : 0 < r) ir.ne_zero (by omega) u (by omega)

end GreenAxis
end

/- # Bounding a projected list by one maximal affine match -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}

def dominates (S : Finset I) (x y z : I → P) (L : Finset ℝ) (p : P) (M : ℕ) :=
  ∀ R ⊆ S, (∀ i ∈ R, z i=p) → ∀ α ∈ L, ∀ β : ℝ,
    (∀ i ∈ R, (y i).1=α*(x i).1+β) → R.card ≤ M

lemma dominates.mono (a : dominates S x y z L p M) (b : R ⊆ S) :
    dominates R x y z L p M :=
  fun _ e => a _ (e.trans b)

lemma Profile.pick (g : Profile A L D e) (S : Finset I) (x y z : I → P) (p : P) :
    ∃ α ∈ L, ∃ β : ℝ, ∀ u ∈ L, ∀ v : ℝ,
      (lineRecords S x y z p u v).card ≤ (lineRecords S x y z p α β).card := by
  let hit (n : ℕ) := ∃ α ∈ L, ∃ β : ℝ, (lineRecords S x y z p α β).card=n
  have one := g.one
  have a (u v) : (lineRecords S x y z p u v).card ≤ S.card := card_filter_le ..
  obtain ⟨α,b,β,e⟩ := Nat.findGreatest_spec (P:=hit) (a 1 0) ⟨1,one,0,rfl⟩
  refine ⟨α,b,β,?_⟩
  intro u hu v
  rw [e]
  exact Nat.le_findGreatest (P:=hit) (a u v) ⟨u,hu,v,rfl⟩

lemma Profile.select (g : Profile A L D e) (S : Finset I) (x y z : I → P) :
    ∃ θ₀ θ₁ : P → ℝ, (∀ p, θ₀ p ∈ L) ∧
      ∀ p, dominates S x y z L p (part (chosen S x y z θ₀ θ₁) z p).card := by
  choose f n g e using fun p => g.pick S x y z p
  refine ⟨f,g,n,?_⟩
  intro p R sub hz α ha β b
  apply le_trans _ (le_trans (e p α ha β) _)
  · apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨sub hi,hz i hi,b i hi⟩
  apply card_le_card
  intro i hi
  obtain ⟨j,q,v⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨j,by rwa [q]⟩,q⟩

lemma Profile.any_curve (g : Profile A L D e)
    (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (b : F ≠ 0) (deg : F.totalDegree ≤ D)
    (mx : dominates S x y z L p M) (u : ∀ i ∈ S, value F (projected x y i)=0) :
    S.card ≤ D*(e+M) := by
  obtain ⟨H,q⟩ := GreenAxis.all_factors b
  have f := q.widen deg
  apply le_trans _ (Nat.mul_le_mul_right _ f.number)
  apply cover_budget (a:=fun i G => value G (projected x y i)=0)
    (fun i hi => f.cover _ (u _ hi))
  intro G hG
  let R := S.filter fun i => value G (projected x y i)=0
  have sub : R ⊆ S := filter_subset ..
  have r (i) (hi : i ∈ R) := hz i (sub hi)
  by_cases a : e < R.card
  · obtain ⟨α,t,β,v⟩ := g.curve (h.mono sub) r (f.info _ hG).1
      (f.info _ hG).2 (fun _ q => (mem_filter.mp q).2) a
    exact (mx R sub r α t β v).trans (Nat.le_add_left ..)
  exact (le_of_not_gt a).trans (Nat.le_add_right ..)

end GreenAxis
end

/- # Summing the records whose pivots miss their cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}

def missed (F G : Curve) (p : P) := ¬ (sameGraph F G ∧ value F p=0)

def pivotFee (k d e : ℕ) := 2*extent d*e+2*d*k

def slopeFee (k d e s : ℕ) := pivotFee k d e + 2*extent d*(s*matchCost k d)

lemma Profile.at_pivot (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (c : Profile A L (2*extent d) e) (f : Family F G d) (l : Placed S x y F G)
    (mx : dominates S x y z L p M) :
    S.card ≤ pivotFee k d e + 2*extent d*M := by
  obtain ⟨R,sub,a,H,n,b,u⟩ := h.project f l hz
  have est := c.any_curve (h.mono sub) (fun i hi => hz i (sub hi)) n b (mx.mono sub) u
  unfold pivotFee
  linarith only [a,est]

lemma Profile.tally (h : Drawing A k S x y z) (c : Profile A L (2*extent d) e)
    (f : Family F G d) (l : Placed S x y F G)
    (mx : ∀ p, dominates S x y z L p (part (chosen S x y z θ₀ θ₁) z p).card) :
    S.card ≤ A.card*pivotFee k d e + 2*extent d*(chosen S x y z θ₀ θ₁).card := by
  let T := chosen S x y z θ₀ θ₁
  have a : ∑ p ∈ A, (part S z p).card=S.card := (card_eq_sum_card_fiberwise h.piv).symm
  have b : ∑ p ∈ A, (part T z p).card=T.card :=
    (card_eq_sum_card_fiberwise (f:=z) (s:=T) (t:=A)
      (fun i hi => h.piv i ((chosen_sub S x y z θ₀ θ₁) hi))).symm
  have est (p : P) (_ : p ∈ A) :
      (part S z p).card ≤ pivotFee k d e + 2*extent d*(part T z p).card := by
    have sub : part S z p ⊆ S := filter_subset ..
    exact c.at_pivot (h.mono sub) (fun i hi => (mem_filter.mp hi).2)
      f (l.mono sub) ((mx p).mono sub)
  have t := sum_le_sum est
  rw [a,sum_add_distrib,← mul_sum,b,sum_const,smul_eq_mul] at t
  exact t

lemma Profile.selected (c : Profile A L (2*extent d) e) (h : Drawing A k S x y z)
    (f : Family F G d) (l : Placed S x y F G) (a : ∀ p, θ₀ p ∈ L)
    (bad : ∀ i ∈ S, missed F G (z i)) (θ₁ : P → ℝ) :
    (chosen S x y z θ₀ θ₁).card ≤ L.card*(matchCost k d*A.card) := by
  let T := chosen S x y z θ₀ θ₁
  apply part_le (f:=fun i => θ₀ (z i)) (fun _ _ => a _)
  intro α hα
  let R := part T (fun i => θ₀ (z i)) α
  have sub : R ⊆ S := (filter_subset _ T).trans (chosen_sub ..)
  have p : followsMap R x y z α θ₁ := by
    intro i hi
    have e : θ₀ (z i)=α := (mem_filter.mp hi).2
    rw [← e]
    exact (mem_filter.mp (mem_filter.mp hi).1).2
  by_contra! many
  obtain ⟨i,hi,t⟩ := (h.mono sub).pivot_hit f (l.mono sub) p (c.nz _ hα) many
  exact bad i (sub hi) t

theorem Profile.nonlinear_pair (c : Profile A L (2*extent d) e) (sL : L.card ≤ s)
    (h : Drawing A k S x y z) (f : Family F G d) (l : Placed S x y F G)
    (bad : ∀ i ∈ S, missed F G (z i)) :
    S.card ≤ slopeFee k d e s * A.card := by
  obtain ⟨a,b,t,z⟩ := c.select S x y z
  have est := c.tally h f l z
  have v := (c.selected h f l t bad b).trans (Nat.mul_le_mul_right _ sL)
  unfold slopeFee
  linarith only [est,Nat.mul_le_mul_left (2*extent d) v]

end GreenAxis
end

/- # Summing over the factors assigned to the ends -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}
variable {W : Finset Curve} {labelF : P → Curve} {H : Curve}

lemma Profile.factor_pair (c : Profile A L (2*extent d) e) (sL : L.card ≤ s)
    (h : Drawing A k S x y z)
    (f : Irreducible F) (fd : F.totalDegree ≤ d)
    (g : Irreducible G) (gd : G.totalDegree ≤ d)
    (l : Placed S x y F G) (bad : ∀ i ∈ S, missed F G (z i)) :
    S.card ≤ (slopeFee k d e s + 2*k)*A.card := by
  by_cases a : F.totalDegree ≤ 1
  · have u (i) (hi : i ∈ S) : x i ∈ surface A F := mem_filter.mpr ⟨h.fst i hi,l.left i hi⟩
    exact (h.first_small u).trans (Nat.mul_le_mul_right _
      ((surface_count h.cap f a).trans (Nat.le_add_left ..)))
  by_cases b : G.totalDegree ≤ 1
  · have u (i) (hi : i ∈ S) : y i ∈ surface A G := mem_filter.mpr ⟨h.snd i hi,l.right i hi⟩
    exact (h.flip.first_small u).trans (Nat.mul_le_mul_right _
      ((surface_count h.cap g b).trans (Nat.le_add_left ..)))
  exact (c.nonlinear_pair sL h ⟨⟨f,by omega⟩,⟨g,by omega⟩,fd,gd⟩ l bad).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

def missFee (k d e s : ℕ) := d^2 * (slopeFee k d e s + 2*k)

theorem Profile.outside (c : Profile A L (2*extent d) e) (sL : L.card ≤ s)
    (h : Drawing A k S x y z)
    (pack : Factors H W d) (a : ∀ i ∈ S, labelF (x i) ∈ W ∧ value (labelF (x i)) (x i)=0)
    (b : ∀ i ∈ S, labelF (y i) ∈ W ∧ value (labelF (y i)) (y i)=0)
    (bad : ∀ i ∈ S, missed (labelF (x i)) (labelF (y i)) (z i)) :
    S.card ≤ missFee k d e s*A.card := by
  have n : (W ×ˢ W).card ≤ d^2 := by rw [card_product,sq];exact Nat.mul_le_mul pack.number pack.number
  rw [missFee,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ n)
  apply part_le (f:=fun i => (labelF (x i),labelF (y i)))
    (fun i hi => mem_product.mpr ⟨(a i hi).1,(b i hi).1⟩)
  rintro ⟨F,G⟩ e
  obtain ⟨u,v⟩ := mem_product.mp e
  let R := part S (fun i => (labelF (x i),labelF (y i))) (F,G)
  have f : R ⊆ S := filter_subset ..
  have q (i) (hi : i ∈ R) : labelF (x i) = F ∧ labelF (y i) = G :=
    Prod.mk.inj (mem_filter.mp hi).2
  rcases R.eq_empty_or_nonempty with rfl'|⟨i,hi⟩
  · exact (show R.card = 0 by rw [rfl',card_empty]).le.trans (Nat.zero_le _)
  apply c.factor_pair sL (h.mono f) (pack.info _ u).1 (pack.info _ u).2
    (pack.info _ v).1 (pack.info _ v).2
  · exact ⟨fun j hj => by rw [← (q j hj).1];exact (a j (f hj)).2,
      fun j hj => by rw [← (q j hj).2];exact (b j (f hj)).2⟩
  intro j hj
  rw [← (q j hj).1,← (q j hj).2]
  exact bad j (f hj)

end GreenAxis
end

/- # One class retains the square of the original density -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}

lemma mass_density {J : Type} [DecidableEq J] (ne : S.Nonempty) (A : Finset P)
    (f : I → J) (g : P → J) :
    ∃ j ∈ S.image f, S.card*(part A g j).card ≤ A.card*(part S f j).card := by
  let L := S.image f
  have a : ∑ j ∈ L, (part A g j).card ≤ A.card := by
    unfold part
    rw [sum_card_fiberwise_eq_card_filter A L g]
    exact card_filter_le ..
  have b : ∑ j ∈ L, (part S f j).card=S.card :=
    (card_eq_sum_card_fiberwise (s:=S) (t:=L) (f:=f) (fun _ q => mem_image_of_mem _ q)).symm
  by_contra! h
  have v := sum_lt_sum_of_nonempty (ne.image f) h
  rw [← mul_sum,← mul_sum,b,mul_comm A.card] at v
  exact v.not_ge (Nat.mul_le_mul_left _ a)

theorem Drawing.same_label {J : Type} [DecidableEq J] (h : Drawing A k S x y z)
    (ne : S.Nonempty) (g : P → J) (eq : ∀ i ∈ S, g (x i)=g (y i)) :
    ∃ j ∈ S.image (g ∘ x), S.card^2 ≤ A.card^2*(part S (g ∘ x) j).card := by
  obtain ⟨j,hj,b⟩ := mass_density ne A (g ∘ x) g
  refine ⟨j,hj,?_⟩
  let T := part S (g ∘ x) j
  let U := part A g j
  have a : T.card ≤ U.card^2 := by
    rw [sq,← card_product]
    apply card_le_card_of_injOn (fun i => (x i,y i))
    · intro i hi
      obtain ⟨s,t⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_filter.mpr ⟨h.fst i s,t⟩,
        mem_filter.mpr ⟨h.snd i s,(eq i s).symm.trans t⟩⟩
    intro i hi l hl q
    exact h.xy.unique i (mem_filter.mp hi).1 l (mem_filter.mp hl).1
      (Prod.mk.inj q).1 (Prod.mk.inj q).2
  obtain ⟨i,hi,u⟩ := mem_image.mp hj
  have pos : 0 < T.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,u⟩⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ S.card^2*U.card^2 := Nat.mul_le_mul_left _ a
    _ ≤ A.card^2*T.card^2 := by rw [← mul_pow,← mul_pow];exact Nat.pow_le_pow_left b 2
    _ = _ := by rw [sq T.card,← mul_assoc]

end GreenAxis
end

/- # An irreducible cubic graph retaining complete records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}
variable {W : Finset Curve} {labelF : P → Curve} {H : Curve}

structure CompleteOn (S : Finset I) (x y z : I → P) (B : Finset P) : Prop where
  left : ∀ i ∈ S, x i ∈ B
  right : ∀ i ∈ S, y i ∈ B
  pivot : ∀ i ∈ S, z i ∈ B

lemma sameGraph.surface_eq (f : Irreducible F) (g : Irreducible G) (a : sameGraph F G)
    (A : Finset P) : surface A F=surface A G := by
  ext p
  simp only [surface,mem_filter]
  exact ⟨fun h => ⟨h.1,value_of_dvd (g.dvd_symm f a.2) h.2⟩,
    fun h => ⟨h.1,value_of_dvd a.2 h.2⟩⟩

lemma Drawing.inside_complete (h : Drawing A k S x y z) (ne : S.Nonempty)
    (pack : Factors H W d)
    (a : ∀ i ∈ S, labelF (x i) ∈ W ∧ value (labelF (x i)) (x i)=0)
    (b : ∀ i ∈ S, labelF (y i) ∈ W ∧ value (labelF (y i)) (y i)=0)
    (all : ∀ i ∈ S, sameGraph (labelF (x i)) (labelF (y i)) ∧ value (labelF (x i)) (z i)=0) :
    ∃ F ∈ W, Irreducible F ∧ topFlat F ∧ polygraph (surface A F) ∧
      ∃ R ⊆ S, CompleteOn R x y z (surface A F) ∧ S.card^2 ≤ A.card^2*R.card := by
  let g (p : P) := surface A (labelF p)
  have f (i) (hi : i ∈ S) := (pack.info _ (a i hi).1).1
  have eq (i) (hi : i ∈ S) : g (x i)=g (y i) :=
    (all i hi).1.surface_eq (f i hi) (pack.info _ (b i hi).1).1 A
  obtain ⟨j,hj,t⟩ := h.same_label ne g eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have v := (all i hi).1.1
  have gr := v.graph (A:=g (x i)) ⟨f i hi,by rw [v.1];decide⟩ (fun _ q => (mem_filter.mp q).2)
  refine ⟨_,(a i hi).1,f i hi,v,gr,_,filter_subset ..,⟨?_,?_,?_⟩,t⟩
  all_goals
    intro l hl
    obtain ⟨s,u⟩ := mem_filter.mp hl
    change g (x l) = g (x i) at u
    change _ ∈ g (x i)
    rw [← u]
  · exact mem_filter.mpr ⟨h.fst l s,(a l s).2⟩
  · rw [eq l s]
    exact mem_filter.mpr ⟨h.snd l s,(b l s).2⟩
  exact mem_filter.mpr ⟨h.piv l s,(all l s).2⟩

end GreenAxis
end

/- # A general criterion with an explicit complete-record count -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}

/-- The factor containing the three marks can be chosen among the
irreducible factors of the polynomial covering the two ends. -/
def captures (S : Finset I) (x y z : I → P) (A : Finset P) (F : Curve) (v : ℕ) :=
  ∃ G : Curve, G ∣ F ∧ Irreducible G ∧ topFlat G ∧ polygraph (surface A G) ∧
    ∃ R ⊆ S, CompleteOn R x y z (surface A G) ∧ (S.card-v)^2 ≤ A.card^2*R.card

lemma captures.mono {v w : ℕ} (a : captures S x y z A F v) (b : v ≤ w) :
    captures S x y z A F w := by
  obtain ⟨G,d,i,t,p,R,s,u,q⟩ := a
  exact ⟨G,d,i,t,p,R,s,u,(Nat.pow_le_pow_left (Nat.sub_le_sub_left b _) _).trans q⟩

lemma cover_divisors (nz : F ≠ 0) :
    ∃ W, Factors F W F.totalDegree ∧ ∀ G ∈ W, G ∣ F := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit F u =>
    refine ⟨∅,⟨by simp,by simp,?_⟩,by simp⟩
    intro p hp
    exact ((u.map ((MvPolynomial.eval) (atPt p))).ne_zero hp).elim
  | mul G F ng ir ih =>
    obtain ⟨D,h,l⟩ := ih ng
    have d := MvPolynomial.totalDegree_mul_of_isDomain ir.ne_zero ng
    have p := degree_pos ir.ne_zero ir.not_isUnit
    have n := h.number
    refine ⟨insert F D,⟨(card_insert_le ..).trans ?_,?_,?_⟩,?_⟩
    · omega
    · intro H hh
      rcases mem_insert.mp hh with rfl|e
      · exact ⟨ir,by omega⟩
      exact ⟨(h.info _ e).1,(h.info _ e).2.trans (by omega)⟩
    · intro x hx
      rw [value,map_mul,mul_eq_zero] at hx
      rcases hx with a|b
      · exact ⟨F,mem_insert_self ..,a⟩
      obtain ⟨H,e,v⟩ := h.cover x b
      exact ⟨H,mem_insert_of_mem e,v⟩
    intro H hH
    rcases mem_insert.mp hH with rfl|u
    · exact dvd_mul_right ..
    exact dvd_mul_of_dvd_right (l H u) _

theorem Profile.complete (c : Profile A L (2*extent d) e) (sL : L.card ≤ s)
    (h : Drawing A k S x y z) (nz : F ≠ 0) (fd : F.totalDegree ≤ d)
    (l : Placed S x y F F) (many : missFee k d e s*A.card < S.card) :
    captures S x y z A F (missFee k d e s*A.card) := by
  obtain ⟨W,v,dvd⟩ := cover_divisors nz
  have pack := v.widen fd
  choose! f a b using pack.cover
  let ok (i : I) := sameGraph (f (x i)) (f (y i)) ∧ value (f (x i)) (z i)=0
  let T := S.filter ok
  let U := S.filter fun i => ¬ ok i
  have tu : T.card+U.card=S.card := card_filter_add_card_filter_not ..
  have u := c.outside (labelF:=f) sL (h.mono (show U ⊆ S from filter_subset ..)) pack
    (fun i q => ⟨a _ (l.left i (mem_filter.mp q).1),b _ (l.left i (mem_filter.mp q).1)⟩)
    (fun i q => ⟨a _ (l.right i (mem_filter.mp q).1),b _ (l.right i (mem_filter.mp q).1)⟩)
    (fun _ q => (mem_filter.mp q).2)
  have sub : T ⊆ S := filter_subset ..
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨G,j,r,t,p,R,w,g,m⟩ := (h.mono sub).inside_complete (labelF:=f) ne pack
    (fun i q => ⟨a _ (l.left i (sub q)),b _ (l.left i (sub q))⟩)
    (fun i q => ⟨a _ (l.right i (sub q)),b _ (l.right i (sub q))⟩)
    (fun _ q => (mem_filter.mp q).2)
  exact ⟨G,dvd _ j,r,t,p,R,w.trans sub,g,
    (Nat.pow_le_pow_left (by omega : S.card-missFee k d e s*A.card ≤ T.card) 2).trans m⟩

end GreenAxis
end
