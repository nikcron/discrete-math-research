import AbscissaPairs

/-! # Integer columns give a common menu of affine matches

For a fixed pivot split the projected polynomial into irreducible
factors. Nonlinear factors are controlled by the lattice point estimate.
On a line, order the grid cells by adding or subtracting their two
indices, according to the slope sign. A long list has two distinct
pairs in the same cell. The slope is a quotient of two small integers.

At each pivot choose one largest match. Group these selected lists by
slope across all pivots and apply the change of pivot theorem.
GreenAxis.Drawing.factor_pair bounds all records between the given two
irreducible factors unless they coincide on a cubic polynomial graph.
-/

/- # A long lattice line has a slope in a short explicit list -/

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
open GreenGrid (signs same_interval signs_count arcCost)
variable {w₀ : P → ℕ} {u₁ u₂ v₁ v₂ : ℕ}

def slopes (r : ℕ) :=
  (((signs r) ×ˢ signs r).image fun t => t.2/t.1).erase 0

lemma slopes_count (r : ℕ) : (slopes r).card ≤ (2*r)^2 := by
  apply (card_erase_le ..).trans
  apply card_image_le.trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (signs_count _) (signs_count _)

def tag (N r : ℕ) (α : ℝ) (u v : ℕ) :=
  u/r + if 0 < α then v/r else N/r-v/r

def rangeCost (N r : ℕ) := 2*(N/r)+1

lemma tag_bound (a : u₁ < N) (b : v₁ < N) (r : ℕ) (α : ℝ) :
    tag N r α u₁ v₁ ∈ range (rangeCost N r) := by
  rw [mem_range]
  have c : u₁/r ≤ N/r := Nat.div_le_div_right a.le
  have t : v₁/r ≤ N/r := Nat.div_le_div_right b.le
  unfold tag rangeCost
  apply Nat.lt_succ_of_le
  rw [two_mul]
  exact Nat.add_le_add c (by split;exact t;exact Nat.sub_le ..)

lemma along_tag (h : (v₁:ℝ)=α*u₁+β) (g : (v₂:ℝ)=α*u₂+β)
    (a : v₁ < N) (b : v₂ < N) (c : u₁ ≤ u₂)
    (e : tag N r α u₁ v₁=tag N r α u₂ v₂) :
    u₁/r=u₂/r ∧ v₁/r=v₂/r := by
  have cv := Nat.div_le_div_right (c:=r) c
  have cr : (u₁:ℝ) ≤ u₂ := by exact_mod_cast c
  unfold tag at e
  split at e
  · next t =>
      have q : v₁ ≤ v₂ := by
        exact_mod_cast (h.le.trans ((add_le_add_left
          (mul_le_mul_of_nonneg_left cr t.le) β).trans g.ge))
      have := Nat.div_le_div_right (c:=r) q
      omega
  next t =>
    have q : v₂ ≤ v₁ := by
      exact_mod_cast (g.le.trans ((add_le_add_left
        (mul_le_mul_of_nonpos_left cr (le_of_not_gt t)) β).trans h.ge))
    have := Nat.div_le_div_right (c:=r) q
    have := Nat.div_le_div_right (c:=r) a.le
    have := Nat.div_le_div_right (c:=r) b.le
    omega

lemma slope_of_collision (h : (v₁:ℝ)=α*u₁+β) (g : (v₂:ℝ)=α*u₂+β)
    (a : v₁ < N) (b : v₂ < N) (u : α ≠ 0) (rp : 0 < r)
    (e : tag N r α u₁ v₁=tag N r α u₂ v₂) (ne : u₁ ≠ u₂) :
    α ∈ slopes r := by
  have q : u₁/r=u₂/r ∧ v₁/r=v₂/r := by
    rcases le_total u₁ u₂ with d|d
    · exact along_tag h g a b d e
    obtain ⟨p,v⟩ := along_tag g h b a d e.symm
    exact ⟨p.symm,v.symm⟩
  have z : (u₂:ℝ)-u₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne.symm)
  refine mem_erase.mpr ⟨u,mem_image.mpr ⟨((u₂:ℝ)-u₁,(v₂:ℝ)-v₁),
    mem_product.mpr ⟨same_interval rp q.1,same_interval rp q.2⟩,?_⟩⟩
  apply (div_eq_iff z).mpr
  change (v₂:ℝ)-v₁ = α*((u₂:ℝ)-u₁)
  linarith only [h,g]

end GreenAxis
end

/- # Any sufficiently populated projected line uses one of the selected slopes -/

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
open GreenGrid (signs same_interval signs_count arcCost)
variable {w₀ : P → ℕ} {u₁ u₂ v₁ v₂ : ℕ}

lemma Drawing.slope (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (c : Columns A N w₀) (rp : 0 < r)
    (u : α ≠ 0) (e : ∀ i ∈ S, (y i).1=α*(x i).1+β)
    (many : rangeCost N r < S.card) : α ∈ slopes r := by
  let f (i : I) := tag N r α (w₀ (x i)) (w₀ (y i))
  have a (i) (hi : i ∈ S) : (w₀ (y i):ℝ)=α*w₀ (x i)+β := by
    rw [c.coord _ (h.snd i hi),c.coord _ (h.fst i hi),e i hi]
  by_contra v
  apply many.not_ge
  rw [← card_range (rangeCost N r)]
  apply card_le_card_of_injOn f
  · intro i hi
    exact tag_bound (c.bound _ (h.fst i hi)) (c.bound _ (h.snd i hi)) _ _
  intro i hi j hj q
  exact h.xz.fixed hz hi hj (c.inj (h.fst _ hi) (h.fst _ hj)
    (Classical.byContradiction fun n => v (slope_of_collision (a i hi) (a j hj) (c.bound _ (h.snd _ hi))
      (c.bound _ (h.snd _ hj)) u rp q n)))

lemma Drawing.fixed_small (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (e : ∀ i ∈ S, (x i).1=α) : S.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact h.xz.fixed hz hi hj (h.inj (h.fst _ hi) (h.fst _ hj) ((e _ hi).trans (e _ hj).symm))

lemma Drawing.line (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (c : Columns A N w₀) (rp : 0 < r)
    (nz : F ≠ 0) (deg : F.totalDegree ≤ 1)
    (u : ∀ i ∈ S, value F (projected x y i)=0) (many : rangeCost N r < S.card) :
    ∃ α ∈ slopes r, ∃ β, ∀ i ∈ S, (y i).1=α*(x i).1+β := by
  obtain ⟨a,b,t,rfl⟩ := as_aff deg
  have v (i) (hi : i ∈ S) : a+b*(x i).1+t*(y i).1=0 := by
    have e := u i hi
    rw [aff_value] at e
    exact e
  have g : 1 < S.card := lt_of_le_of_lt (by unfold rangeCost;omega) many
  have ne : t ≠ 0 := by
    intro ht
    by_cases q : b=0
    · obtain ⟨i,hi⟩ := card_pos.mp (lt_trans (by decide) g)
      have e : a=0 := by simpa [ht,q] using v i hi
      exact nz (by simp [aff,e,ht,q])
    apply g.not_ge
    apply h.fixed_small hz (α:= -a/b)
    intro i hi
    apply (eq_div_iff q).mpr
    have := v i hi
    rw [ht,zero_mul,add_zero] at this
    linarith
  have w (i) (hi : i ∈ S) : (y i).1= -b/t*(x i).1+(-a/t) := by
    field_simp
    linarith only [v i hi]
  have z : -b/t ≠ 0 := by
    intro e
    apply g.not_ge
    exact h.flip.fixed_small hz (α:= -a/t) (fun i hi => by simpa [e] using w i hi)
  exact ⟨_,h.slope hz c rp z w many,-a/t,w⟩

end GreenAxis
end

/- # Selecting one maximal affine list at every pivot -/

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
open GreenGrid (signs same_interval signs_count arcCost)
variable {w₀ : P → ℕ} {u₁ u₂ v₁ v₂ : ℕ}
variable {θ₀ θ₁ : P → ℝ} {M : ℕ}

def lineRecords (S : Finset I) (x y z : I → P) (p : P) (α β : ℝ) :=
  S.filter fun i => z i=p ∧ (y i).1=α*(x i).1+β

def chosen (S : Finset I) (x y z : I → P) (θ₀ θ₁ : P → ℝ) :=
  S.filter fun i => (y i).1=θ₀ (z i)*(x i).1+θ₁ (z i)

def maximalAt (S : Finset I) (x y z : I → P) (p : P) (r M : ℕ) :=
  ∀ R ⊆ S, (∀ i ∈ R, z i=p) → ∀ α ∈ slopes r, ∀ β : ℝ,
    (∀ i ∈ R, (y i).1=α*(x i).1+β) → R.card ≤ M

lemma line_pick (S : Finset I) (x y z : I → P) (p : P) (big : 2 ≤ r) :
    ∃ α ∈ slopes r, ∃ β : ℝ, ∀ u ∈ slopes r, ∀ v : ℝ,
      (lineRecords S x y z p u v).card ≤ (lineRecords S x y z p α β).card := by
  let hit (n : ℕ) := ∃ α ∈ slopes r, ∃ β : ℝ, (lineRecords S x y z p α β).card=n
  have ne : (1:ℝ) ∈ signs r :=
    mem_union_left _ (mem_image.mpr ⟨1,mem_range.mpr big,by simp⟩)
  have one : (1:ℝ) ∈ slopes r := mem_erase.mpr ⟨one_ne_zero,mem_image.mpr
    ⟨(1,1),mem_product.mpr ⟨ne,ne⟩,by simp⟩⟩
  have a (u v) : (lineRecords S x y z p u v).card ≤ S.card := card_filter_le ..
  obtain ⟨α,b,β,e⟩ := Nat.findGreatest_spec (P:=hit) (a 1 0) ⟨1,one,0,rfl⟩
  refine ⟨α,b,β,?_⟩
  intro u hu v
  rw [e]
  exact Nat.le_findGreatest (P:=hit) (a u v) ⟨u,hu,v,rfl⟩

lemma choose_lists (S : Finset I) (x y z : I → P) (big : 2 ≤ r) :
    ∃ θ₀ θ₁ : P → ℝ, (∀ p, θ₀ p ∈ slopes r) ∧
      ∀ p, maximalAt S x y z p r (part (chosen S x y z θ₀ θ₁) z p).card := by
  choose f n g e using fun p => line_pick S x y z p big
  refine ⟨f,g,n,?_⟩
  intro p R sub hz α ha β b
  apply le_trans _ (le_trans (e p α ha β) _)
  · apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨sub hi,hz i hi,b i hi⟩
  apply card_le_card
  intro i hi
  obtain ⟨j,q,v⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨j,by rwa [q]⟩,q⟩

lemma chosen_sub (S : Finset I) (x y z : I → P) (θ₀ θ₁ : P → ℝ) :
    chosen S x y z θ₀ θ₁ ⊆ S := filter_subset ..

lemma maximalAt.mono (a : maximalAt S x y z p r M) (b : R ⊆ S) :
    maximalAt R x y z p r M :=
  fun _ e => a _ (e.trans b)

end GreenAxis
end

/- # Counting with a finite cover by irreducible factors -/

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
open GreenGrid (signs same_interval signs_count arcCost)
variable {w₀ : P → ℕ} {u₁ u₂ v₁ v₂ : ℕ}
variable {θ₀ θ₁ : P → ℝ} {M : ℕ}
variable {D : Finset Curve}

structure Factors (F : Curve) (D : Finset Curve) (d : ℕ) : Prop where
  number : D.card ≤ d
  info : ∀ G ∈ D, Irreducible G ∧ G.totalDegree ≤ d
  cover : ∀ p : P, value F p=0 → ∃ G ∈ D, value G p=0

lemma Factors.widen (f : Factors F D d) (v : d ≤ m) : Factors F D m :=
  ⟨f.number.trans v,fun _ e => ⟨(f.info _ e).1,(f.info _ e).2.trans v⟩,f.cover⟩

lemma all_factors (nz : F ≠ 0) : ∃ D, Factors F D F.totalDegree := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit F u =>
    refine ⟨∅,⟨by simp,by simp,?_⟩⟩
    intro p hp
    exact ((u.map ((MvPolynomial.eval) (atPt p))).ne_zero hp).elim
  | mul G F ng ir ih =>
    obtain ⟨D,h⟩ := ih ng
    have d := MvPolynomial.totalDegree_mul_of_isDomain ir.ne_zero ng
    have p := degree_pos ir.ne_zero ir.not_isUnit
    have n := h.number
    refine ⟨insert F D,⟨(card_insert_le ..).trans ?_,?_,?_⟩⟩
    · omega
    · intro H hh
      rcases mem_insert.mp hh with rfl|e
      · exact ⟨ir,by omega⟩
      exact ⟨(h.info _ e).1,(h.info _ e).2.trans (by omega)⟩
    intro x hx
    rw [value,map_mul,mul_eq_zero] at hx
    rcases hx with a|b
    · exact ⟨F,mem_insert_self ..,a⟩
    obtain ⟨H,e,v⟩ := h.cover x b
    exact ⟨H,mem_insert_of_mem e,v⟩

lemma cover_budget {J : Type} {B : Finset J} {a : I → J → Prop}
    (c : ∀ i ∈ S, ∃ j ∈ B, a i j)
    (b : ∀ j ∈ B, (S.filter fun i => a i j).card ≤ M) :
    S.card ≤ B.card*M := by
  have v : S ⊆ B.biUnion fun j => S.filter fun i => a i j := by
    intro i hi
    obtain ⟨j,hj,e⟩ := c i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,e⟩⟩
  exact ((card_le_card v).trans card_biUnion_le).trans (sum_le_card_nsmul _ _ _ b)

def projectedCost (N r d : ℕ) := arcCost N r d + rangeCost N r

lemma Drawing.one_factor (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (c : Columns A N w₀) (rp : 0 < r)
    (ir : Irreducible F) (fd : F.totalDegree ≤ d)
    (mx : maximalAt S x y z p r M) (u : ∀ i ∈ S, value F (projected x y i)=0) :
    S.card ≤ projectedCost N r d + M := by
  by_cases a : 2 ≤ F.totalDegree
  · exact (h.nonlinear c ⟨ir,a⟩ fd rp u).trans (by unfold projectedCost;omega)
  by_cases b : rangeCost N r < S.card
  · obtain ⟨α,f,β,t⟩ := h.line hz c rp ir.ne_zero (by omega) u b
    exact (mx S Subset.rfl hz α f β t).trans (Nat.le_add_left ..)
  unfold projectedCost
  omega

lemma Drawing.all_factors (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (c : Columns A N w₀) (rp : 0 < r)
    (nz : F ≠ 0) (fd : F.totalDegree ≤ d)
    (mx : maximalAt S x y z p r M) (u : ∀ i ∈ S, value F (projected x y i)=0) :
    S.card ≤ d*(projectedCost N r d + M) := by
  obtain ⟨D,q⟩ := GreenAxis.all_factors nz
  have f := q.widen fd
  apply le_trans _ (Nat.mul_le_mul_right _ f.number)
  apply cover_budget (a:=fun i G => value G (projected x y i)=0)
    (fun i hi => f.cover _ (u _ hi))
  intro G hG
  have sub : (S.filter fun i => value G (projected x y i)=0) ⊆ S := filter_subset ..
  exact (h.mono sub).one_factor (fun i hi => hz i (sub hi)) c rp
    (f.info _ hG).1 (f.info _ hG).2 (mx.mono sub) (fun _ q => (mem_filter.mp q).2)

end GreenAxis
end

/- # Summing over a common menu of slopes -/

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
open GreenGrid (signs same_interval signs_count arcCost)
variable {w₀ : P → ℕ} {u₁ u₂ v₁ v₂ : ℕ}
variable {θ₀ θ₁ : P → ℝ} {M : ℕ}

def singleCost (k N r d : ℕ) :=
  2*extent d * projectedCost N r (2*extent d) + 2*d*k

def pairLoss (k N r d : ℕ) := singleCost k N r d + 2*extent d*((2*r)^2*matchCost k d)

lemma Drawing.one_pivot (h : Drawing A k S x y z) (hz : ∀ i ∈ S, z i=p)
    (c : Columns A N w₀) (rp : 0 < r) (f : Family F G d) (l : Placed S x y F G)
    (mx : maximalAt S x y z p r M) :
    S.card ≤ singleCost k N r d + 2*extent d*M := by
  obtain ⟨R,sub,a,H,n,b,u⟩ := h.project f l hz
  have e := (h.mono sub).all_factors (fun i hi => hz i (sub hi)) c rp n b (mx.mono sub) u
  unfold singleCost
  linarith only [a,e]

lemma Drawing.tally (h : Drawing A k S x y z) (c : Columns A N w₀) (rp : 0 < r)
    (f : Family F G d) (l : Placed S x y F G)
    (mx : ∀ p, maximalAt S x y z p r (part (chosen S x y z θ₀ θ₁) z p).card) :
    S.card ≤ A.card*singleCost k N r d + 2*extent d*(chosen S x y z θ₀ θ₁).card := by
  let T := chosen S x y z θ₀ θ₁
  have a : ∑ p ∈ A, (part S z p).card=S.card := (card_eq_sum_card_fiberwise h.piv).symm
  have b : ∑ p ∈ A, (part T z p).card=T.card :=
    (card_eq_sum_card_fiberwise (f:=z) (s:=T) (t:=A)
      (fun i hi => h.piv i ((chosen_sub S x y z θ₀ θ₁) hi))).symm
  have e (p : P) (_ : p ∈ A) :
      (part S z p).card ≤ singleCost k N r d + 2*extent d*(part T z p).card := by
    have sub : part S z p ⊆ S := filter_subset ..
    exact (h.mono sub).one_pivot (fun i hi => (mem_filter.mp hi).2) c rp
      f (l.mono sub) ((mx p).mono sub)
  have t := sum_le_sum e
  rw [a,sum_add_distrib,← mul_sum,b,sum_const,smul_eq_mul] at t
  exact t

lemma Drawing.menu (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (a : ∀ p, θ₀ p ∈ slopes r)
    (bad : ¬ (topFlat F ∧ G ∣ F)) (θ₁ : P → ℝ) :
    (chosen S x y z θ₀ θ₁).card ≤ (2*r)^2*(matchCost k d*A.card) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (slopes_count r))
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
  exact bad ((h.mono sub).single_slope f (l.mono sub) p (mem_erase.mp hα).1 many).2

/-- All triples between two specified nonlinear irreducible factors have
a power saving unless the factors coincide on a cubic graph. -/
theorem Drawing.factor_pair (h : Drawing A k S x y z) (c : Columns A N w₀) (rp : 2 ≤ r)
    (f : Family F G d) (l : Placed S x y F G) (bad : ¬ (topFlat F ∧ G ∣ F)) :
    S.card ≤ pairLoss k N r d * A.card := by
  obtain ⟨a,b,t,z⟩ := choose_lists S x y z rp
  have e := h.tally c (by omega : 0 < r) f l z
  have v := h.menu f l t bad b
  unfold pairLoss
  linarith only [e,Nat.mul_le_mul_left (2*extent d) v]

end GreenAxis
end
