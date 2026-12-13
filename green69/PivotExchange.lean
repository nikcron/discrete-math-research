import ShiftLaw

/-! # Two changes of pivot force a cubic graph

In a table of collinear triples with distinct abscissae and no repeated
pairs in any two roles, suppose the first two marks lie on specified
nonlinear irreducible curves of degrees at most d. Suppose also that
u = α x + β(P) for the first two abscissae, with a nonzero common slope
and one shift per pivot. More than matchCost k d times the number of marks
forces α = −1 and a common cubic polynomial graph.

See GreenAxis.Drawing.single_slope and single_graph. After removing the
exceptional pivots and choosing one incidence class, the shift is affine
in the pivot abscissa. Use each endpoint in turn as pivot. The resulting
equations force both incidence indicators to be one and the residual
degree m to satisfy m(m−1)=2.
-/

/- # A partial triple table with interchangeable pivot and ends -/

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

structure Side (S : Finset I) (x y : I → P) : Prop where
  ne : ∀ i ∈ S, x i ≠ y i
  unique : ∀ i ∈ S, ∀ j ∈ S, x i=x j → y i=y j → i=j

lemma Side.flip (h : Side S x y) : Side S y x :=
  ⟨fun i e => (h.ne i e).symm,fun i hi j hj a b => h.unique i hi j hj b a⟩

lemma Side.mono (h : Side S x y) (sub : R ⊆ S) : Side R x y :=
  ⟨fun i e => h.ne i (sub e),fun i hi j hj => h.unique i (sub hi) j (sub hj)⟩

lemma Side.fixed (h : Side S x y) (v : ∀ i ∈ S, y i=p) : Set.InjOn x (↑S) :=
  fun i hi j hj q => h.unique i hi j hj q ((v i hi).trans (v j hj).symm)

lemma Side.single (h : Side S x y) (p : P) :
    Set.InjOn x (↑(part S y p)) :=
  (h.mono (filter_subset _ _)).fixed (p:=p) (fun _ q => (mem_filter.mp q).2)

lemma Side.fiber (h : Side S x y) (u : ∀ i ∈ S, x i ∈ A) (p : P) :
    (part S y p).card ≤ A.card :=
  card_le_card_of_injOn x (fun i hi => u i (mem_filter.mp hi).1) (h.single p)

structure Drawing (A : Finset P) (k : ℕ) (S : Finset I) (x y z : I → P) : Prop where
  cap : Green69.AtMostOnLine k A
  inj : Set.InjOn (fun p : P => p.1) (↑A)
  fst : ∀ i ∈ S, x i ∈ A
  snd : ∀ i ∈ S, y i ∈ A
  piv : ∀ i ∈ S, z i ∈ A
  xy : Side S x y
  xz : Side S x z
  yz : Side S y z
  col : ∀ i ∈ S, GreenHeight.orient (x i) (y i) (z i)=0

lemma Drawing.mono (h : Drawing A k S x y z) (sub : R ⊆ S) : Drawing A k R x y z :=
  ⟨h.cap,h.inj,fun i hi => h.fst i (sub hi),fun i hi => h.snd i (sub hi),
    fun i hi => h.piv i (sub hi),h.xy.mono sub,h.xz.mono sub,h.yz.mono sub,
    fun i hi => h.col i (sub hi)⟩

lemma Drawing.flip (h : Drawing A k S x y z) : Drawing A k S y x z := by
  refine ⟨h.cap,h.inj,h.snd,h.fst,h.piv,h.xy.flip,h.yz,h.xz,?_⟩
  intro i hi
  have a := h.col _ hi
  unfold GreenHeight.orient wedge at a ⊢
  linarith only [a]

lemma Drawing.exchange (h : Drawing A k S x y z) : Drawing A k S z y x := by
  refine ⟨h.cap,h.inj,h.piv,h.snd,h.fst,h.yz.flip,h.xz.flip,h.xy.flip,?_⟩
  intro i hi
  have a := h.col _ hi
  simp only [GreenHeight.orient,wedge,Prod.fst_sub,Prod.snd_sub] at a ⊢
  linarith only [a]

lemma Drawing.other (h : Drawing A k S x y z) : Drawing A k S x z y :=
  h.flip.exchange.flip

lemma Drawing.pairs (h : Drawing A k S x y z) :
    Set.InjOn (fun i => ((x i).1,(y i).1)) (↑S) :=
  fun i hi j hj e => h.xy.unique i hi j hj
    (h.inj (h.fst i hi) (h.fst j hj) (Prod.mk.inj e).1)
    (h.inj (h.snd i hi) (h.snd j hj) (Prod.mk.inj e).2)

end GreenAxis
end

/- # From a list at one pivot to two divisibilities and a trace identity -/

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

structure Placed (S : Finset I) (x y : I → P) (F G : Curve) : Prop where
  left : ∀ i ∈ S, value F (x i)=0
  right : ∀ i ∈ S, value G (y i)=0

lemma Placed.mono (h : Placed S x y F G) (v : R ⊆ S) : Placed R x y F G :=
  ⟨fun i e => h.left i (v e),fun i e => h.right i (v e)⟩

lemma Placed.flip (h : Placed S x y F G) : Placed S y x G F := ⟨h.right,h.left⟩

def followsMap (S : Finset I) (x y z : I → P) (α : ℝ) (η : P → ℝ) :=
  ∀ i ∈ S, (y i).1=α*(x i).1+η (z i)

lemma followsMap.mono (h : followsMap S x y z α η) (v : R ⊆ S) : followsMap R x y z α η :=
  fun i e => h i (v e)

lemma followsMap.flip (h : followsMap S x y z α η) (u : α ≠ 0) :
    followsMap S y x z α⁻¹ (fun p => -η p/α) := by
  intro i hi
  rw [h i hi]
  field_simp
  ring

lemma Drawing.divides (h : Drawing A k S x y z) (f : Nonlinear F)
    (fd : F.totalDegree ≤ d) (gd : G.totalDegree ≤ d)
    (g : Placed S x y F G) (e : followsMap S x y z α η)
    (b : 2*d^2 < (part S z p).card) : F ∣ pull p α (η p) G := by
  apply pull_divides (A:=(part S z p).image x) f
  · rw [card_image_of_injOn (h.xz.single p)]
    exact ((Nat.mul_le_mul fd (Nat.mul_le_mul_left 2 gd)).trans (le_of_eq
      (by ring : d*(2*d)=2*d^2))).trans_lt b
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨a,v⟩ := mem_filter.mp hi
  rw [← v]
  exact ⟨g.left i a,y i,e i a,h.col i a,g.right i a⟩

lemma Drawing.law (h : Drawing A k S x y z) (f : Nonlinear F) (g : Nonlinear G)
    (fd : F.totalDegree ≤ d) (gd : G.totalDegree ≤ d)
    (l : Placed S x y F G) (e : followsMap S x y z α η) (u : α ≠ 0)
    (r : transverse F p) (s : transverse G p) (b : 2*d^2 < (part S z p).card) :
    traceLaw F G p α (η p) :=
  affine_match (β:=η p) f g r s u (h.divides (p:=p) (η:=η) f fd gd l e b)
    (h.flip.divides (α:=α⁻¹) (p:=p) (η:=fun q => -η q/α) g gd fd l.flip (e.flip u) b)

lemma Drawing.one_shift (h : Drawing A k S x y z) (a : ∀ i ∈ S, (y i).1=α*(x i).1+c) :
    S.card ≤ A.card := by
  apply card_le_card_of_injOn x (fun i e => h.fst i e)
  intro i hi j hj q
  exact h.xy.unique i hi j hj q (h.inj (h.snd _ hi) (h.snd _ hj)
    (by change (y i).1=(y j).1;rw [a i hi,a j hj,q]))

end GreenAxis
end

/- # Controlling the cost of singular pivots and short lists -/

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

def admitted (S : Finset I) (z : I → P) (F G : Curve) (d : ℕ) :=
  S.filter fun i => transverse F (z i) ∧ transverse G (z i) ∧
    2*d^2 < (part S z (z i)).card

lemma Drawing.irregular (h : Drawing A k S x y z) (f : Nonlinear F)
    (fd : F.totalDegree ≤ d) :
    (S.filter fun i => ¬ transverse F (z i)).card ≤ d^2*A.card := by
  let B := A.filter fun p => ¬ transverse F p
  have c : B.card ≤ d^2 := by rw [sq];exact f.irregular fd (fun _ q => (mem_filter.mp q).2)
  apply le_trans _ (Nat.mul_le_mul_right _ c)
  apply part_le (f:=z)
  · intro i hi
    obtain ⟨e,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h.piv _ e,a⟩
  intro p _
  exact ((h.mono (filter_subset _ _)).xz.fiber (fun _ q => h.fst _ (mem_filter.mp q).1) p)

lemma Drawing.brief (h : Drawing A k S x y z) (d : ℕ) :
    (S.filter fun i => (part S z (z i)).card ≤ 2*d^2).card ≤ A.card*(2*d^2) := by
  apply part_le (f:=z) (fun _ q => h.piv _ (mem_filter.mp q).1)
  intro p _
  rcases (part (S.filter fun i => (part S z (z i)).card ≤ 2*d^2) z p).eq_empty_or_nonempty
    with u|⟨i,hi⟩
  · simp [u]
  obtain ⟨e,rfl⟩ := mem_filter.mp hi
  exact (card_le_card (filter_subset_filter _ (filter_subset _ S))).trans (mem_filter.mp e).2

lemma Drawing.admitted_bound (h : Drawing A k S x y z) (f : Nonlinear F) (g : Nonlinear G)
    (fd : F.totalDegree ≤ d) (gd : G.totalDegree ≤ d) :
    S.card ≤ (admitted S z F G d).card+4*d^2*A.card := by
  let B := S.filter fun i => ¬ transverse F (z i)
  let C := S.filter fun i => ¬ transverse G (z i)
  let E := S.filter fun i => (part S z (z i)).card ≤ 2*d^2
  have e : S ⊆ admitted S z F G d ∪ (B ∪ C ∪ E) := by
    intro i hi
    simp only [admitted,B,C,E,mem_union,mem_filter,hi,true_and]
    by_cases v : transverse F (z i) <;> by_cases w : transverse G (z i) <;> simp [v,w]
    omega
  apply ((card_le_card e).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  apply (card_union_le ..).trans
  apply (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (h.irregular f fd) (h.irregular g gd))) (h.brief d)).trans
  exact le_of_eq (by ring)

def listCost (k d : ℕ) := 4*d^2+k+1

lemma Drawing.pivot_count (h : Drawing A k S x y z) : S.card ≤ (S.image z).card*A.card :=
  part_le_image (fun _ _ => h.xz.fiber h.fst _)

lemma Drawing.many_pivots (h : Drawing A k S x y z) (f : Nonlinear F) (g : Nonlinear G)
    (fd : F.totalDegree ≤ d) (gd : G.totalDegree ≤ d)
    (many : listCost k d * A.card < S.card) :
    k < ((admitted S z F G d).image z).card := by
  have a := (h.mono (show admitted S z F G d ⊆ S from filter_subset ..)).pivot_count
  by_contra! b
  unfold listCost at many
  linarith only [h.admitted_bound f g fd gd,many,a.trans (Nat.mul_le_mul_right _ b),Nat.zero_le A.card]

end GreenAxis
end

/- # A second choice of pivot forces a second equation on the slopes -/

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

structure Family (F G : Curve) (d : ℕ) : Prop where
  left : Nonlinear F
  right : Nonlinear G
  ldeg : F.totalDegree ≤ d
  rdeg : G.totalDegree ≤ d

lemma Family.flip (f : Family F G d) : Family G F d :=
  ⟨f.right,f.left,f.rdeg,f.ldeg⟩

lemma Drawing.available (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (a : followsMap S x y z α η) (u : α ≠ 0)
    (many : listCost k d * A.card < S.card) :
    ∃ B ⊆ A, k < B.card ∧ ∀ p ∈ B, p ∈ S.image z ∧ traceLaw F G p α (η p) := by
  let R := admitted S z F G d
  have sub : R ⊆ S := filter_subset ..
  refine ⟨R.image z,image_subset_iff.mpr (fun _ q => h.piv _ (sub q)),
    h.many_pivots f.left f.right f.ldeg f.rdeg many,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨e,b,c,q⟩ := mem_filter.mp hi
  exact ⟨mem_image_of_mem _ e,h.law f.left f.right f.ldeg f.rdeg l a u b c q⟩

lemma Drawing.force_first (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (u : α ≠ 0)
    (a : ∀ i ∈ S, (y i).1=α*(x i).1+(β*(z i).1+c))
    (many : listCost k d * A.card < S.card)
    (e : ∀ i ∈ S, value F (z i)=0) (v : F.totalDegree=m+1) (w : G.totalDegree=m+s) :
    (m:ℝ)*β=α-s := by
  obtain ⟨B,sub,b,q⟩ := h.available f l (η:=fun p => β*p.1+c) a u many
  have g (p) (hp : p ∈ B) :
      incidence F p=1 ∧ incidence G p=s ∧ orderAt F p=m := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (q p hp).1
    have r := incidence_yes (e j hj)
    have t := (q _ hp).2.1
    have x := f.left.order_eq (z j)
    have y := f.right.order_eq (z j)
    exact ⟨r,by omega,by omega⟩
  simpa only [Nat.cast_one,mul_one] using
    shift_slope h.cap sub b (fun p hp => (q p hp).2) g

lemma Drawing.force_second (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (u : α ≠ 0)
    (a : ∀ i ∈ S, (y i).1=α*(x i).1+(β*(z i).1+c))
    (many : listCost k d * A.card < S.card)
    (e : ∀ i ∈ S, value G (z i)=0) (v : F.totalDegree=m+r) (w : G.totalDegree=m+1) :
    (m:ℝ)*β=α*r-1 := by
  obtain ⟨B,sub,b,q⟩ := h.available f l (η:=fun p => β*p.1+c) a u many
  have g (p) (hp : p ∈ B) :
      incidence F p=r ∧ incidence G p=1 ∧ orderAt F p=m := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (q p hp).1
    have d := incidence_yes (e j hj)
    have t := (q _ hp).2.1
    have x := f.left.order_eq (z j)
    have y := f.right.order_eq (z j)
    exact ⟨by omega,d,by omega⟩
  simpa only [Nat.cast_one] using
    shift_slope h.cap sub b (fun p hp => (q p hp).2) g

end GreenAxis
end

/- # Changing the pivot twice forces residual degree two -/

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

lemma two_changes (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (v : F.totalDegree=m+r) (w : G.totalDegree=m+s)
    (r₁ : ∀ i ∈ S, incidence F (z i)=r) (s₁ : ∀ i ∈ S, incidence G (z i)=s)
    (a : ∀ i ∈ S, (y i).1=α*(x i).1+(γ*(z i).1+c))
    (many : listCost k d * A.card < S.card) (e : γ ≠ 0) (u : α ≠ 0) :
    (r=1 → (m:ℝ)*α=γ-s) ∧ (s=1 → (m:ℝ)= -α*r-γ) := by
  constructor
  · intro j
    have q (i) (hi : i ∈ S) : value F (z i)=0 := by
      have g := (r₁ i hi).trans j
      simpa [incidence] using g
    apply h.exchange.force_first f ⟨q,l.right⟩ e (c:=c) _ many l.left (by rwa [← j]) w
    intro i hi
    rw [a i hi]
    ring
  intro j
  have q (i) (hi : i ∈ S) : value G (z i)=0 := by
    have g := (s₁ i hi).trans j
    simpa [incidence] using g
  have a' (i) (hi : i ∈ S) : (z i).1=(-α/γ)*(x i).1+(γ⁻¹*(y i).1+(-c/γ)) := by
    rw [a i hi]
    field_simp
    ring
  have t := h.other.force_second f ⟨l.left,q⟩ (div_ne_zero (neg_ne_zero.mpr u) e) a'
    many l.right v (by rwa [← j])
  field_simp at t
  linarith only [t]

lemma degree_equations {M : ℝ} (p : 0 < M) (l : 2 ≤ M+r) (v : 2 ≤ M+s)
    (hr : r ≤ 1) (hs : s ≤ 1) (g : γ ≠ 0) (b : M*γ=α*r-s)
    (x : r=1 → M*α=γ-s) (y : s=1 → M= -α*r-γ) :
    r=1 ∧ s=1 ∧ M=2 ∧ α= -1 := by
  have z : r=1 := by
    by_contra q
    have h : r=0 := by omega
    rw [h,Nat.cast_zero,mul_zero,zero_sub] at b
    have u : s=1 := by
      by_contra t
      rw [show s=0 by omega,Nat.cast_zero,neg_zero] at b
      exact g ((mul_eq_zero.mp b).resolve_left p.ne')
    have f := y u
    rw [h,Nat.cast_zero,mul_zero,zero_sub] at f
    rw [u,Nat.cast_one,← neg_eq_iff_eq_neg.mpr f] at b
    rw [h,Nat.cast_zero] at l
    nlinarith
  have t := x z
  rw [z,Nat.cast_one,mul_one] at b
  have same : α=γ := by
    apply mul_left_cancel₀ (by positivity : M+1 ≠ 0)
    linarith only [t,b]
  rw [same] at b
  have u : s=1 := by
    by_contra q
    have h : s=0 := by omega
    rw [h,Nat.cast_zero,sub_zero] at b
    rw [h,Nat.cast_zero] at v
    exact (by linarith only [v] : M ≠ 1) (mul_right_cancel₀ g (b.trans (one_mul _).symm))
  have a := y u
  rw [z,Nat.cast_one,mul_one,same] at a
  rw [u,Nat.cast_one] at b
  have q : M=2 := by nlinarith only [p,b,a]
  exact ⟨z,u,q,by linarith only [q,a,same]⟩

end GreenAxis
end

/- # A large class of affine matches determines the two factors -/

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

lemma Drawing.large_image (h : Drawing A k S x y z) (many : listCost k d * A.card < S.card) :
    listCost k d < (S.image z).card := Nat.lt_of_mul_lt_mul_right (many.trans_le h.pivot_count)

lemma Drawing.rich (_h : Drawing A k S x y z) (many : listCost k d * A.card < S.card) :
    A.card < S.card := (Nat.le_mul_of_pos_left _ (by unfold listCost;omega : 0 < listCost k d)).trans_lt many

lemma Drawing.both (h : Drawing A k S x y z) (f : Family F G d)
    (many : listCost k d*A.card < S.card)
    (r₁ : ∀ i ∈ S, incidence F (z i)=1) (s₁ : ∀ i ∈ S, incidence G (z i)=1) :
    G ∣ F := by
  by_contra v
  have a : ∀ p ∈ S.image z, value G p=0 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    simpa [incidence] using s₁ i hi
  have b : ∀ p ∈ S.image z, value F p=0 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    simpa [incidence] using r₁ i hi
  have t := (bezout f.right.ir v a b).trans (Nat.mul_le_mul f.rdeg f.ldeg)
  have e := h.large_image many
  unfold listCost at e
  rw [← sq] at t
  omega

lemma Drawing.classify (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (a : followsMap S x y z α η) (u : α ≠ 0)
    (many : listCost k d*A.card < S.card)
    (law : ∀ i ∈ S, traceLaw F G (z i) α (η (z i)))
    (r₁ : ∀ i ∈ S, incidence F (z i)=r) (s₁ : ∀ i ∈ S, incidence G (z i)=s) :
    r=1 ∧ s=1 ∧ F.totalDegree=3 ∧ α= -1 ∧ G ∣ F := by
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  let m := orderAt F (z i)
  have p : 0 < m := f.left.pos _
  have v : F.totalDegree=m+r := by rw [← r₁ i hi];exact (f.left.order_eq _).symm
  have w : G.totalDegree=m+s := by
    rw [← s₁ i hi]
    unfold m
    rw [(law i hi).1,f.right.order_eq]
  have rl := (r₁ i hi).symm.trans_le (incidence_le ..)
  have sl := (s₁ i hi).symm.trans_le (incidence_le ..)
  have h₀ := h.large_image many
  have t : k < (S.image z).card := by unfold listCost at h₀;omega
  obtain ⟨b,yb⟩ := stability (η:=η) (F:=F) (G:=G) (α:=α) h.cap (image_subset_iff.mpr h.piv)
    t (by intro p hp;obtain ⟨j,hj,rfl⟩ := mem_image.mp hp;exact law j hj)
  let γ := (α*r-s)/(m:ℝ)
  let c := b/(m:ℝ)
  have g : (m:ℝ)*γ=α*r-s := mul_div_cancel₀ _ (by positivity)
  have e (j) (hj : j ∈ S) : (y j).1=α*(x j).1+(γ*(z j).1+c) := by
    have q := (law j hj).shift yb
    have o : orderAt F (z j)=m := by rw [orderAt,r₁ j hj,v,Nat.add_sub_cancel]
    rw [o,r₁ j hj,s₁ j hj] at q
    rw [a j hj]
    unfold γ c
    field_simp
    linarith only [q]
  have ne : γ ≠ 0 := by
    intro z₀
    exact (h.rich many).not_ge (h.one_shift (α:=α) (c:=c)
      (fun j hj => by simpa [z₀] using e j hj))
  obtain ⟨q,y⟩ := two_changes h f l v w r₁ s₁ e many ne u
  obtain ⟨j,i',b',r'⟩ := degree_equations (by positivity : 0 < (m:ℝ))
    (by exact_mod_cast f.left.deg.trans_eq v) (by exact_mod_cast f.right.deg.trans_eq w)
    rl sl ne g q y
  have e' : m=2 := by exact_mod_cast b'
  exact ⟨j,i',by omega,r',h.both f many (by rwa [← j]) (by rwa [← i'])⟩

end GreenAxis
end

/- # Rigidity for a single slope and one shift at each pivot -/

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

def kind (F : Curve) (p : P) : Fin 2 := ⟨incidence F p,Nat.lt_succ_of_le (incidence_le ..)⟩

def matchCost (k d : ℕ) := 4*listCost k d + 4*d^2

theorem Drawing.single_slope (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (a : followsMap S x y z α η) (u : α ≠ 0)
    (many : matchCost k d*A.card < S.card) :
    α= -1 ∧ topFlat F ∧ G ∣ F := by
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
  obtain ⟨_,_,degree,rfl,dv⟩ := w.classify f (l.mono sub) (a.mono sub) u size laws e v
  have f' : Family F F d := ⟨f.left,f.left,f.ldeg,f.ldeg⟩
  have q : Placed W x y F F :=
    ⟨(l.mono sub).left,fun i hi => value_of_dvd dv (l.right i (sub hi))⟩
  obtain ⟨B,m,bp,t⟩ := w.available f' q (a.mono sub) u size
  obtain ⟨c,r⟩ := stability (η:=η) (F:=F) (G:=F) (α:= -1) h.cap m bp (fun p hp => (t p hp).2)
  have e := r.reflect f.left.ir.ne_zero
  rw [degree] at e
  exact ⟨rfl,⟨degree,e⟩,dv⟩

theorem Drawing.single_graph (h : Drawing A k S x y z) (f : Family F G d)
    (l : Placed S x y F G) (a : followsMap S x y z α η) (u : α ≠ 0)
    (many : matchCost k d*A.card < S.card) :
    polygraph (surface A F) ∧ (∀ i ∈ S, y i ∈ surface A F) := by
  obtain ⟨_,v,q⟩ := h.single_slope f l a u many
  exact ⟨v.graph f.left (fun _ z => (mem_filter.mp z).2),
    fun i hi => mem_filter.mpr ⟨h.snd _ hi,value_of_dvd q (l.right i hi)⟩⟩

end GreenAxis
end
