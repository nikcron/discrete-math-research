import IntegerTests

/-! # Arithmetic abscissae and arbitrary real ordinates

A dense family of collinear triples on a capped set with distinct
integer abscissae yields a rational model on the same abscissa interval.
It retains a positive density of records and the cap. Any graph of
degree at most three through at least four model points yields a cubic
through at least as many original points. Use a Vandermonde system on
four columns and transfer every additional ordinate by a test on five.

See GreenAxis.rational_model. The bound modelBox N j on the rational
numerators and denominators uses the number of seed rounds j, at most
a density-dependent constant times one plus the binary logarithm of
the original cardinality.
-/

/- # Collinearity after replacing the real ordinates -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

def replaceY (G : P → ℝ) (x : P) : P := (x.1,G x)

def record (G : P → ℝ) (t : Triple) : Triple :=
  (replaceY G t.1,replaceY G t.2.1,replaceY G t.2.2)

lemma Columns.inject (h : Columns A N f) (G : P → ℝ) : Set.InjOn (replaceY G) (↑A) := by
  intro x hx y hy e
  have t := congrArg Prod.fst e
  change x.1=y.1 at t
  exact h.inj hx hy (Nat.cast_injective (R:=ℝ)
    ((h.coord _ hx).trans (t.trans (h.coord _ hy).symm)))

lemma Columns.record_inj (h : Columns A N f) (p : triples A T) (G : P → ℝ) :
    Set.InjOn (record G) (↑T) := by
  intro u hu v hv e
  obtain ⟨x,y,z,_⟩ := p _ hu
  obtain ⟨l,m,r,_⟩ := p _ hv
  have a := h.inject G
  exact Prod.ext (a x l (congrArg Prod.fst e))
    (Prod.ext (a y m (congrArg (fun t : Triple => t.2.1) e))
      (a z r (congrArg (fun t : Triple => t.2.2) e)))

lemma faithful.three (g : faithful A D G) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (a : a₁.natAbs ≤ D) (b : a₂.natAbs ≤ D) (c : a₃.natAbs ≤ D) :
    (a₁:ℝ)*x.2+a₂*y.2+a₃*z.2=0 ↔ (a₁:ℝ)*G x+a₂*G y+a₃*G z=0 := by
  have f := g 3 (by decide) ![x,y,z] (by intro i;fin_cases i <;> assumption)
    ![a₁,a₂,a₃] (by intro i;fin_cases i <;> assumption)
  simpa [applyRow,Fin.sum_univ_succ,add_assoc] using f

lemma Columns.orientation (h : Columns A N f) (g : faithful A D G) (nd : N ≤ D)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    orient (replaceY G x) (replaceY G y) (replaceY G z)=0 ↔ orient x y z=0 := by
  have f' := g.three hx hy hz ((h.diff hy hz).trans nd)
    ((h.diff hz hx).trans nd) ((h.diff hx hy).trans nd)
  unfold delta at f'
  push_cast at f'
  rw [h.coord _ hx,h.coord _ hy,h.coord _ hz] at f'
  simp only [orient,replaceY,OrchardRoots.Motion.wedge,Prod.fst_sub,Prod.snd_sub]
  constructor
  · intro q
    have := f'.mpr (by linarith only [q])
    linarith only [this]
  intro q
  have := f'.mp (by linarith only [q])
  linarith only [this]

lemma Columns.cap (h : Columns A N f) (g : faithful A D G) (nd : N ≤ D)
    (cap : Green69.AtMostOnLine k A) (hk : 1 ≤ k) :
    Green69.AtMostOnLine k (A.image (replaceY G)) := by
  intro V sub col
  let L := A.filter fun a => replaceY G a ∈ V
  have b : V.card ≤ L.card := by
    apply le_trans _ (card_image_le (s:=L) (f:=replaceY G))
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hx⟩,rfl⟩
  apply b.trans
  by_cases sm : L.card ≤ 1
  · exact sm.trans hk
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge sm)
  apply capped_of_green cap L (filter_subset ..) x (y-x)
  intro z hz
  apply det_line ne
  exact (h.orientation g nd (mem_filter.mp hx).1 (mem_filter.mp hy).1
    (mem_filter.mp hz).1).mp (orient_collinear col (mem_filter.mp hx).2
      (mem_filter.mp hy).2 (mem_filter.mp hz).2)

lemma Columns.triples (h : Columns A N f) (g : faithful A D G) (nd : N ≤ D)
    (q : triples A T) : GreenRecords.triples (A.image (replaceY G)) (T.image (record G)) := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨x,y,z,xy,xz,yz,col⟩ := q _ ht
  have a : replaceY G t.1 ≠ replaceY G t.2.1 := fun e => xy (h.inject G x y e)
  refine ⟨mem_image_of_mem _ x,mem_image_of_mem _ y,mem_image_of_mem _ z,
    a,fun e => xz (h.inject G x z e),fun e => yz (h.inject G y z e),?_⟩
  obtain ⟨r,e⟩ := det_line a ((h.orientation g nd x y z).mpr (axis_zero col))
  change replaceY G t.2.2 ∈ line[ℝ,replaceY G t.1,replaceY G t.2.1]
  rw [e]
  exact affine_mem ..

end GreenAxis
end

/- # Four distinct columns determine a cubic graph -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

def powers (f : P → ℕ) (x : P) (j : Fin 4) : ℤ := (f x:ℤ)^j.val

def graph (S : Finset P) (f : P → ℕ) (G : P → ℝ) :=
  ∃ w : Fin 4 → ℝ, ∀ x ∈ S, G x=applyRow (powers f x) w

def tests (N : ℕ) := limit 4 (N^3) + N

lemma large_tests (N : ℕ) : N ≤ tests N := Nat.le_add_left ..

lemma Columns.powers_short (h : Columns A N f) (hx : x ∈ A) :
    short (N^3) (powers f x) := by
  intro j
  have n := h.bound x hx
  rw [powers,Int.natAbs_pow,Int.natAbs_natCast]
  exact (Nat.pow_le_pow_left n.le _).trans (Nat.pow_le_pow_right (by omega) (by omega))

lemma mark_four (sz : 4 ≤ S.card) :
    ∃ V : Fin 4 → P, Function.Injective V ∧ ∀ i, V i ∈ S := by
  have q : Fintype.card (Fin 4) ≤ Fintype.card ↥S := by simpa using sz
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le q
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

lemma anchor_matrix (h : Columns A N f) {V : Fin 4 → P}
    (mem : ∀ i, V i ∈ A) (inj : Function.Injective V) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ, box (N^3) M ∧ M.det ≠ 0 ∧
        ∀ i, M i = powers f (V i) := by
  refine ⟨Matrix.vandermonde (fun i => (f (V i):ℤ)),
    fun i => h.powers_short (mem i),Matrix.det_vandermonde_ne_zero_iff.mpr ?_,fun _ => rfl⟩
  intro i j e
  exact inj (h.inj (mem _) (mem _) (Int.ofNat_inj.mp e))

lemma solve_four (M : Matrix (Fin 4) (Fin 4) ℤ) (nz : M.det ≠ 0) (Y : Fin 4 → ℝ) :
    ∃ w, ∀ i, Y i=applyRow (M i) w := by
  let R := M.map (Int.castRingHom ℝ)
  have f : R.det ≠ 0 := by
    rw [show R.det=(Int.castRingHom ℝ) M.det from (RingHom.map_det _ _).symm]
    change (M.det:ℝ) ≠ 0
    exact_mod_cast nz
  refine ⟨fun j => (R.cramer Y j)/R.det,?_⟩
  intro i
  have a := congrFun (Matrix.mulVec_cramer R Y) i
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at a
  rw [applyRow]
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  apply (eq_div_iff f).mpr
  rw [mul_comm]
  exact a.symm

end GreenAxis
end

/- # Recovering a graph of degree at most three at the original ordinates -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

lemma faithful.compare (g : faithful A D G) (hx : x ∈ A)
    {V : Fin 4 → P} (mem : ∀ i, V i ∈ A) {e : Fin 4 → ℤ}
    (b : a₁.natAbs ≤ D) (s : short D e) :
    ((a₁:ℝ)*x.2=applyRow e (fun i => (V i).2)) ↔
    ((a₁:ℝ)*G x=applyRow e (fun i => G (V i))) := by
  let c : Fin 5 → ℤ := Fin.cons (-a₁) e
  let a : Fin 5 → P := Fin.cons x V
  have t : short D c := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [c] using b
    | succ i => simpa [c] using s i
  have q : ∀ i, a i ∈ A := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact mem i
  have u := g 5 (by decide) a q c t
  have v (F : P → ℝ) : applyRow c (fun i => F (a i)) =
      -(a₁:ℝ)*F x+applyRow e (fun i => F (V i)) := by
    rw [applyRow,Fin.sum_univ_succ,applyRow]
    simp [c,a]
  rw [v (fun x => x.2),v G,neg_mul,neg_mul,neg_add_eq_zero,neg_add_eq_zero] at u
  exact u

lemma Columns.graph_back (h : Columns A N f) (g : faithful A (tests N) G)
    (sub : S ⊆ A) (large : 4 ≤ S.card) (realized : graph S f G) :
    graph S f Prod.snd := by
  obtain ⟨V,inj,v⟩ := mark_four large
  obtain ⟨M,ok,nz,b⟩ := anchor_matrix h (fun i => sub (v i)) inj
  obtain ⟨r,e⟩ := solve_four M nz (fun i => (V i).2)
  obtain ⟨w,p⟩ := realized
  refine ⟨r,?_⟩
  intro x hx
  let d := M.transpose.cramer (powers f x)
  have size : short (tests N) d :=
    fun i => (ok.entry (h.powers_short (sub hx)) i).trans (Nat.le_add_right ..)
  have t : (M.det:ℝ)*G x = applyRow d (fun i => G (V i)) := by
    have q : (fun i => G (V i))=(fun i => applyRow (M i) w) := by
      ext i
      rw [b,p _ (v _)]
    rw [q,p _ hx]
    exact (combine_real M (powers f x) w).symm
  have a := (g.compare (sub hx) (fun i => sub (v i))
    (ok.det.trans (Nat.le_add_right ..)) size).mpr t
  have eq : (fun i => (V i).2)=(fun i => applyRow (M i) r) := funext e
  rw [eq] at a
  exact mul_left_cancel₀ (by exact_mod_cast nz : (M.det:ℝ) ≠ 0)
    (a.trans (combine_real M (powers f x) r))

end GreenAxis
end

/- # Graph transfer to a witness for Green’s cubic conclusion -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

def curveGraph (w : Fin 4 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 - ∑ i : Fin 4,
    MvPolynomial.C (w i) * MvPolynomial.X 0 ^ i.val

lemma curve_degree (w : Fin 4 → ℝ) : (curveGraph w).totalDegree ≤ 3 := by
  apply (MvPolynomial.totalDegree_sub ..).trans
  apply max_le
  · simp
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_pow ..).trans
  simpa using Nat.le_of_lt_succ i.isLt

lemma curve_value (w : Fin 4 → ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x,y] (curveGraph w) = y - ∑ i : Fin 4, w i*x^i.val := by
  simp [curveGraph]

lemma curve_ne (w : Fin 4 → ℝ) : curveGraph w ≠ 0 := by
  intro h
  have q := curve_value w 0 (1+∑ i : Fin 4, w i*(0:ℝ)^i.val)
  rw [h,map_zero,add_sub_cancel_right] at q
  exact zero_ne_one q

lemma graph.cubic (h : Columns A N f) (s : S ⊆ A) (g : graph S f Prod.snd) :
    Green69.OnCubic S := by
  obtain ⟨w,p⟩ := g
  refine ⟨curveGraph w, curve_ne w, curve_degree w,?_⟩
  intro x hx
  rw [curve_value,sub_eq_zero]
  have a := p x hx
  simpa [applyRow,powers,h.coord _ (s hx),mul_comm] using a

lemma Columns.cubic (h : Columns A N f) (e : faithful A (tests N) G)
    (s : S ⊆ A) (q : 4 ≤ S.card) (g : graph S f G) :
    Green69.OnCubic S :=
  graph.cubic h s (h.graph_back e s q g)

end GreenAxis
end

/- # A rational model of a dense system with distinct abscissae -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)
variable {ω : Fin m → ℝ}

def stage (k C : ℕ) := 2*(C*extraction k)
def factor (k C : ℕ) := stage k C*(6*stage k C)^2
def modelBox (N j : ℕ) := bitBox (j+1) (capHeight N j) (tests N)

lemma contains_forms (a : triples A T) (g : ∀ t ∈ T, ∀ i, Form ω H (mark t i).2) :
    triples (A.filter fun x => Form ω H x.2) T := by
  intro t ht
  obtain ⟨x,y,z,q⟩ := a _ ht
  exact ⟨mem_filter.mpr ⟨x,g t ht 0⟩,mem_filter.mpr ⟨y,g t ht 1⟩,
    mem_filter.mpr ⟨z,g t ht 2⟩,q⟩

lemma table_square (p : Planar A k L) : L.T.card ≤ A.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
  · intro t h
    obtain ⟨x,y,_⟩ := triples.of_table p Subset.rfl t h
    exact mem_product.mpr ⟨x,y⟩
  exact fun _ a _ b e => latin_pair (L:=L) a b (by decide : (0:Fin 3) ≠ 1)
    (Prod.mk.inj e).1 (Prod.mk.inj e).2

lemma small_dense (col : Columns A N f) (cap : Green69.AtMostOnLine k A) (a : triples A T)
    (many : A.card^2 ≤ C*T.card) (an : A.Nonempty) (np : 0 < N)
    (hk : 0 < k) (cp : 0 < C) :
    ∃ j ≤ rounds (stage k C) A.card, ∃ S ⊆ A, ∃ U ⊆ T,
      triples S U ∧ A.card^2 ≤ factor k C * U.card ∧
      ∃ G, smallModel S (modelBox N j) G ∧ faithful S (tests N) G := by
  obtain ⟨L,p,u,e⟩ := a.extract cap
  have v : A.card^2 ≤ (C*extraction k)*L.T.card :=
    (many.trans (Nat.mul_le_mul_left _ e)).trans (le_of_eq (by ring))
  obtain ⟨W,wa,z,c⟩ := find_core p v
  have t := trim_planar p wa
  have q : A.card^2 ≤ stage k C*W.card^2 :=
    z.trans (Nat.mul_le_mul_left _ (table_square t))
  have w : W.Nonempty := by
    by_contra no
    have positive := an.card_pos
    rw [not_nonempty_iff_eq_empty.mp no,card_empty] at q
    simp [positive.ne'] at q
  have st : 0 < stage k C := by unfold stage extraction;positivity
  obtain ⟨j,b,ω,U,s,d,g⟩ := seeds (col.mono wa) t c st w np
  have sb : U ⊆ T := fun _ h => u (mem_filter.mp (s h)).1
  let S := A.filter fun x => Form ω (capHeight N j) x.2
  have hp : 0 < capHeight N j := by unfold capHeight;positivity
  have tp : 0 < tests N := np.trans_le (large_tests _)
  have bound : rounds (stage k C) W.card ≤ rounds (stage k C) A.card :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.clog_mono_right _ (card_le_card wa)) _)
  refine ⟨j,b.trans bound,S,filter_subset ..,U,sb,contains_forms (a.sub sb) g,?_,
    preserve (ω:=ω) (fun _ hx => (mem_filter.mp hx).2) hp tp⟩
  exact (q.trans (Nat.mul_le_mul_left (stage k C) d)).trans (le_of_eq (by rw [factor,mul_assoc,stage]))

end GreenAxis
end

/- # One arithmetic projection reduces to a variable-denominator rational model -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

/-- A graph of degree at most three in the chosen coordinates. -/
def polygraph (S : Finset P) :=
  ∃ r : Fin 4 → ℝ, ∀ x ∈ S, x.2 = ∑ i, r i * x.1^i.val

def returns (A B : Finset P) :=
  ∀ W ⊆ B, 4 ≤ W.card → polygraph W → ∃ X ⊆ A, X.card=W.card ∧ Green69.OnCubic X

lemma replace_columns (col : Columns S N f) (G : P → ℝ) :
    Columns (S.image (replaceY G)) N (fun x => ⌊x.1⌋₊) := by
  have b (x) (hx : x ∈ S) : ⌊(replaceY G x).1⌋₊=f x := by
    change ⌊x.1⌋₊=f x
    rw [← col.coord _ hx,Nat.floor_natCast]
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [b _ hy]
    exact col.bound y hy
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [b _ hy]
    exact col.coord y hy
  intro x hx y hy e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact congrArg (replaceY G) (col.inj hu hv ((b u hu).symm.trans (e.trans (b v hv))))

lemma graph_returns (col : Columns S N f) (s : S ⊆ A) (e : faithful S (tests N) G) :
    returns A (S.image (replaceY G)) := by
  intro W sub h g
  let V := S.filter fun x => replaceY G x ∈ W
  have v : V ⊆ S := filter_subset ..
  have r : V.image (replaceY G)=W := by
    ext x
    refine ⟨fun hx => ?_,fun hx => ?_⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hu).2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have a : V.card=W.card :=
    (card_image_of_injOn ((col.mono v).inject G)).symm.trans (congrArg Finset.card r)
  refine ⟨V,v.trans s,a,col.cubic e v (by rwa [a]) ?_⟩
  obtain ⟨w,p⟩ := g
  refine ⟨w,?_⟩
  intro z hz
  have q := p (replaceY G z) (mem_filter.mp hz).2
  simpa [replaceY,applyRow,powers,col.coord _ (v hz),mul_comm] using q

/-- After discarding records by a constant factor, all marks have
short rational ordinates. A cubic graph found on any four or more
new marks gives a cubic on the same number of original marks. -/
theorem rational_model (col : Columns A N f) (cap : Green69.AtMostOnLine k A) (a : triples A T)
    (many : A.card^2 ≤ C*T.card) (an : A.Nonempty) (np : 0 < N)
    (hk : 0 < k) (cp : 0 < C) :
    ∃ j ≤ rounds (stage k C) A.card, ∃ B : Finset P, ∃ V : Finset Triple,
      B.card ≤ A.card ∧ Columns B N (fun x => ⌊x.1⌋₊) ∧ Green69.AtMostOnLine k B ∧
      smallModel B (modelBox N j) Prod.snd ∧ triples B V ∧
      A.card^2 ≤ factor k C * V.card ∧ returns A B := by
  obtain ⟨j,b,S,sub,U,_,t,d,G,m,r⟩ := small_dense col cap a many an np hk cp
  have h := col.mono sub
  have capS : Green69.AtMostOnLine k S := fun V v => cap V (v.trans sub)
  refine ⟨j,b,S.image (replaceY G),U.image (record G),card_image_le.trans (card_le_card sub),
    replace_columns h G,h.cap r (large_tests _) capS hk,?_,h.triples r (large_tests _) t,
    ?_,graph_returns h sub r⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact m x hx
  rw [card_image_of_injOn (h.record_inj t G)]
  exact d

end GreenAxis
end
