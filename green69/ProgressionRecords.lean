import SumCapture

/-! # Complete records and a common sum for one arithmetic projection

If one nonconstant real projection lies in an arithmetic progression of
length at most L n, the same genuine cubic graph contains all three marks
of at least c² n² of the supplied collinear triples. The hypothesis is
that at least δ n² ordered triples were supplied, and at most k points
lie on a line. This holds for sufficiently large n in terms of k, L and δ.
Abscissae may repeat and ordinates are arbitrary.

GreenAxis.progression_records gives the stronger statement allowing
any invertible projective frame defined at the marks with first coordinate
in a short integer interval. In that frame one cubic polynomial graph of
exact degree three covers a positive density of records, and the sums
of their first coordinates are all the same. The graph pulls back to a
cubic in the original coordinates. GreenAxis.abscissa_records gives
the constant-sum conclusion in unnormalized first coordinates.
-/

/- # Pulling back whole records under injective maps -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

lemma held_map {M : P → P} (g : triples A T) (s : B ⊆ A.image M)
    (inj : Set.InjOn M (↑A)) :
    ∃ Z ⊆ A, Z.image M=B ∧ Z.card=B.card ∧
      (held (T.image (byMap M)) B).card ≤ (held T Z).card := by
  let Z := A.filter fun x => M x ∈ B
  have v : Z ⊆ A := filter_subset ..
  have r : Z.image M=B := by
    ext x
    refine ⟨fun hx => ?_,fun hx => ?_⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hu).2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (s hx)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have a : Z.card=B.card :=
    (card_image_of_injOn (inj.mono (coe_subset.mpr v))).symm.trans (congrArg Finset.card r)
  refine ⟨Z,v,r,a,?_⟩
  apply le_trans _ (card_image_le (s:=held T Z) (f:=byMap M))
  apply card_le_card
  intro t ht
  obtain ⟨q,h⟩ := mem_filter.mp ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp q
  obtain ⟨x,y,z,_⟩ := g _ hu
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,mem_filter.mpr ⟨x,h.1⟩,
    mem_filter.mpr ⟨y,h.2.1⟩,mem_filter.mpr ⟨z,h.2.2⟩⟩,rfl⟩

lemma fullGraph.pull {M : P → P} (g : triples A T) (inj : Set.InjOn M (↑A))
    (p : 4*K ≤ n)
    (back : ∀ Z ⊆ A, 4 ≤ Z.card → polygraph (Z.image M) → polygraph Z)
    (h : fullGraph (A.image M) (T.image (byMap M)) n K) (np : 0 < n) :
    fullGraph A T n K := by
  obtain ⟨B,s,r,m,w⟩ := h
  obtain ⟨Z,v,b,a,t⟩ := held_map g s inj
  have kp := Nat.pos_of_mul_pos_right (np.trans_le m)
  have size : 4 ≤ Z.card := Nat.le_of_mul_le_mul_left (by rw [a,mul_comm K 4];exact p.trans m) kp
  refine ⟨Z,v,back _ v size (by rwa [b]),by rwa [a],w.trans ?_⟩
  exact Nat.mul_le_mul_left _ t

lemma fullGraph.relax (h : fullGraph B U m K) (sub : B ⊆ A) (q : U ⊆ T)
    (le : n ≤ C*m) : fullGraph A T n (C*K) := by
  obtain ⟨Z,b,r,w,t⟩ := h
  refine ⟨Z,b.trans sub,r,le.trans ((Nat.mul_le_mul_left _ w).trans_eq (mul_assoc ..).symm),?_⟩
  rw [mul_pow,mul_assoc]
  have v := Nat.pow_le_pow_left le 2
  rw [mul_pow] at v
  exact v.trans (Nat.mul_le_mul_left _ (t.trans (Nat.mul_le_mul_left _
    (card_le_card (held_mono Z q)))))

end GreenAxis
end

/- # Preserving the supplied records through rotation and interpolation -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

lemma held_covered (A B : Finset P) (T : Finset Triple) :
    (held (covered T A) B).card ≤ 3*(held T B).card := by
  let W := held T B
  have v : held (covered T A) B ⊆ W ∪ spin W ∪ spin (spin W) := by
    intro t ht
    obtain ⟨q,a,b,c⟩ := mem_filter.mp ht
    rcases mem_union.mp (mem_filter.mp q).1 with l|r
    · rcases mem_union.mp l with h|f
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,a,b,c⟩))
      obtain ⟨u,hu,rfl⟩ := mem_image.mp f
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem turn
        (show u ∈ W from mem_filter.mpr ⟨hu,c,a,b⟩)))
    obtain ⟨u,hu,rfl⟩ := mem_image.mp r
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mem_union_right _ (mem_image_of_mem turn (mem_image_of_mem turn
      (show v ∈ W from mem_filter.mpr ⟨hv,b,c,a⟩)))
  exact (card_le_card v).trans ((card_union_le ..).trans
    ((Nat.add_le_add_right (card_union_le ..) _).trans_eq (by simp only [spin_card];unfold W;ring)))

lemma fullGraph.rotate (h : fullGraph A (covered T B) n K) : fullGraph A T n (2*K) := by
  obtain ⟨Z,v,r,t,b⟩ := h
  refine ⟨Z,v,r,by linarith only [t],?_⟩
  apply b.trans
  apply (Nat.mul_le_mul_left _ (held_covered B Z T)).trans
  linarith only [Nat.zero_le (K^2*(held T Z).card)]

lemma Columns.poly_back (h : Columns A N f) (g : faithful A (tests N) G)
    (Z : Finset P) (sub : Z ⊆ A) (large : 4 ≤ Z.card)
    (p : polygraph (Z.image (replaceY G))) : polygraph Z := by
  have r : graph Z f G := by
    obtain ⟨w,p⟩ := p
    refine ⟨w,?_⟩
    intro x hx
    have q := p _ (mem_image_of_mem _ hx)
    simpa [replaceY,applyRow,powers,h.coord _ (sub hx),mul_comm] using q
  obtain ⟨w,p⟩ := h.graph_back g sub large r
  refine ⟨w,?_⟩
  intro x hx
  simpa [applyRow,powers,h.coord _ (sub hx),mul_comm] using p _ hx

lemma fullGraph.mono (h : fullGraph B U n K) (sub : B ⊆ A) (q : U ⊆ T) :
    fullGraph A T n K := by
  simpa only [one_mul] using h.relax sub q (show n ≤ 1*n by simp)

end GreenAxis
end

/- # Whole triples through the primitive chart and rational model -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

def recordCost (k C : ℕ) := 2*(2*graphCost k C)

def recordExtent (k C : ℕ) := required k C (graphCost k C)^2 + 4*recordCost k C+1

lemma AxisChart.full (h : AxisChart V (liftBound N (modelBox N r) s) k N s)
    (hk : 0 < k) (p : 0 < N) (x : N ≤ C*n)
    (b : Band k C n N (threshold k C (factor k C)) 66 r j s)
    (small : V.card ≤ n) (g : triples (V.image readPt) T)
    (dense : n^2 ≤ factor k C*T.card) (big : recordExtent k C ≤ n) :
    fullGraph (V.image readPt) T n (recordCost k C) := by
  unfold recordExtent at big
  have np : 0 < n := by omega
  have eq := card_image_of_injOn h.inj
  have a := g.bound h.cap
  rw [eq] at a
  have m := enough np small x b.lower (dense.trans (Nat.mul_le_mul_left _ a))
  have sp := b.scale
  obtain ⟨F,u,d,e⟩ := h.cover hk b.pos (by omega) b.upper b.large
    (m.trans_le (Nat.mul_le_mul_right _ b.upper)) b.light
  let B := V.image readPt
  let U := covered T (surface B F)
  have size := keep_density b.lower x small dense (e T g)
  have ends (t) (ht : t ∈ U) : value F t.1=0 ∧ value F t.2.1=0 := by
    obtain ⟨v,w⟩ := (mem_filter.mp ht).2
    exact ⟨(mem_filter.mp v).2,(mem_filter.mp w).2⟩
  have deg : F.totalDegree ≤ s^43 := d.trans
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sp)).trans (le_of_eq (by ring)))
  have room := room_of_slow (by omega : required k C (graphCost k C)^2 ≤ n)
    ((Nat.pow_le_pow_left deg 66).trans b.slow)
  exact (graph_capture_records h.col h.cap (covered_valid g _) hk p x np
    (eq.le.trans small) size u ends room).rotate

lemma rational_capture (col : Columns S N f) (cap : Green69.AtMostOnLine k S) (hk : 0 < k)
    (tr : triples S T) (p : 0 < N) (x : N ≤ C*n)
    (b : Band k C n N (threshold k C (factor k C)) 66 r j s)
    (small : S.card ≤ n) (dense : n^2 ≤ factor k C*T.card) (big : recordExtent k C ≤ n)
    (m : smallModel S (modelBox N r) Prod.snd) : fullGraph S T n (recordCost k C) := by
  obtain ⟨d,q,g⟩ := m.positive
  obtain ⟨V,h,w,t,e⟩ := g.lift col b.model cap hk
  let E := multiplier S d s
  have ep : 0 < E := mult_pos ..
  have u := scale_transfer col ep (modelBox N r)
  have a : AxisChart V (liftBound N (modelBox N r) s) k N s :=
    ⟨h,w,by rw [e];exact replace_columns col _⟩
  let Y := T.image (byMap (replaceY (rescale E (modelBox N r))))
  have v : triples (V.image readPt) Y := by rw [e];exact u.triples tr
  have z : n^2 ≤ factor k C*Y.card := by rwa [show Y.card=T.card from card_image_of_injOn (u.record_inj tr)]
  have l := a.full hk p x b (t.le.trans small) v z big
  rw [e] at l
  unfold recordExtent at big
  exact fullGraph.pull tr u.inj (by omega : 4*recordCost k C ≤ n)
    (fun _ _ _ a => scale_graph ep a) l (by omega)

end GreenAxis
end

/- # Complete records in short columns, allowing repeated first coordinates -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

theorem columns_full (k C : ℕ) (hk : 0 < k) (cp : 0 < C) :
    ∃ n₀, ∀ {A : Finset P} {N : ℕ} {f : P → ℕ} {T : Finset Triple}, n₀ ≤ A.card →
      Columns A N f → N ≤ C*A.card → Green69.AtMostOnLine k A → triples A T →
      A.card^2 ≤ C*T.card → fullGraph A T A.card (recordCost k C) := by
  obtain ⟨n₀,v⟩ := bands k C (threshold k C (factor k C)) 66
  refine ⟨n₀+recordExtent k C+1,?_⟩
  intro A N f T a h x cap g t
  have p : 0 < A.card := by omega
  have np := p.trans_le h.card
  obtain ⟨r,y,S,sub,U,z,u,m,G,i,w⟩ := small_dense h cap g t
    (card_pos.mp p) np hk cp
  obtain ⟨j,s,b⟩ := v A.card (by omega) N h.card x r y
  have c := h.mono sub
  have d : Green69.AtMostOnLine k S := fun V e => cap V (e.trans sub)
  have f' : smallModel (S.image (replaceY G)) (modelBox N r) Prod.snd := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact i y hy
  have n : A.card^2 ≤ factor k C*(U.image (record G)).card := by
    rwa [card_image_of_injOn (c.record_inj u G)]
  have l := rational_capture (replace_columns c G) (c.cap w (large_tests _) d hk) hk
    (c.triples w (large_tests _) u) np x b (card_image_le.trans (card_le_card sub))
    n (by omega) f'
  unfold recordExtent at a
  exact (fullGraph.pull u (c.inject G) (by omega : 4*recordCost k C ≤ A.card)
    (c.poly_back w) l p).mono sub z

def slotsCost (k C : ℕ) := shrinkCost k C*recordCost k (windowCost k C)

theorem window_full (k C : ℕ) (hk : 0 < k) :
    ∃ n₀ : ℕ, ∀ {A : Finset P} {N : ℕ} {f : P → Fin N} {T : Finset Triple},
      n₀ ≤ A.card → Window A N f → N ≤ C*A.card → Green69.AtMostOnLine k A →
      triples A T → A.card^2 ≤ C*T.card → fullGraph A T A.card (slotsCost k C) := by
  obtain ⟨n₀,h⟩ := columns_full k (windowCost k C) hk (Nat.succ_pos _)
  refine ⟨2*C*k^2+shrinkCost k C*n₀+1,?_⟩
  intro A N f T big col len cap g t
  obtain ⟨B,s,U,q,c,w,b⟩ := col.thin g hk cap
  have v := row_density (by omega : 2*C*k^2 ≤ A.card) t b
  have cb : Green69.AtMostOnLine k B := fun W u => cap W (u.trans s)
  have a := row_size w cb (by omega) (card_le_card s) v
  have m : N ≤ windowCost k C*B.card :=
    (len.trans (Nat.mul_le_mul_left _ a)).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold windowCost;omega))
  have small : n₀ ≤ B.card :=
    (Nat.lt_of_mul_lt_mul_left (show shrinkCost k C*n₀ < shrinkCost k C*B.card by omega)).le
  exact (h small c m cb w (((Nat.pow_le_pow_left (card_le_card s) 2).trans v).trans
    (Nat.mul_le_mul_right _ (by unfold windowCost;omega)))).relax s q a

end GreenAxis
end

/- # Exact degree and the constant sum of the three coordinates -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

structure CubicFunction where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def CubicFunction.val (g : CubicFunction) (x : ℝ) := g.a+g.b*x+g.c*x^2+g.d*x^3

def CubicFunction.onSet (g : CubicFunction) (A : Finset P) := ∀ p ∈ A, p.2=g.val p.1

def sumX (t : Triple) := t.1.1+t.2.1.1+t.2.2.1

lemma polygraph.form (h : polygraph A) : ∃ f : CubicFunction, f.onSet A := by
  obtain ⟨w,p⟩ := h
  refine ⟨⟨w 0,w 1,w 2,w 3⟩,?_⟩
  intro x hx
  rw [p _ hx]
  simp [CubicFunction.val,Fin.sum_univ_succ]
  ring

lemma CubicFunction.onSet.inj {g : CubicFunction} (h : g.onSet A) :
    Set.InjOn (fun p : P => p.1) (↑A) := by
  intro x hx y hy d
  exact Prod.ext d ((h _ hx).trans ((congrArg g.val d).trans (h _ hy).symm))

lemma CubicFunction.onSet.sum {g : CubicFunction} (h : g.onSet A)
    (a : triples A T) (ht : t ∈ T) : g.c+g.d*sumX t=0 := by
  obtain ⟨u,v,w,i,j,l,c⟩ := a _ ht
  have x : t.1.1-t.2.1.1 ≠ 0 := sub_ne_zero.mpr (fun z => i (h.inj u v z))
  have y : t.1.1-t.2.2.1 ≠ 0 := sub_ne_zero.mpr (fun z => j (h.inj u w z))
  have z : t.2.1.1-t.2.2.1 ≠ 0 := sub_ne_zero.mpr (fun e => l (h.inj v w e))
  have e := axis_zero c
  simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub,h _ u,h _ v,h _ w,CubicFunction.val] at e
  apply (mul_eq_zero.mp (show (t.1.1-t.2.1.1)*(t.1.1-t.2.2.1)*(t.2.1.1-t.2.2.1)*
    (g.c+g.d*sumX t)=0 from ?_)).resolve_left (mul_ne_zero (mul_ne_zero x y) z)
  unfold sumX
  linarith only [e]

lemma CubicFunction.onSet.nonzero {g : CubicFunction} (h : g.onSet B)
    (cap : Green69.AtMostOnLine k A) (s : B ⊆ A) (p : k < B.card)
    (a : triples B T) (t : T.Nonempty) : g.d ≠ 0 := by
  intro e
  obtain ⟨i,hi⟩ := t
  have c : g.c=0 := by simpa [e] using h.sum a hi
  apply p.not_ge
  apply capped_of_green cap B s (0,g.a) (1,g.b)
  intro x hx
  refine ⟨x.1,?_⟩
  ext <;> simp [h _ hx,CubicFunction.val,c,e,mul_comm]

end GreenAxis
end

/- # Returning the same marks and their summed parameter to the original chart -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}
variable {M : Frame}

lemma polygraph.onCubic (h : polygraph B) : Green69.OnCubic B := by
  obtain ⟨w,f⟩ := h
  refine ⟨curveGraph w,curve_ne w,curve_degree w,?_⟩
  intro x hx
  rw [curve_value,sub_eq_zero]
  exact f _ hx

lemma Frame.defined.pull_set (d : M.defined A) (s : B ⊆ A)
    (h : Green69.OnCubic (B.image M.point)) : Green69.OnCubic B := by
  obtain ⟨F,u,v,z⟩ := h
  refine ⟨M.change F,Frame.change_ne F d.1 u,(M.change_degree F).trans v,?_⟩
  intro x hx
  change value (M.change F) x=0
  rw [Frame.change_val F (d.2 x (s hx))]
  exact mul_eq_zero_of_right _ (z _ (mem_image_of_mem M.point hx))

def onChart (M : Frame) (T : Finset Triple) (B : Finset P) :=
  ∃ g : CubicFunction, g.d ≠ 0 ∧ g.onSet (B.image M.point) ∧
    ∀ t ∈ held T B, sumX (byMap M.point t) = -g.c/g.d

lemma on_chart (d : M.defined A) (cap : Green69.AtMostOnLine k A) (hk : 0 < k)
    (q : triples A T) (s : B ⊆ A)
    (p : k < B.card) (r : polygraph (B.image M.point)) (u : (held T B).Nonempty) :
    onChart M T B := by
  have v := d.transfer
  have h : triples (B.image M.point) ((held T B).image (byMap M.point)) := by
    have t : Transfer B M.point :=
      ⟨v.inj.mono (coe_subset.mpr s),fun a b c => v.det (s a) (s b) (s c)⟩
    exact t.triples (held_valid B q)
  obtain ⟨g,f⟩ := r.form
  have big : k < (B.image M.point).card := by
    rwa [card_image_of_injOn (v.inj.mono (coe_subset.mpr s))]
  have e := f.nonzero (v.cap cap hk) (image_subset_image s) big h (u.image _)
  refine ⟨g,e,f,?_⟩
  intro t ht
  apply (eq_div_iff e).mpr
  linarith only [f.sum h (mem_image_of_mem _ ht)]

end GreenAxis
end

/- # Complete records in any projective frame with short integer columns -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

theorem arithmetic_records (k C : ℕ) (hk : 0 < k) :
    ∃ n₀, ∀ {A : Finset P} {T : Finset Triple} {N : ℕ} {M : Frame},
      n₀ ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      M.defined A → N ≤ C*A.card → (∀ p ∈ A, ∃ i : Fin N, (M.point p).1=(i.val:ℝ)) →
      ∃ B ⊆ A, Green69.OnCubic B ∧ onChart M T B ∧
        A.card ≤ slotsCost k C*B.card ∧ A.card^2 ≤ (slotsCost k C)^2*(held T B).card := by
  obtain ⟨n₀,h⟩ := window_full k C hk
  refine ⟨n₀+slotsCost k C*k+1,?_⟩
  intro A T N M big cap g t u len q
  have np : 0 < A.card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp np
  obtain ⟨i,_⟩ := q p hp
  have _ : Nonempty (Fin N) := ⟨i⟩
  have v (x) (hx : x ∈ A.image M.point) : ∃ i : Fin N, (i.val:ℝ)=x.1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,e⟩ := q y hy
    exact ⟨i,e.symm⟩
  choose! f a using v
  have d := u.transfer
  have b := card_image_of_injOn d.inj
  have r := card_image_of_injOn (d.record_inj g)
  have w : Window (A.image M.point) N f := ⟨a⟩
  have full := h (by rw [b];omega) w (by rwa [b]) (d.cap cap hk)
    (d.triples g) (by rwa [b,r])
  rw [b] at full
  obtain ⟨Y,s,m,j,e⟩ := full
  obtain ⟨B,sub,z,y,l⟩ := held_map g s d.inj
  have poly : polygraph (B.image M.point) := by rwa [z]
  have size : k < B.card := by
    rw [y]
    exact Nat.lt_of_mul_lt_mul_left (show slotsCost k C*k < slotsCost k C*Y.card by omega)
  have mass := e.trans (Nat.mul_le_mul_left _ l)
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos np 2).trans_le mass))
  exact ⟨B,sub,u.pull_set sub poly.onCubic,on_chart u cap hk g sub size poly ne,by rwa [y],mass⟩

end GreenAxis
end

/- # Complete triples and a common sum for one arithmetic projection -/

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
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

/-- For any supplied dense table of collinear triples, one genuine cubic
graph in the chosen coordinates carries at least c² n² of those triples,
including all three marks. The first coordinates of every such triple have
the same sum. Neither the frame nor the table needs to be fixed in advance. -/
theorem progression_records (k L : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀, ∀ {A : Finset P} {T : Finset Triple} {N : ℕ} {M : Frame},
      n₀ ≤ A.card → Green69.AtMostOnLine k A → triples A T → δ*(A.card:ℝ)^2 ≤ T.card →
      M.defined A → N ≤ L*A.card → (∀ p ∈ A, ∃ i : Fin N, (M.point p).1=(i.val:ℝ)) →
      ∃ B ⊆ A, Green69.OnCubic B ∧ onChart M T B ∧
        c*A.card ≤ B.card ∧ (c*A.card)^2 ≤ (held T B).card := by
  obtain ⟨C,mass⟩ := density_integer hd
  obtain ⟨n₀,h⟩ := arithmetic_records (k+1) (C+L) (Nat.succ_pos _)
  let D := slotsCost (k+1) (C+L)+1
  have p : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from Nat.succ_pos _)
  refine ⟨(D:ℝ)⁻¹,by positivity,n₀,?_⟩
  intro A T N M n cap g t u l q
  obtain ⟨B,s,r,z,b,v⟩ := h n (fun W sub col => (cap W sub col).trans (Nat.le_succ _)) g
    ((mass _ _ t).trans (Nat.mul_le_mul_right _ (by omega))) u
    (l.trans (Nat.mul_le_mul_right _ (by omega))) q
  have b' : A.card ≤ D*B.card := b.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have v' : A.card^2 ≤ D^2*(held T B).card :=
    v.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 2))
  refine ⟨B,s,r,z,(inv_mul_le_iff₀ p).mpr (by exact_mod_cast b'),?_⟩
  rw [mul_pow,inv_pow,inv_mul_le_iff₀ (pow_pos p 2)]
  exact_mod_cast v'

/-- The assertion for real first coordinates in any short progression. -/
theorem abscissa_records (k L : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀, ∀ {A : Finset P} {T : Finset Triple} {N : ℕ} {a d : ℝ},
      n₀ ≤ A.card → Green69.AtMostOnLine k A → triples A T → δ*(A.card:ℝ)^2 ≤ T.card →
      d ≠ 0 → N ≤ L*A.card → (∀ p ∈ A, ∃ i : Fin N, p.1=a+d*i.val) →
      ∃ B ⊆ A, Green69.OnCubic B ∧ c*A.card ≤ B.card ∧ (c*A.card)^2 ≤ (held T B).card ∧
        ∃ s : ℝ, ∀ t ∈ held T B, sumX t=s := by
  obtain ⟨c,p,n₀,h⟩ := progression_records k L δ hd
  refine ⟨c,p,n₀,?_⟩
  intro A T N a d n cap g t u l q
  let M : Frame := ⟨⟨1,0,-a⟩,⟨0,d,0⟩,⟨0,0,d⟩⟩
  have defn : M.defined A := ⟨by simp [M,Frame.det,u],fun x _ => by simp [M,Row.atPt,u]⟩
  have first (p : P) : (M.point p).1=(p.1-a)/d := by simp [M,Frame.point,Row.atPt,sub_eq_add_neg]
  have z (x) (hx : x ∈ A) : ∃ i : Fin N, (M.point x).1=(i.val:ℝ) := by
    obtain ⟨i,w⟩ := q _ hx
    refine ⟨i,?_⟩
    rw [first,w,div_eq_iff u]
    ring
  obtain ⟨B,b,r,⟨f,_,_,e⟩,m,v⟩ := h n cap g t defn l z
  refine ⟨B,b,r,m,v,d*(-f.c/f.d)+3*a,?_⟩
  intro i hi
  rw [← e i hi]
  simp only [byMap,sumX,first]
  field_simp
  ring

end GreenAxis
end
