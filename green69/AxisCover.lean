import AxisDivisors

/-! # Covering two actual marks of nearly every collinear triple

At a fixed scale erase the zero set of any nonzero polynomial of small
bidegree that still contains many marks. The remainder is thin, so
determinant sampling works there. Each crossing from the remainder to
an erased layer forces a large prime divisor of a nonzero integer test
at its starting point. The test comes from the same bounded integral
specialization used for the rational drawing.

See GreenAxis.AxisChart.cover. The output curve is independent of the
choice of triples. The explicit hypotheses on the parameters are in
GreenAxis.Light.
-/

/- # Restricting large prime pairs to subsets of the chart -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenGrid (Index respect sampling singular_bound thin loss bitCost neighborBound)
variable {L Y : Finset Ray} {B : Finset P} {c : Index d → ℝ} {Z m r : ℕ}

def linked (W : ℕ) (a b : Ray) := hasLarge W a b ∧ a.z.Coprime b.z

def links (M V : Finset Ray) (W : ℕ) := (M ×ˢ V).filter fun z => linked W z.1 z.2

lemma linked.symm (e : linked W a b) : linked W b a := by
  obtain ⟨⟨ne,p,hp,big,t⟩,q⟩ := e
  exact ⟨⟨ne.symm,p,hp,big,t.flip⟩,q.symm⟩

lemma gigantic_iff :
    q ∈ gigantic V W ↔ linked W q.1.val q.2.val := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨a,b⟩ := mem_inter.mp h
    exact ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,mem_filter.mpr
    ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,fun e => h.1.1 (congrArg Subtype.val e)⟩,h.2⟩⟩

lemma links_to_chart (V : Finset Ray) (W : ℕ) :
    (links V V W).card ≤ (gigantic V W).card := by
  apply le_trans _ (card_image_le (f:=fun q : ↥V × ↥V => (q.1.val,q.2.val)))
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨e,g⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_product.mp e
  exact mem_image.mpr ⟨(⟨x,a⟩,⟨y,b⟩),gigantic_iff.mpr g,rfl⟩

lemma miss_links (all : ∀ a ∈ V, readPt a ∉ B → a ∈ M) (W : ℕ) :
    (miss B (gigantic V W)).card ≤ 2*(links M V W).card := by
  have b : ((links M V W) ∪ ((links M V W).image Prod.swap)).card ≤ 2*(links M V W).card :=
    (card_union_le ..).trans (by rw [two_mul];exact Nat.add_le_add_left card_image_le _)
  apply le_trans _ b
  apply card_le_card_of_injOn (fun p : ↥V × ↥V => (p.1.val,p.2.val))
  · intro p hp
    obtain ⟨e,n⟩ := mem_filter.mp hp
    have q := gigantic_iff.mp e
    by_cases h : readPt p.1.val ∈ B
    · have a := all _ p.2.property (fun v => n ⟨h,v⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(p.2.val,p.1.val),
        mem_filter.mpr ⟨mem_product.mpr ⟨a,p.1.property⟩,q.symm⟩,rfl⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨all _ p.1.property h,p.2.property⟩,q⟩)
  exact fun _ _ _ _ e => Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)

def close (V : Finset Ray) (W p : ℕ) (x y : ↥V) :=
  W < p ∧ label x.val ≡ label y.val [MOD p]

lemma AxisChart.neighbors (h : AxisChart V H k N s) (sub : M ⊆ V) (W : ℕ) :
    neighborBound ↥M (close M W) (N/(W+1)+1) := by
  intro p _ y
  by_cases a : W < p
  · let f (x : ↥M) : ↥V := ⟨x.val,sub x.property⟩
    apply le_trans _ ((h.near p (f y)).trans
      (Nat.add_le_add_right (Nat.div_le_div_left a (Nat.succ_pos W)) 1))
    apply card_le_card_of_injOn f
    · exact fun _ e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.2⟩
    exact fun _ _ _ _ e => Subtype.ext (congrArg (fun x : ↥V => x.val) e)
  simp [close,a]

end GreenAxis
end

/- # Determinant sampling on the cofactor-free part of a projection -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenGrid (Index respect sampling singular_bound thin loss bitCost neighborBound)
variable {L Y : Finset Ray} {B : Finset P} {c : Index d → ℝ} {Z m r : ℕ}

lemma AxisChart.color (h : AxisChart V H k N s) (sub : M ⊆ V) (W : ℕ) :
    ∃ key : ↥M → ↥M → ℕ, tagged M W key ∧ respect key (close M W) ∧
      GreenGrid.positive key = gigantic M W := by
  let f (a b : ↥M) := if e : linked W a.val b.val then e.1.2.choose else 0
  have prop (a b : ↥M) (nz : f a b ≠ 0) :
      Nat.Prime (f a b) ∧ W < f a b ∧ agree (f a b) a.val b.val ∧
        a.val.z.Coprime b.val.z := by
    by_cases e : linked W a.val b.val
    · simp only [f,dif_pos e]
      obtain ⟨p,q,r⟩ := e.1.2.choose_spec
      exact ⟨p,q,r,e.2⟩
    exact (nz (dif_neg e)).elim
  refine ⟨f,?_,?_,?_⟩
  · intro a b nz
    obtain ⟨p,q,r,_⟩ := prop a b nz
    exact ⟨p,q,r⟩
  · intro a b nz
    obtain ⟨_,q,e,c⟩ := prop a b nz
    have g := h.congr (sub a.property) (sub b.property) e c
    exact ⟨⟨q,g⟩,q,g.symm⟩
  ext q
  rw [gigantic_iff]
  simp only [GreenGrid.positive,mem_filter,mem_univ,true_and]
  by_cases e : linked W q.1.val q.2.val
  · simp only [f,dif_pos e,e,iff_true]
    exact e.1.2.choose_spec.1.ne_zero
  simp [f,e]

theorem AxisChart.sample (h : AxisChart V H k N s) (sub : M ⊆ V) (hd : 2 ≤ d)
    (t : thin (rows M d) Z) (W : ℕ) :
    d^2 * (links M M W).card ≤
      2*loss (d^2) (N/(W+1)+1) Z * d^2 * M.card + 2*(bitCost H d*2)*M.card^2 := by
  rcases M.eq_empty_or_nonempty with u|ne
  · simp [u,links]
  have _ : Nonempty ↥M := ne.to_subtype
  obtain ⟨key,tag,rule,e⟩ := h.color sub W
  have count : Fintype.card (Index d)=d^2 := by simp [Index,sq]
  have b : 2 ≤ Fintype.card (Index d) := by rw [count]; nlinarith
  have a := sampling b rule (h.neighbors sub W) (singular_bound t)
    (fun f hf => colors_le (GreenContent.chart_sub h.toChart sub) tag hf)
  rw [count,e,Fintype.card_coe] at a
  exact (Nat.mul_le_mul_left _ (links_to_chart M W)).trans a

end GreenAxis
end

/- # Short integer tests for vanishing on a homogeneous row -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenGrid (Index respect sampling singular_bound thin loss bitCost neighborBound)
variable {L Y : Finset Ray} {B : Finset P} {c : Index d → ℝ} {Z m r : ℕ}

def enumeration (d : ℕ) : Fin (d^2) ≃ Index d :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Index d)=d^2 from by simp [Index,sq])).symm

def evalRow (c : Index d → ℝ) (a : Ray) := ∑ j, (power d a j:ℝ)*c j

def coordinates (d : ℕ) (a : Ray) (i : Fin (d^2)) := power d a (enumeration d i)

def amp (H d : ℕ) := (H+1)^(2*d)

def valBound (H d : ℕ) := d^2*(amp H d*maxCoord (d^2) (amp H d))

lemma evalRow_eq (c : Index d → ℝ) (a : Ray) :
    evalRow c a = applyRow (coordinates d a) (c ∘ enumeration d) :=
  (Equiv.sum_comp (enumeration d) (fun j => (power d a j:ℝ)*c j)).symm

lemma row_short (h : Chart V H k) (ha : a ∈ V) (d : ℕ) :
    short (amp H d) (coordinates d a) := by
  intro i
  have b := h.small_entry (fun _ => ⟨a,ha⟩) (enumeration d i) (enumeration d i)
  change |coordinates d a i| ≤ (amp H d:ℤ) at b
  rw [← Int.natCast_natAbs] at b
  exact_mod_cast b

theorem row_test (h : Chart V H k) (c : Index d → ℝ) :
    ∃ z, ∀ a ∈ V, (intRow (coordinates d a) z).natAbs ≤ valBound H d ∧
      (evalRow c a=0 ↔ intRow (coordinates d a) z=0) := by
  have ap : 0 < amp H d := by unfold amp; positivity
  obtain ⟨z,u,hz⟩ := specialize (c ∘ enumeration d) ap
  refine ⟨z,?_⟩
  intro a ha
  have p := row_short h ha d
  exact ⟨intRow_size p u,by rw [evalRow_eq];exact hz _ p⟩

lemma monomial_mod (j : Index d) {t : ℤ}
    (x : (a.x:ℤ) ≡ t*b.x [ZMOD p]) (y : (a.y:ℤ) ≡ t*b.y [ZMOD p])
    (z : (a.z:ℤ) ≡ t*b.z [ZMOD p]) :
    (power d a j : ZMod p) = (t:ZMod p)^(2*d) * (power d b j : ZMod p) := by
  unfold power GreenGrid.powers xy
  dsimp only
  rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_pow,
    (ZMod.intCast_eq_intCast_iff ..).mpr x,(ZMod.intCast_eq_intCast_iff ..).mpr y,
    (ZMod.intCast_eq_intCast_iff ..).mpr z]
  push_cast
  rw [← degree_sum j,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  ring

lemma from_zero {z : Fin (d^2) → ℤ} (h : primitive b) (e : agree p a b)
    (u : intRow (coordinates d b) z = 0) : p ∣ (intRow (coordinates d a) z).natAbs := by
  obtain ⟨t,x,y,w⟩ := proportional e h
  have q : (intRow (coordinates d a) z:ZMod p) =
      (t:ZMod p)^(2*d)*(intRow (coordinates d b) z:ZMod p) := by
    simp only [intRow,coordinates,Int.cast_sum,Int.cast_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [monomial_mod _ x y w,mul_assoc]
  rw [u,Int.cast_zero,mul_zero] at q
  exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp q)

end GreenAxis
end

/- # Crossing an algebraic layer forces a prime divisor of a nonzero test -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenGrid (Index respect sampling singular_bound thin loss bitCost neighborBound)
variable {L Y : Finset Ray} {B : Finset P} {c : Index d → ℝ} {Z m r : ℕ}

def spots (V : Finset Ray) (W p : ℕ) (a : Ray) :=
  V.filter fun b => W < p ∧ label b ≡ label a [MOD p]

lemma AxisChart.spots_bound (h : AxisChart V H k N s) (ha : a ∈ V) (W p : ℕ) :
    (spots V W p a).card ≤ N/(W+1)+1 := by
  by_cases b : W < p
  · have count := h.near p ⟨a,ha⟩
    apply le_trans _ (count.trans (Nat.add_le_add_right
      (Nat.div_le_div_left b (Nat.succ_pos W)) 1))
    apply le_trans _ (card_image_le (f:=fun a : ↥V => a.val))
    apply card_le_card
    intro x hx
    obtain ⟨e,_,m⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨⟨x,e⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
  simp [spots,b]

def crossCost (H N W d : ℕ) := Nat.clog 2 (valBound H d) * (N/(W+1)+1)

def across (V : Finset Ray) (W : ℕ) (a : Ray) (c : Index d → ℝ) :=
  V.filter fun b => linked W a b ∧ evalRow c b=0

theorem AxisChart.cross (h : AxisChart V H k N s) (ha : a ∈ V) (e : evalRow c a ≠ 0)
    (W : ℕ) : (across V W a c).card ≤ crossCost H N W d := by
  obtain ⟨z,u⟩ := row_test h.toChart c
  let m := (intRow (coordinates d a) z).natAbs
  have mp : 0 < m := Int.natAbs_pos.mpr (fun x => e ((u _ ha).2.mpr x))
  have b : m.primeFactors.card ≤ Nat.clog 2 (valBound H d) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((GreenGrid.factor_bound _ mp).trans ((u _ ha).1.trans
        (Nat.le_pow_clog (by decide : 1 < 2) _)))
  have sub : across V W a c ⊆ m.primeFactors.biUnion fun p => spots V W p a := by
    intro x hx
    obtain ⟨y,⟨⟨_,p,hp,k,r⟩,cop⟩,t⟩ := mem_filter.mp hx
    have dv : p ∣ m := from_zero (h.prim _ y) r ((u _ y).2.mp t)
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dv,mp.ne'⟩,
      mem_filter.mpr ⟨y,k,(h.congr ha y r cop).symm⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply le_trans _ (Nat.mul_le_mul_right _ b)
  exact sum_le_card_nsmul _ _ _ (fun p _ => h.spots_bound ha W p)

lemma AxisChart.layer_edges (h : AxisChart V H k N s) (ml : M ⊆ V) (lv : L ⊆ V)
    (out : ∀ a ∈ M, evalRow c a ≠ 0) (inside : ∀ b ∈ L, evalRow c b=0) (W : ℕ) :
    (links M L W).card ≤ M.card * crossCost H N W d := by
  apply part_le (f:=Prod.fst) (fun _ e => (mem_product.mp (mem_filter.mp e).1).1)
  intro x hx
  apply le_trans _ (h.cross (ml hx) (out _ hx) W)
  apply card_le_card_of_injOn Prod.snd
  · intro t ht
    obtain ⟨b,e⟩ := mem_filter.mp ht
    obtain ⟨z,y⟩ := mem_filter.mp b
    have a := (mem_product.mp z).2
    exact mem_filter.mpr ⟨lv a,e ▸ y,inside _ a⟩
  exact fun _ h _ g eq => Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) eq

end GreenAxis
end

/- # Turning homogeneous row cuts into plane curves -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenGrid (Index respect sampling singular_bound thin loss bitCost neighborBound)
variable {L Y : Finset Ray} {B : Finset P} {c : Index d → ℝ} {Z m r : ℕ}

open GreenGrid (combo combo_ne combo_degree gridMon_apply_zero gridMon_apply_one)
open MvPolynomial
variable {F G : Curve}

lemma read_combo (ha : 0 < a.z) (c : Index d → ℝ) :
    (a.z:ℝ)^(2*d)*value (combo c) (readPt a) = evalRow c a := by
  rw [value,combo,map_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
    gridMon_apply_zero,gridMon_apply_one]
  simp only [atPt,readPt,power,GreenGrid.powers,xy,Matrix.cons_val_zero,Matrix.cons_val_one,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,div_pow]
  rw [← degree_sum j,pow_add,pow_add]
  field_simp

lemma valid_cut (ha : 0 < a.z) (g : evalRow c a=0) :
    value (combo c) (readPt a)=0 :=
  (mul_eq_zero.mp ((read_combo ha c).trans g)).resolve_left (by positivity)

def layer (V : Finset Ray) (c : Index d → ℝ) :=
  V.filter fun a => evalRow c a=0

lemma heavy_cut (t : ¬ thin (rows V d) Z) :
    ∃ c : Index d → ℝ, c ≠ 0 ∧ Z < (layer V c).card := by
  unfold thin at t
  push Not at t
  obtain ⟨c,nz,h⟩ := t
  refine ⟨c,nz,h.trans_le ?_⟩
  apply card_le_card_of_injOn Subtype.val
  · intro a ha
    exact mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
  exact Subtype.val_injective.injOn

lemma links_split (M V L : Finset Ray) (W : ℕ) :
    (links M V W).card ≤ (links M (V \ L) W).card+(links M L W).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro t ht
  obtain ⟨e,g⟩ := mem_filter.mp ht
  obtain ⟨a,b⟩ := mem_product.mp e
  by_cases q : t.2 ∈ L
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨a,q⟩,g⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨a,mem_sdiff.mpr ⟨b,q⟩⟩,g⟩)

def surface (A : Finset P) (F : Curve) := A.filter fun x => value F x=0

lemma extend_surface (h : Chart V H k) (s : Y ⊆ V)
    (u : ∀ a ∈ Y \ layer Y c, value F (readPt a) ≠ 0 → a ∈ M) :
    ∀ a ∈ Y, value (F*combo c) (readPt a) ≠ 0 → a ∈ M := by
  intro a ha e
  rw [value,map_mul] at e
  apply u _ (mem_sdiff.mpr ⟨ha,?_⟩) (left_ne_zero_of_mul e)
  intro z
  exact right_ne_zero_of_mul e (valid_cut (h.pos _ (s ha)) (mem_filter.mp z).2)

end GreenAxis
end

/- # Erasing rich curves while bounding the remaining large-prime incidences -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenGrid (Index respect sampling singular_bound thin loss bitCost neighborBound)
variable {L Y : Finset Ray} {B : Finset P} {c : Index d → ℝ} {Z m r : ℕ}

open GreenGrid (combo combo_ne combo_degree gridMon_apply_zero gridMon_apply_one)
open MvPolynomial
variable {F G : Curve}

def reduction (Y : Finset Ray) (H N W d Z r : ℕ) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ r*(2*d) ∧ ∃ M ⊆ Y,
    (∀ a ∈ Y, value F (readPt a) ≠ 0 → a ∈ M) ∧ thin (rows M d) Z ∧
    (links M Y W).card ≤ (links M M W).card + r*M.card*crossCost H N W d

lemma trivial_reduction (t : thin (rows Y d) Z) :
    reduction Y H N W d Z r :=
  ⟨1,one_ne_zero,by simp,Y,Subset.rfl,fun _ e _ => e,t,Nat.le_add_right ..⟩

lemma AxisChart.next_layer (h : AxisChart V H k N s) (sub : Y ⊆ V) (ne : c ≠ 0)
    (ih : reduction (Y \ layer Y c) H N W d Z r) : reduction Y H N W d Z (r+1) := by
  obtain ⟨F,u,b,M,m,e,t,f⟩ := ih
  have g : M ⊆ Y := m.trans sdiff_subset
  have out (a) (ha : a ∈ M) : evalRow c a ≠ 0 := by
    intro w
    exact (mem_sdiff.mp (m ha)).2 (mem_filter.mpr ⟨g ha,w⟩)
  have pay := h.layer_edges (g.trans sub) (show layer Y c ⊆ V from (filter_subset _ Y).trans sub)
    out (fun _ q => (mem_filter.mp q).2) W
  refine ⟨F*combo c,mul_ne_zero u (combo_ne ne),?_,M,g,extend_surface h.toChart sub e,t,?_⟩
  · rw [add_mul,one_mul]
    exact (totalDegree_mul ..).trans (Nat.add_le_add b (combo_degree _))
  apply (links_split M Y (layer Y c) W).trans
  exact (Nat.add_le_add f pay).trans (le_of_eq (by ring))

/-- Each cut erases at least Z+1 new points. Every remaining point is
off every erased curve, and so its incident primes are controlled
separately for every erased layer. -/
theorem AxisChart.greedy (h : AxisChart V H k N s) (sub : Y ⊆ V)
    (room : Y.card < (r+1)*(Z+1)) (W d : ℕ) : reduction Y H N W d Z r := by
  induction r generalizing Y with
  | zero =>
    apply trivial_reduction
    by_contra v
    obtain ⟨c,_,b⟩ := heavy_cut v
    have : Z < Y.card := b.trans_le (card_le_card (filter_subset _ _))
    simp at room
    omega
  | succ r ih =>
    by_cases v : thin (rows Y d) Z
    · exact trivial_reduction v
    obtain ⟨c,ne,b⟩ := heavy_cut v
    apply h.next_layer sub ne
    apply ih (sdiff_subset.trans sub)
    have z := card_sdiff_add_card_eq_card (show layer Y c ⊆ Y from filter_subset ..)
    rw [add_mul (r+1),one_mul] at room
    omega

end GreenAxis
end

/- # A finite criterion for covering pairs with a single real curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenGrid (Index respect sampling singular_bound thin loss bitCost neighborBound)
variable {L Y : Finset Ray} {B : Finset P} {c : Index d → ℝ} {Z m r : ℕ}

structure Light (H N W d Z r s : ℕ) : Prop where
  degree : 2 ≤ d
  room : N < (r+1)*(Z+1)
  samples : s*loss (d^2) (N/(W+1)+1) Z ≤ 3*N
  bits : s*bitCost H d ≤ 4*d^2
  switches : s*r*crossCost H N W d ≤ N

lemma AxisChart.inside (h : AxisChart V H k N s) (sub : M ⊆ V)
    (t : thin (rows M d) Z) (l : Light H N W d Z r s) :
    s*(links M M W).card ≤ 22*N*M.card := by
  have b := h.sample sub l.degree t W
  have a := (card_le_card sub).trans h.card
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) l.degree
  apply Nat.le_of_mul_le_mul_left _ (pow_pos dp 2)
  linarith only [Nat.mul_le_mul_left s b,Nat.mul_le_mul_right (d^2*M.card) l.samples,
    Nat.mul_le_mul_right (M.card^2) l.bits,Nat.mul_le_mul_right (d^2*M.card) a]

theorem AxisChart.cover_pairs (h : AxisChart V H k N s) (l : Light H N W d Z r s) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ r*(2*d) ∧
      s*(miss (surface (V.image readPt) F) (gigantic V W)).card ≤ 46*N*V.card := by
  obtain ⟨F,u,b,M,sub,e,t,g⟩ := h.greedy Subset.rfl (h.card.trans_lt l.room) W d
  have c := h.inside sub t l
  have f : ∀ a ∈ V, readPt a ∉ surface (V.image readPt) F → a ∈ M :=
    fun a ha x => e a ha (fun y => x (mem_filter.mpr ⟨mem_image_of_mem _ ha,y⟩))
  refine ⟨F,u,b,?_⟩
  apply (Nat.mul_le_mul_left _ (miss_links f W)).trans
  linarith only [c,Nat.mul_le_mul_left s g,Nat.mul_le_mul_right M.card l.switches,
    Nat.mul_le_mul_left N (card_le_card sub)]

def sieveCost (k : ℕ) := 1+101*k^3

/-- Only records with at most one mark on the curve are charged. -/
theorem AxisChart.cover (h : AxisChart V H k N s) (hk : 0 < k)
    (hj : 0 < j) (sp : 0 < s) (le : s ≤ 2^j) (big : GreenLattice.start k j ≤ N)
    (many : N < 2^j*V.card) (l : Light H N ((2^j)^100) d Z r s) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ r*(2*d) ∧
    ∀ T, triples (V.image readPt) T →
      s*(T.filter (few (surface (V.image readPt) F))).card ≤ sieveCost k*N*V.card := by
  obtain ⟨F,u,b,v⟩ := h.cover_pairs l
  refine ⟨F,u,b,?_⟩
  intro T g
  apply (h.cover_bound hk hj sp le big many (g.sub (filter_subset _ _))
    (fun _ z => (mem_filter.mp z).2)).trans
  unfold sieveCost
  linarith only [Nat.mul_le_mul_right (k^3) v]

end GreenAxis
end
