import TriangularPatches

/-! # From regular grids to many rich angular windows

For each flag at a triple crossing, inspect the h preceding and h
following crossings on its own line. Count the flag if there is an
irreducible cubic containing its triple and at least s distinct third
marks from nearby triples on that cubic. A double count over all clean
patches and all their positions gives a positive density of such flags
when the ordinary-line deficit is sufficiently small, h sufficiently
large and s/h sufficiently small. See GreenNear.Scene.near_density.

For the next step all orders of the triple crossings give a partial
Latin table. Every label of a random-sample cell occupies an interval
along any one line. The proof in Scene.convex_cell treats unobserved
crossings and ties explicitly.
-/

/- # A trace of nearby triple crossings on one cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}

/-- Look at h positions in each direction on the current line. -/
def near (X : Scene) (h : ℕ) (d e : Flag) :=
  X.proper e ∧ e.p=d.p ∧ X.tick d ≤ X.tick e+h ∧ X.tick e ≤ X.tick d+h

def trace (X : Scene) (h : ℕ) (G : Curve) (d : Flag) :=
  (X.flags.filter fun e => X.near h d e ∧ carried (X.record e) G).image X.third

def repeats (X : Scene) (h s : ℕ) (d : Flag) :=
  X.proper d ∧ ∃ G, trueCubic G ∧ carried (X.record d) G ∧ s ≤ (X.trace h G d).card

def echoes (X : Scene) (h s : ℕ) := X.flags.filter (X.repeats h s)
def roots (X : Scene) (h : ℕ) := X.flags \ X.faults (width h)

lemma is_root : d ∈ X.roots h ↔ X.valid h d := mem_sdiff

lemma is_echo : d ∈ X.echoes h s ↔ X.repeats h s d :=
  ⟨fun l => (mem_filter.mp l).2,fun l => mem_filter.mpr ⟨l.1.1,l⟩⟩

lemma valid.nearby (u : X.valid h d) (p : a ∈ rect h) (q : b ∈ rect h) (l : a.2=b.2) :
    X.near h (X.grid d a.1 a.2) (X.grid d b.1 b.2) := by
  refine ⟨u.good q,?_⟩
  have v := pos_iff.mp p
  have w := pos_iff.mp q
  have t := clean.col (show X.clean (12*h+4) d from u) (i:=b.2) (j:=8*h) (by omega)
  obtain ⟨pa,_,ra⟩ := along_straight t (i:=a.1) (by omega)
  obtain ⟨pb,_,rb⟩ := along_straight t (i:=b.1) (by omega)
  rw [l,grid,grid]
  exact ⟨pb.trans pa.symm,by grind⟩

def rowMiss (X : Scene) (h s : ℕ) (d : Flag) (G : Curve) :=
  (rect h).filter fun a => carried (X.item d a) G ∧ X.grid d a.1 a.2 ∉ X.echoes h s

lemma valid.row_small (u : X.valid h d) (g : trueCubic G) (j : ℕ) :
    (part (X.rowMiss h s d G) Prod.snd j).card ≤ s := by
  let V := part (X.rowMiss h s d G) Prod.snd j
  by_cases f : V.Nonempty
  · obtain ⟨a,p⟩ := f
    obtain ⟨r,l⟩ := mem_filter.mp p
    obtain ⟨q,y,z⟩ := mem_filter.mp r
    have low : (X.trace h G (X.grid d a.1 a.2)).card < s :=
      lt_of_not_ge fun t => z (is_echo.mpr ⟨u.good q,G,g,y,t⟩)
    apply le_trans _ low.le
    apply card_le_card_of_injOn (fun b => X.zl d b.1)
    · intro b k
      obtain ⟨e,jb⟩ := mem_filter.mp k
      obtain ⟨m,c,_⟩ := mem_filter.mp e
      refine mem_image.mpr ⟨X.grid d b.1 b.2,mem_filter.mpr
        ⟨(u.good m).1,u.nearby q m (l.trans jb.symm),c⟩,?_⟩
      exact congrArg (fun t : Triple => t.2.2) (u.line m)
    intro b i c k eq
    have x := mem_filter.mp i
    have y := mem_filter.mp k
    exact Prod.ext (u.zl (mem_range.mpr (pos_iff.mp (mem_filter.mp x.1).1).2.1)
      (mem_range.mpr (pos_iff.mp (mem_filter.mp y.1).1).2.1) eq) (x.2.trans y.2.symm)
  change V.card ≤ s
  rw [not_nonempty_iff_eq_empty.mp f,card_empty]
  exact Nat.zero_le _

lemma valid.misses (u : X.valid h d) (g : trueCubic G) : (X.rowMiss h s d G).card ≤ h*s := by
  have z : (X.rowMiss h s d G).card ≤ (range h).card*s := by
    apply part_le (f:=Prod.snd)
    · exact fun _ a => mem_range.mpr (pos_iff.mp (mem_filter.mp a).1).2.2
    exact fun j _ => u.row_small g j
  rwa [card_range] at z

end Scene

end GreenNear
end

/- # Double counting repeated row traces in overlapping patches -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}

def chosen (X : Scene) (h s : ℕ) (d : Flag) :=
  (rect h).filter fun w => X.grid d w.1 w.2 ∈ X.echoes h s

lemma valid.hit_bound (u : X.valid h d) (g : trueCubic G) :
    (GreenRecords.hits (X.patch h d) G).card ≤ (X.chosen h s d).card+h*s := by
  have t : GreenRecords.hits (X.patch h d) G ⊆
      (X.chosen h s d ∪ X.rowMiss h s d G).image (X.item d) := by
    intro w q
    obtain ⟨p,t⟩ := mem_filter.mp q
    obtain ⟨a,r,rfl⟩ := mem_image.mp p
    refine mem_image.mpr ⟨a,?_,rfl⟩
    by_cases b : X.grid d a.1 a.2 ∈ X.echoes h s
    · exact mem_union_left _ (mem_filter.mpr ⟨r,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨r,t,b⟩)
  exact ((card_le_card t).trans card_image_le).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (u.misses g) _))

lemma valid.fraction (u : X.valid h d) (q : richCopy (X.patch h d) h B)
    (l : 2*B*s ≤ h) :
    h^2 ≤ 2*B*(X.chosen h s d).card := by
  obtain ⟨G,g,r⟩ := q
  have z := r.trans (Nat.mul_le_mul_left _ (u.hit_bound (s:=s) g))
  linarith only [z,Nat.mul_le_mul_left h l]

lemma column_size (X : Scene) (h s : ℕ) (a : ℕ × ℕ) :
    ((X.roots h).filter fun d => X.grid d a.1 a.2 ∈ X.echoes h s).card ≤
      (X.echoes h s).card := by
  apply card_le_card_of_injOn (fun d => X.grid d a.1 a.2)
  · exact fun _ u => (mem_filter.mp u).2
  exact fun _ u _ v => X.grid_inj a.1 a.2 (mem_sdiff.mp (mem_filter.mp u).1).1
    (mem_sdiff.mp (mem_filter.mp v).1).1

lemma double_count (X : Scene) (h s : ℕ) :
    (∑ d ∈ X.roots h, (X.chosen h s d).card) ≤ h^2*(X.echoes h s).card := by
  let V (a : ℕ × ℕ) := (X.roots h).filter fun d => X.grid d a.1 a.2 ∈ X.echoes h s
  have e : (∑ d ∈ X.roots h, (X.chosen h s d).card) = ∑ a ∈ rect h, (V a).card := by
    simp only [chosen,V,card_filter]
    exact sum_comm
  rw [e,← rect_count]
  exact sum_le_card_nsmul _ _ _ (fun a _ => column_size X h s a)

lemma from_patches (hp : 0<h) (l : 2*B*s ≤ h)
    (q : ∀ d ∈ X.roots h, richCopy (X.patch h d) h B) :
    (X.roots h).card ≤ 2*B*(X.echoes h s).card := by
  have v := sum_le_sum (s:=X.roots h)
    (fun d u => (is_root.mp u).fraction (q d u) l)
  rw [sum_const,smul_eq_mul,← mul_sum] at v
  have t := v.trans (Nat.mul_le_mul_left _ (X.double_count h s))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  exact t.trans_eq (by ring)

theorem echo_count (k : ℕ) (kp : 0<k) :
    ∃ B N : ℕ, 0<B ∧ ∀ {X : Scene} {h s : ℕ}, Green69.AtMostOnLine k X.A →
    N ≤ h → 2*B*s ≤ h → (X.roots h).card ≤ 2*B*(X.echoes h s).card := by
  obtain ⟨B,N,u,v⟩ := patch_cubic k kp
  refine ⟨B,N+1,u,?_⟩
  intro X h s cap e t
  exact from_patches (by omega) t (fun _ q => v cap (by omega) (is_root.mp q))

end Scene

end GreenNear
end

/- # At high density a positive fraction of flags have rich local traces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}

def toll (k h : ℕ) := k*3^width h*146+1

lemma root_bound (cap : Green69.AtMostOnLine k X.A) (h : ℕ) :
    X.A.card^2 ≤ k*(X.roots h).card+toll k h*(X.doubles.card+X.A.card) := by
  have t := X.faults_bound (width h)
  have f : X.flags.card ≤ (X.roots h).card+(X.faults (width h)).card := by
    have e := le_card_sdiff (X.faults (width h)) X.flags
    unfold roots
    omega
  have q : (X.faults (width h)).card ≤ 3^width h*(146*(X.doubles.card+X.A.card)) :=
    t.trans (Nat.mul_le_mul_left _ (X.defects.trans (by omega)))
  apply (many cap).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left k (f.trans (Nat.add_le_add_left q _))) _).trans
  unfold toll
  linarith only [Nat.zero_le X.doubles.card]

lemma abundant (cap : Green69.AtMostOnLine k X.A) (large : 4*toll k h ≤ X.A.card)
    (few : 4*toll k h * X.doubles.card ≤ X.A.card^2) :
    X.A.card^2 ≤ 2*k*(X.roots h).card := by
  linarith only [root_bound cap h,Nat.mul_le_mul_right X.A.card large,few]

theorem near_density (k : ℕ) (kp : 0<k) :
    ∃ B C N : ℕ, 0<B ∧ 0<C ∧ ∀ {X : Scene} {h s : ℕ}, Green69.AtMostOnLine k X.A →
    N ≤ h → 2*B*s ≤ h → 4*toll k h ≤ X.A.card → 4*toll k h * X.doubles.card ≤ X.A.card^2 →
    X.A.card^2 ≤ C*(X.echoes h s).card := by
  obtain ⟨B,N,u,v⟩ := echo_count k kp
  refine ⟨B,4*k*B,N,u,by positivity,?_⟩
  intro X h s cap e t a d
  exact ((abundant cap a d).trans (Nat.mul_le_mul_left _ (v cap e t))).trans_eq (by ring)

end Scene

end GreenNear
end

/- # The table of all oriented triple crossings in the ordered sweep -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}

def records (X : Scene) := (X.flags.filter X.proper).image X.record

lemma records_iff {t : Triple} : t ∈ X.records ↔ ∃ d, X.proper d ∧ X.record d=t := by
  constructor
  · intro l
    obtain ⟨d,a,rfl⟩ := mem_image.mp l
    exact ⟨_,(mem_filter.mp a).2,rfl⟩
  rintro ⟨d,a,rfl⟩
  exact mem_image.mpr ⟨d,mem_filter.mpr ⟨a.1,a⟩,rfl⟩

lemma proper.mem (a : X.proper d) : X.record d ∈ X.records := records_iff.mpr ⟨d,a,rfl⟩

lemma records_real (X : Scene) : triples X.A X.records := by
  intro t l
  obtain ⟨d,a,rfl⟩ := records_iff.mp l
  exact ⟨a.support.1,a.support.2.1,a.support.2.2,a.distinct.1,a.distinct.2.1,a.distinct.2.2,
    a.triple⟩

lemma exact_star (a : (p,q,z) ∈ X.records) : ∃ v, p ∈ X.star v ∧ q ∈ X.star v ∧
    z ∈ X.star v ∧ X.star v={p,q,z} ∧ p ≠ q ∧ p ≠ z ∧ q ≠ z := by
  obtain ⟨d,h,l⟩ := records_iff.mp a
  obtain ⟨r,s⟩ := Prod.mk.inj l
  obtain ⟨u,t⟩ := Prod.mk.inj s
  rw [← r,← u,← t]
  exact ⟨d.v,h.incident.1,h.incident.2.1,h.incident.2.2,h.star_eq,h.distinct⟩

def table (X : Scene) : Latin where
  A := X.A
  B := X.A
  C := X.A
  T := X.records
  sub := by
    intro a t
    obtain ⟨p,q,z,_⟩ := X.records_real _ t
    exact mem_product.mpr ⟨p,mem_product.mpr ⟨q,z⟩⟩
  xy := by
    intro p q z y a b
    obtain ⟨v,f,g,m,_,l,r,s⟩ := exact_star a
    obtain ⟨u,h,i,_,w,_⟩ := exact_star b
    rw [unique f g h i l,w] at m
    simpa [r.symm,s.symm] using m
  xz := by
    intro p q y z a b
    obtain ⟨v,f,m,g,_,l,r,s⟩ := exact_star a
    obtain ⟨u,h,_,i,w,_⟩ := exact_star b
    rw [unique f g h i r,w] at m
    simpa [l.symm,s] using m
  yz := by
    intro p y q z a b
    obtain ⟨v,m,f,g,_,l,r,s⟩ := exact_star a
    obtain ⟨u,_,h,i,w,_⟩ := exact_star b
    rw [unique f g h i s,w] at m
    simpa [l,r] using m

lemma proper.time (a : X.proper d) : meetAt X.θ (X.record d)=d.v.1 :=
  congrArg Prod.fst (meet_eq a.incident.1 a.incident.2.1 a.distinct.1)

lemma proper.pointRow (a : X.proper d) : pointRow X.A X.θ (X.record d)=X.star d.v := by
  have g : alt X.θ d.v.1 d.p=d.v.2 := at_vertex a.incident.1
  unfold GreenSweep.pointRow
  rw [a.time]
  change GreenSweep.row X.A X.θ d.v.1 d.p=X.star d.v
  unfold GreenSweep.row
  rw [g]
  rfl

def chart (X : Scene) : PlaneLayout where
  sweep := Lift X.θ
  pool := X.A.image marked
  ends := ends P
  height := ends_size _
  events := X.records
  site := eventAt X.A X.θ
  bound := 12
  prepared := by
    intro t l
    obtain ⟨d,h,rfl⟩ := records_iff.mp l
    have r : 4*(pointRow X.A X.θ (X.record d)).card ≤ 12 := by
      rw [h.pointRow]
      change 4*X.mult d.v ≤ 12
      rw [h.2]
    have q := ties.prepared (A:=X.A) (filter_subset ..) r
      (row_ties X.θ (meetAt X.θ (X.record d)) h.support.1)
    convert! q using 3

lemma proper.forbidden (a : X.proper d) :
    (X.chart.site (X.record d)).forbidden=(X.star d.v).image marked := by
  rw [← a.pointRow]
  simp only [chart,eventAt,encounter]
  congr 1
  exact Subsingleton.elim ..

theorem chart_ok (X : Scene) : X.chart.Realized X.A X.table := by
  refine Layout.realized X.table Subset.rfl X.records_real.support
    (card_image_of_injective X.A marked_inj) marked marked_inj ?_
  intro t l
  obtain ⟨d,h,rfl⟩ := records_iff.mp l
  have v {p : P} (t : p ∈ X.star d.v) : marked p ∈ (X.chart.site (X.record d)).carrier := by
    change marked p ∈ (X.chart.site (X.record d)).forbidden
    rw [h.forbidden]
    exact mem_image_of_mem _ t
  exact ⟨v h.incident.1,v h.incident.2.1,v h.incident.2.2⟩

end Scene

end GreenNear
end

/- # Cell labels form intervals along a fixed line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
section Interval
variable {θ x y z : ℝ} {a b : Ext P} {U : Finset (Ext P)} {p q : P}

lemma between_visible
    (f : betweenGap (Lift θ) U x (lvl θ x p) a b)
    (g : betweenGap (Lift θ) U z (lvl θ z p) a b)
    (h : stays (Lift θ) U x z a b)
    (l : x ≤ y) (r : y ≤ z) :
    betweenGap (Lift θ) U y (lvl θ y p) a b := by
  have t := restrict_time h (Or.inl ⟨l,r⟩)
  exact ⟨f.loc.transport t.1 t.2,(Lift θ).between (a:=a) (b:=marked p) l r f.lo g.lo,
    (Lift θ).between (a:=marked p) (b:=b) l r f.hi g.hi⟩

lemma between_untied
    (f : betweenGap (Lift θ) U x (lvl θ x p) a b)
    (g : betweenGap (Lift θ) U z (lvl θ z p) a b)
    (h : stays (Lift θ) U x z a b)
    (l : x ≤ y) (r : y ≤ z) (m : marked q ∈ U)
    (c : alt θ x q ≠ alt θ x p) (d : alt θ z q ≠ alt θ z p) :
    alt θ y q ≠ alt θ y p := by
  rcases f.loc.away _ m with left|right
  · have e := (h.1.above m).mp left
    exact (between_strict l r (lt_of_le_of_ne (lvl_le (left.trans f.lo.le)) c)
      (lt_of_le_of_ne (lvl_le (e.trans g.lo.le)) d)).ne
  have e := (h.2.below m).mp right
  exact (between_strict l r (lt_of_le_of_ne (lvl_le (f.hi.le.trans right)) c.symm)
    (lt_of_le_of_ne (lvl_le (g.hi.le.trans e)) d.symm)).ne.symm

end Interval

namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}
variable {U : Finset (Ext P)}


lemma pool_member (t : marked p ∈ X.chart.pool) : p ∈ X.A := by
  obtain ⟨y,e,q⟩ := mem_image.mp t
  exact marked_inj q ▸ e

lemma proper.forbidden_iff {x : Ext P} (c : X.proper d) :
    x ∈ (X.chart.site (X.record d)).forbidden ↔ ∃ p ∈ X.star d.v, marked p=x := by
  rw [c.forbidden,mem_image]

local instance chartDec : DecidableEq (Ext P) := fun _ _ => Classical.propDecidable _

def nameAt (X : Scene) (U : Finset (Ext P)) (d : Flag) := X.chart.label U (X.record d)
def lit (X : Scene) (U : Finset (Ext P)) (d : Flag) := X.record d ∈ X.chart.active U

def botAt (X : Scene) (U : Finset (Ext P)) (d : Flag) := X.chart.left U (X.record d)
def topAt (X : Scene) (U : Finset (Ext P)) (d : Flag) := X.chart.right U (X.record d)

lemma proper.chart_time (c : X.proper d) : X.chart.time (X.record d)=d.v.1 := c.time

lemma proper.chart_level (c : X.proper d) : X.chart.level (X.record d)=lvl X.θ d.v.1 d.p := by
  rw [← c.time]
  rfl

lemma proper.gap (c : X.proper d) (u : U ⊆ X.chart.pool) (p : X.lit U d) :
    betweenGap (Lift X.θ) (U ∪ X.chart.ends) d.v.1 (lvl X.θ d.v.1 d.p)
      (X.botAt U d) (X.topAt U d) := by
  rw [← c.chart_level,← c.chart_time]
  exact Layout.gap u p

lemma proper.visible (c : X.proper d) (u : U ⊆ X.chart.pool) :
    X.lit U d ↔ ∀ p : P, marked p ∈ U → alt X.θ d.v.1 p ≠ alt X.θ d.v.1 d.p := by
  have v : alt X.θ d.v.1 d.p=d.v.2 := at_vertex c.incident.1
  constructor
  · intro l p q h
    have m := pool_member (u q)
    have a : p ∈ X.star d.v := mem_filter.mpr ⟨m,h.trans v⟩
    apply disjoint_left.mp (mem_filter.mp l).2 q
    exact c.forbidden_iff.mpr ⟨p,a,rfl⟩
  intro l
  refine mem_filter.mpr ⟨c.mem,disjoint_left.mpr ?_⟩
  intro y h hy
  obtain ⟨p,g,rfl⟩ := c.forbidden_iff.mp hy
  exact l p h ((at_vertex g).trans v.symm)

lemma proper.code (c : X.proper d) (U : Finset (Ext P)) :
    X.nameAt U d=encode (Lift X.θ) (U ∪ X.chart.ends) d.v.1 (X.botAt U d) (X.topAt U d) := by
  rw [← c.chart_time]
  rfl

lemma tick_order (_a : d ∈ X.flags) (l : d.p=e.p) (b : X.tick d ≤ X.tick e)
    (q : e ∈ X.flags) : d.v.1 ≤ e.v.1 := by
  apply le_of_not_gt
  intro t
  unfold tick at b
  rw [l] at b
  exact b.not_gt (number_strict (w:=Prod.fst) (b:=d.v) (lies q) t)

theorem convex_cell (a : X.proper d) (b : X.proper e) (c : X.proper f)
    (m : e.p=d.p) (n : f.p=d.p) (l : X.tick d ≤ X.tick e) (r : X.tick e ≤ X.tick f)
    (u : U ⊆ X.chart.pool) (p : X.lit U d) (q : X.lit U f)
    (z : X.nameAt U d=X.nameAt U f) : X.lit U e ∧ X.nameAt U d=X.nameAt U e := by
  have g := a.gap u p
  have k := c.gap u q
  rw [a.code,c.code] at z
  obtain ⟨y,w,t⟩ := (key_iff g.loc k.loc).mp z
  rw [← y,← w,n] at k
  have i := tick_order a.1 m.symm l b.1
  have j := tick_order b.1 (m.trans n.symm) r c.1
  have he : X.lit U e := by
    apply (b.visible u).mpr
    intro x h
    rw [m]
    have v := (c.visible u).mp q x h
    rw [n] at v
    exact between_untied g k t i j (mem_union_left _ h) ((a.visible u).mp p x h) v
  have h := b.gap u he
  rw [m] at h
  obtain ⟨w1,w2⟩ := (between_visible g k t i j).unique h
  refine ⟨he,?_⟩
  rw [a.code,b.code,← w1,← w2]
  exact same_key (restrict_time t (Or.inl ⟨i,j⟩))

end Scene

end GreenNear
end
