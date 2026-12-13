import AlgebraicLabels

/-! # Bounding the defects in a real affine line arrangement

In the dual arrangement after an injective shear, take the two directed
flags at each incident pair of a crossing and a line. R rotates to
the next flag in slope order, T reverses an edge, fixing an unbounded
end. A regular flag is interior at a triple crossing with (R T)^3 fixing
that flag. With n lines and b double crossings, at most 12b + 146n
flags are irregular. This estimate needs neither an upper multiplicity
bound nor a topological Euler formula. The lower set of the lines of a
face determines its leftmost corner. Each retained corner uses three
flags and a failure to close must land in the remainder.

See GreenNear.Scene.defects, faults_bound and clean.safe. The geometry
of triangular regions near the extremal orchard density was used by
Green and Tao in On Sets Defining Few Ordinary Lines, Sections 3 to 5.
Here the whole argument uses finite sets and orders.
-/

/- # Numbering a finite set along an injective real coordinate -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
variable {I : Type} {S : Finset I} {w : I → ℝ} {a b : I} {i : ℕ}


def number (S : Finset I) (w : I → ℝ) (a : I) := (S.filter fun b => w b < w a).card

lemma number_lt (w : I → ℝ) (h : a ∈ S) : number S w a < S.card := by
  apply card_lt_card
  exact ⟨filter_subset ..,fun p => (lt_irrefl _) (mem_filter.mp (p h)).2⟩

lemma number_strict (h : a ∈ S) (l : w a < w b) : number S w a < number S w b := by
  apply card_lt_card
  refine ⟨fun _ q => mem_filter.mpr ⟨(mem_filter.mp q).1,(mem_filter.mp q).2.trans l⟩,?_⟩
  intro p
  exact (lt_irrefl _) (mem_filter.mp (p (mem_filter.mpr ⟨h,l⟩))).2

lemma number_le (S : Finset I) (l : w a ≤ w b) : number S w a ≤ number S w b :=
  card_le_card (fun _ q => mem_filter.mpr ⟨(mem_filter.mp q).1,(mem_filter.mp q).2.trans_le l⟩)

lemma number_iff (h : a ∈ S) : number S w a < number S w b ↔ w a < w b :=
  ⟨fun g => lt_of_not_ge fun q => (number_le S q).not_gt g,number_strict h⟩

lemma number_inj (h : Set.InjOn w (↑S : Set I)) : Set.InjOn (number S w) (↑S : Set I) := by
  intro a ha b hb e
  apply h ha hb
  exact le_antisymm (le_of_not_gt fun q => e.not_gt (number_strict hb q))
    (le_of_not_gt fun q => e.not_lt (number_strict ha q))

lemma numbered (h : Set.InjOn w (↑S : Set I)) : S.image (number S w) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (number_lt _ hx)
  rw [card_range,card_image_of_injOn (number_inj h)]

def lookup [Nonempty I] (S : Finset I) (w : I → ℝ) (i : ℕ) : I :=
  if g : ∃ a ∈ S, number S w a=i then g.choose else Classical.arbitrary _

lemma lookup_spec [Nonempty I] (h : Set.InjOn w (↑S : Set I)) (q : i < S.card) :
    lookup S w i ∈ S ∧ number S w (lookup S w i)=i := by
  have g : ∃ a ∈ S, number S w a=i :=
    mem_image.mp (by rw [numbered h];exact mem_range.mpr q)
  unfold lookup
  rw [dif_pos g]
  exact g.choose_spec

end GreenNear
end

/- # Dual crossings and the lines that pass through them -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
structure Scene where
  A : Finset P
  θ : ℝ
  sep : Set.InjOn (horiz θ) (↑A : Set P)

namespace Scene
variable {X : Scene} {v u w p q z : P} {i j h n k m s C : ℕ}


def ht (X : Scene) (t : ℝ) (p : P) := alt X.θ t p
def slope (X : Scene) (p : P) := -horiz X.θ p

lemma affine (X : Scene) (t : ℝ) (p : P) : X.ht t p = p.2+t*X.slope p := by
  simp [ht,alt,slope,sub_eq_add_neg]

lemma slopes (X : Scene) : Set.InjOn X.slope (↑X.A : Set P) :=
  fun _ a _ b e => X.sep a b (neg_injective e)

def star (X : Scene) (v : P) := X.A.filter fun p => X.ht v.1 p=v.2

def meet (X : Scene) (a : P × P) : P :=
  let t := meetAt X.θ (a.1,a.2,a.2)
  (t,X.ht t a.1)

def verts (X : Scene) := X.A.offDiag.image X.meet
def path (X : Scene) (p : P) := X.verts.filter fun v => p ∈ X.star v

lemma mark (a : p ∈ X.star v) : p ∈ X.A := (mem_filter.mp a).1
lemma at_vertex (a : p ∈ X.star v) : X.ht v.1 p=v.2 := (mem_filter.mp a).2

lemma meet_star (a : p ∈ X.A) (b : q ∈ X.A) (l : p ≠ q) :
    p ∈ X.star (X.meet (p,q)) ∧ q ∈ X.star (X.meet (p,q)) := by
  refine ⟨mem_filter.mpr ⟨a,rfl⟩,mem_filter.mpr ⟨b,?_⟩⟩
  let t := meetAt X.θ (p,q,q)
  change alt X.θ t q=alt X.θ t p
  have g : horiz X.θ q-horiz X.θ p ≠ 0 :=
    sub_ne_zero.mpr (fun f => l (X.sep a b f.symm))
  have e : t*(horiz X.θ q-horiz X.θ p)=q.2-p.2 := div_mul_cancel₀ _ g
  unfold alt
  linarith only [e]

lemma meet_eq (a : p ∈ X.star v) (b : q ∈ X.star v) (l : p ≠ q) : X.meet (p,q)=v := by
  have g : horiz X.θ q-horiz X.θ p ≠ 0 :=
    sub_ne_zero.mpr (fun f => l (X.sep (mark a) (mark b) f.symm))
  have e := (at_vertex a).trans (at_vertex b).symm
  have t : meetAt X.θ (p,q,q)=v.1 := by
    apply (div_eq_iff g).mpr
    change q.2-p.2 = _
    unfold ht alt at e
    linarith only [e]
  exact Prod.ext t (show X.ht (meetAt X.θ (p,q,q)) p = v.2 by rw [t,at_vertex a])

lemma unique (a : p ∈ X.star v) (b : q ∈ X.star v) (c : p ∈ X.star u)
    (d : q ∈ X.star u) (l : p ≠ q) : v=u := (meet_eq a b l).symm.trans (meet_eq c d l)

lemma vertex_iff : v ∈ X.verts ↔ 1 < (X.star v).card := by
  rw [one_lt_card]
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,g,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,c⟩ := mem_offDiag.mp g
    obtain ⟨ap,bq⟩ := meet_star a b c
    exact ⟨_,ap,_,bq,c⟩
  rintro ⟨p,a,q,b,l⟩
  exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨mark a,mark b,l⟩,meet_eq a b l⟩

lemma once (X : Scene) (p : P) : Set.InjOn Prod.fst (↑(X.path p) : Set P) := by
  intro v a u b e
  have c := at_vertex (mem_filter.mp a).2
  rw [e] at c
  exact Prod.ext e (c.symm.trans (at_vertex (mem_filter.mp b).2))

lemma limited (cap : Green69.AtMostOnLine k X.A) (v : P) : (X.star v).card ≤ k := by
  let c : Cut := ⟨-v.1,1-v.1*X.θ,-v.2,by
    by_cases h : v.1=0
    · exact .inr (by simp [h])
    exact .inl (neg_ne_zero.mpr h)⟩
  apply le_trans _ (cut_zero (capped_of_green cap) (Subset.rfl (s:=X.A)) c)
  apply card_le_card
  intro z a
  refine mem_filter.mpr ⟨mark a,?_⟩
  have e := at_vertex a
  unfold side c
  unfold ht alt horiz at e
  linear_combination e

lemma aligned (a : p ∈ X.star v) (b : q ∈ X.star v) (c : z ∈ X.star v) (l : p ≠ q) :
    z ∈ line[ℝ,p,q] := by
  have r (y : P) (h : y ∈ X.star v) :
      y.2-z.2=v.1*(horiz X.θ y-horiz X.θ z) := by
    have e := (at_vertex h).trans (at_vertex c).symm
    unfold ht alt at e
    linarith only [e]
  have f : wedge (p-z) (q-z)=0 := by
    rw [show wedge (p-z) (q-z) =
        (horiz X.θ p-horiz X.θ z)*(q.2-z.2)-(p.2-z.2)*(horiz X.θ q-horiz X.θ z) by
      simp only [wedge,Prod.fst_sub,Prod.snd_sub,horiz];ring,r p a,r q b]
    ring
  obtain ⟨t,eq⟩ := det_line l f
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,?_⟩
  rw [eq,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm]

lemma on_star (a : p ∈ X.star v) (b : q ∈ X.star v) (c : z ∈ X.A)
    (l : z ∈ line[ℝ,p,q]) : z ∈ X.star v := by
  obtain ⟨s,rfl⟩ := of_line l
  refine mem_filter.mpr ⟨c,?_⟩
  have w : X.ht v.1 (GreenBlocks.ray q p s)=X.ht v.1 q+s*(X.ht v.1 p-X.ht v.1 q) := by
    simp [ht,alt,horiz,GreenBlocks.ray]
    ring
  rw [w,at_vertex a,at_vertex b,sub_self,mul_zero,add_zero]
end Scene

end GreenNear
end

/- # Counting ordinary intersections and ordered pairs -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {i j h n k m s C : ℕ}


def mult (X : Scene) (v : P) := (X.star v).card
def doubles (X : Scene) := X.verts.filter fun v => X.mult v=2

lemma two (a : v ∈ X.verts) : 2 ≤ X.mult v := vertex_iff.mp a

lemma disjoint_pairs (X : Scene) :
    Set.PairwiseDisjoint (↑X.verts : Set P) (fun v => (X.star v).offDiag) := by
  intro u _ v _ h
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨p,q,l⟩ := mem_offDiag.mp a
  obtain ⟨r,s,_⟩ := mem_offDiag.mp b
  exact h (unique p q r s l)

lemma all_pairs (X : Scene) : X.verts.biUnion (fun v => (X.star v).offDiag) = X.A.offDiag := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨p,q,l⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨mark p,mark q,l⟩
  intro z hz
  obtain ⟨p,q,l⟩ := mem_offDiag.mp hz
  obtain ⟨a,b⟩ := meet_star p q l
  exact mem_biUnion.mpr ⟨X.meet z,mem_image_of_mem _ hz,mem_offDiag.mpr ⟨a,b,l⟩⟩

lemma pair_bound (cap : Green69.AtMostOnLine k X.A) :
    X.A.card^2 ≤ k*(∑ v ∈ X.verts, X.mult v)+X.A.card := by
  have g : X.A.offDiag.card ≤ k*(∑ v ∈ X.verts, X.mult v) := by
    rw [← all_pairs,card_biUnion X.disjoint_pairs,mul_sum]
    apply sum_le_sum
    intro v _
    rw [offDiag_card]
    exact (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (limited cap v))
  rw [offDiag_card] at g
  rw [sq]
  omega

def rich (X : Scene) := (X.A ×ˢ X.A).filter fun p : P × P => p.1 ≠ p.2 ∧
  ∃ z ∈ X.A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2]

lemma rich_card (X : Scene) : X.rich.card = Green69.numPairsWithThird X.A := rfl

lemma three_marks (a : p ∈ X.star v) (b : q ∈ X.star v) (c : z ∈ X.star v)
    (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z) : 3 ≤ X.mult v := by
  have s : ({p,q,z} : Finset P) ⊆ X.star v :=
    insert_subset a (insert_subset b (singleton_subset_iff.mpr c))
  simpa [pq,pz,qz,mult] using card_le_card s

lemma double_bound (X : Scene) :
    X.doubles.card + Green69.numPairsWithThird X.A ≤ X.A.card^2 := by
  have f : X.doubles ⊆ ((X.A ×ˢ X.A) \ X.rich).image X.meet := by
    intro v h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨p,pv,q,qv,l⟩ := one_lt_card.mp (vertex_iff.mp a)
    refine mem_image.mpr ⟨(p,q),mem_sdiff.mpr ⟨mem_product.mpr ⟨mark pv,mark qv⟩,?_⟩,
      meet_eq pv qv l⟩
    intro s
    obtain ⟨z,g,u,w,e⟩ := (mem_filter.mp s).2.2
    have d := three_marks pv qv (on_star pv qv g e) l u.symm w.symm
    omega
  rw [← rich_card,sq,← card_product]
  apply (Nat.add_le_add_right ((card_le_card f).trans card_image_le) _).trans
  exact le_of_eq (card_sdiff_add_card_eq_card (filter_subset ..))

end Scene

end GreenNear
end

/- # Directed incidences at all vertices -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
/-- A directed half-edge of the arrangement, including the two unbounded ends of a line. -/
@[ext] structure Flag where
  v : P
  p : P
  fwd : Bool

namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}


def fan (X : Scene) (v : P) :=
  (X.star v ×ˢ (univ : Finset Bool)).image fun p => Flag.mk v p.1 p.2

def flags (X : Scene) := X.verts.biUnion X.fan

def slot (X : Scene) (d : Flag) := number (X.star d.v) X.slope d.p
def tick (X : Scene) (d : Flag) := number (X.path d.p) Prod.fst d.v
def span (X : Scene) (d : Flag) := (X.path d.p).card

lemma in_fan : d ∈ X.fan v ↔ d.v=v ∧ d.p ∈ X.star v := by
  constructor
  · intro l
    obtain ⟨⟨p,b⟩,a,rfl⟩ := mem_image.mp l
    exact ⟨rfl,(mem_product.mp a).1⟩
  rintro ⟨rfl,b⟩
  exact mem_image.mpr ⟨(d.p,d.fwd),mem_product.mpr ⟨b,mem_univ _⟩,rfl⟩

lemma flag_iff : d ∈ X.flags ↔ d.v ∈ X.verts ∧ d.p ∈ X.star d.v := by
  constructor
  · intro a
    obtain ⟨v,hv,b⟩ := mem_biUnion.mp a
    obtain ⟨rfl,l⟩ := in_fan.mp b
    exact ⟨hv,l⟩
  exact fun a => mem_biUnion.mpr ⟨_,a.1,in_fan.mpr ⟨rfl,a.2⟩⟩

lemma node (a : d ∈ X.flags) : d.v ∈ X.verts := (flag_iff.mp a).1
lemma thru (a : d ∈ X.flags) : d.p ∈ X.star d.v := (flag_iff.mp a).2
lemma lies (a : d ∈ X.flags) : d.v ∈ X.path d.p := mem_filter.mpr (flag_iff.mp a)
lemma degree (a : d ∈ X.flags) : 2 ≤ X.mult d.v := two (node a)

lemma star_order (X : Scene) (v : P) : Set.InjOn X.slope (↑(X.star v) : Set P) :=
  fun _ a _ b => X.slopes (mark a) (mark b)

lemma slot_lt (a : d ∈ X.flags) : X.slot d < X.mult d.v := number_lt _ (thru a)
lemma tick_lt (a : d ∈ X.flags) : X.tick d < X.span d := number_lt _ (lies a)

lemma slot_unique (a : d ∈ X.flags) (b : e ∈ X.flags) (r : d.v=e.v) (l : X.slot d=X.slot e) :
    d.p=e.p := by
  have t := thru a
  unfold slot at l
  rw [r] at t l
  exact number_inj (X.star_order _) t (thru b) l

lemma tick_unique (a : d ∈ X.flags) (b : e ∈ X.flags) (r : d.p=e.p) (l : X.tick d=X.tick e) :
    d.v=e.v := by
  have t := lies a
  unfold tick at l
  rw [r] at t l
  exact number_inj (X.once _) t (lies b) l

lemma size_fan (X : Scene) (v : P) : (X.fan v).card=2*X.mult v := by
  unfold fan
  rw [card_image_of_injective _ (fun x y h => Prod.ext (Flag.mk.inj h).2.1 (Flag.mk.inj h).2.2)]
  simp [mult,Nat.mul_comm]

lemma fans_disjoint (X : Scene) : Set.PairwiseDisjoint (↑X.verts : Set P) X.fan := by
  intro u _ v _ h
  exact disjoint_left.mpr fun _ a b => h ((in_fan.mp a).1.symm.trans (in_fan.mp b).1)

lemma count_flags (X : Scene) : X.flags.card=2*(∑ v ∈ X.verts, X.mult v) := by
  rw [flags,card_biUnion X.fans_disjoint,mul_sum]
  exact sum_congr rfl fun v _ => size_fan _ _

lemma many (cap : Green69.AtMostOnLine k X.A) :
    X.A.card^2 ≤ k*X.flags.card + X.A.card := by
  rw [count_flags]
  apply (pair_bound cap).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))) _

end Scene

end GreenNear
end

/- # Rotation in slope order at a crossing -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

/-- Counterclockwise rotation. For increasing time we pass the incident
lines in increasing order of slope. The last line switches the direction. -/
def R (X : Scene) (d : Flag) : Flag :=
  let b := X.slot d+1<X.mult d.v
  ⟨d.v,lookup (X.star d.v) X.slope (if b then X.slot d+1 else 0),
    if b then d.fwd else !d.fwd⟩

@[simp] lemma R_v (X : Scene) (d : Flag) : (X.R d).v=d.v := rfl

lemma R_spec (a : d ∈ X.flags) :
    X.R d ∈ X.flags ∧
    ((X.slot d+1<X.mult d.v ∧ X.slot (X.R d)=X.slot d+1 ∧ (X.R d).fwd=d.fwd) ∨
     (X.slot d+1=X.mult d.v ∧ X.slot (X.R d)=0 ∧ (X.R d).fwd=(!d.fwd))) := by
  have b := degree a
  have c := slot_lt a
  have lt : (if X.slot d+1<X.mult d.v then X.slot d+1 else 0) < (X.star d.v).card := by
    change _ < X.mult d.v
    split <;> omega
  obtain ⟨p,q⟩ := lookup_spec (X.star_order _) lt
  refine ⟨flag_iff.mpr ⟨node (d:=d) a,p⟩,?_⟩
  have z : X.slot (X.R d)=_ := q
  by_cases e : X.slot d+1<X.mult d.v
  · rw [if_pos e] at z
    exact .inl ⟨e,z,by simp [R,e]⟩
  rw [if_neg e] at z
  exact .inr ⟨by omega,z,by simp [R,e]⟩

lemma turn (a : d ∈ X.flags) : X.R d ∈ X.flags := (R_spec a).1

lemma R_changes (a : d ∈ X.flags) : d.p ≠ (X.R d).p := by
  have u := degree a
  intro e
  have v : X.slot d=X.slot (X.R d) := by unfold slot;rw [R_v,← e]
  have w := (R_spec a).2
  omega

lemma R_inj (X : Scene) : Set.InjOn X.R (↑X.flags : Set Flag) := by
  intro d a e b l
  have v : d.v=e.v := by simpa only [R_v] using congrArg Flag.v l
  have s := (R_spec a).2
  have t := (R_spec b).2
  rw [l,v] at s
  apply Flag.ext v (slot_unique a b v (by omega))
  grind

lemma turn_three (a : d ∈ X.flags) (g : X.mult d.v=3) :
    (X.R d).p ≠ (X.R (X.R d)).p ∧ d.p ≠ (X.R (X.R d)).p ∧
    X.R (X.R (X.R d))=⟨d.v,d.p,!d.fwd⟩ := by
  obtain ⟨b,t⟩ := R_spec a
  obtain ⟨c,u⟩ := R_spec b
  obtain ⟨e,w⟩ := R_spec c
  simp only [R_v] at u w
  have v := slot_lt a
  refine ⟨R_changes b,?_,Flag.ext rfl (slot_unique (e:=d) e a rfl (by omega)) ?_⟩
  · intro l
    have q : X.slot d=X.slot (X.R (X.R d)) := by unfold slot;rw [R_v,R_v,← l]
    omega
  grind

lemma straight (a : d ∈ X.flags) (g : X.mult d.v=3) :
    X.R (X.R (X.R d))=⟨d.v,d.p,!d.fwd⟩ := (turn_three a g).2.2

lemma six (a : d ∈ X.flags) (g : X.mult d.v=3) :
    X.R (X.R (X.R (X.R (X.R (X.R d)))))=d := by
  rw [straight (turn (turn (turn a))) g,straight a g]
  simp

end Scene

end GreenNear
end

/- # Moving across an edge and turning to follow a face -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

def interior (X : Scene) (d : Flag) :=
  if d.fwd then X.tick d+1<X.span d else 0<X.tick d

/-- Reverse a bounded edge. Fix each unbounded flag. -/
def T (X : Scene) (d : Flag) : Flag :=
  if X.interior d then
    ⟨lookup (X.path d.p) Prod.fst (if d.fwd then X.tick d+1 else X.tick d-1),d.p,!d.fwd⟩
  else d

@[simp] lemma T_p (X : Scene) (d : Flag) : (X.T d).p=d.p := by unfold T;split <;> rfl
@[simp] lemma T_span (X : Scene) (d : Flag) : X.span (X.T d)=X.span d := by simp [span]

lemma T_spec (a : d ∈ X.flags) (g : X.interior d) :
    X.T d ∈ X.flags ∧ (X.T d).fwd=(!d.fwd) ∧
    ((d.fwd=true ∧ X.tick (X.T d)=X.tick d+1) ∨
     (d.fwd=false ∧ X.tick d=X.tick (X.T d)+1)) := by
  have b := tick_lt a
  have t := g
  unfold interior at t
  have lt : (if d.fwd then X.tick d+1 else X.tick d-1) < (X.path d.p).card := by
    change _ < X.span d
    split <;> split at t <;> first | contradiction | omega
  obtain ⟨p,q⟩ := lookup_spec (X.once _) lt
  have v : (X.T d).v ∈ X.path (X.T d).p := by unfold T;rw [if_pos g];exact p
  have w : X.tick (X.T d)=(if d.fwd then X.tick d+1 else X.tick d-1) := by
    unfold T
    rw [if_pos g]
    exact q
  refine ⟨flag_iff.mpr (mem_filter.mp v),by simp [T,g],?_⟩
  cases h : d.fwd <;> simp [h] at t w ⊢ <;> omega

lemma across (a : d ∈ X.flags) : X.T d ∈ X.flags := by
  by_cases h : X.interior d
  · exact (T_spec a h).1
  rwa [T,if_neg h]

lemma reverse_interior (a : d ∈ X.flags) (g : X.interior d) : X.interior (X.T d) := by
  have b := tick_lt a
  obtain ⟨_,r,h⟩ := T_spec a g
  rw [interior,T_span,r]
  rcases h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp only [x,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ↓reduceIte] <;> omega

lemma twice (a : d ∈ X.flags) : X.T (X.T d)=d := by
  by_cases g : X.interior d
  · obtain ⟨b,r,h⟩ := T_spec a g
    obtain ⟨c,s,t⟩ := T_spec b (reverse_interior a g)
    have l : (X.T (X.T d)).p=d.p := by simp
    apply Flag.ext (tick_unique c a l ?_) l (by simp [s,r])
    grind
  have e : X.T d=d := by rw [T,if_neg g]
  rw [e,e]

lemma T_inj (X : Scene) : Set.InjOn X.T (↑X.flags : Set Flag) := by
  intro d a e b l
  exact (twice a).symm.trans ((congrArg X.T l).trans (twice b))

lemma T_changes (a : d ∈ X.flags) (g : X.interior d) : d.v ≠ (X.T d).v := by
  intro l
  have h : X.tick d=X.tick (X.T d) := by unfold tick;rw [T_p,← l]
  have u := (T_spec a g).2.2
  omega

def F (X : Scene) (d : Flag) := X.R (X.T d)

lemma step (a : d ∈ X.flags) : X.F d ∈ X.flags := turn (across a)

lemma F_inj (X : Scene) : Set.InjOn X.F (↑X.flags : Set Flag) :=
  fun _ a _ b l => X.T_inj a b (X.R_inj (across a) (across b) l)

lemma F_changes (a : d ∈ X.flags) : d.p ≠ (X.F d).p := by
  simpa only [F,T_p] using R_changes (across a)

lemma edge_end (a : d ∈ X.flags) : d.p ∈ X.star (X.F d).v := by
  simpa only [F,R_v,T_p] using thru (across a)

lemma no_one (a : d ∈ X.flags) : X.F d ≠ d :=
  fun l => F_changes a (by rw [l])

lemma no_two (a : d ∈ X.flags) (g : X.interior d) : X.F (X.F d) ≠ d := by
  intro h
  have b := edge_end (step a)
  rw [h] at b
  exact T_changes a g (unique (thru a) b (edge_end a) (thru (step a)) (F_changes a))

end Scene

end GreenNear
end

/- # No line crosses the interior of a bounded edge -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

lemma time_order (a : d ∈ X.flags) (g : X.interior d) :
    (d.fwd=true ∧ d.v.1<(X.T d).v.1) ∨ (d.fwd=false ∧ (X.T d).v.1<d.v.1) := by
  obtain ⟨b,_,h⟩ := T_spec a g
  have t := lies b
  rw [T_p] at t
  unfold tick at h
  rw [T_p] at h
  rcases h with ⟨e,q⟩|⟨e,q⟩
  · exact .inl ⟨e,(number_iff (w:=Prod.fst) (lies a)).mp (q.symm ▸ Nat.lt_succ_self _)⟩
  exact .inr ⟨e,(number_iff (w:=Prod.fst) t).mp (q.symm ▸ Nat.lt_succ_self _)⟩

lemma no_between (a : d ∈ X.flags) (g : X.interior d) (t : v ∈ X.path d.p) :
    ¬ ((d.v.1<v.1 ∧ v.1<(X.T d).v.1) ∨ ((X.T d).v.1<v.1 ∧ v.1<d.v.1)) := by
  obtain ⟨b,_,h⟩ := T_spec a g
  have z := lies b
  rw [T_p] at z
  unfold tick at h
  rw [T_p] at h
  rintro (⟨p,q⟩|⟨p,q⟩)
  · have j := number_strict (w:=Prod.fst) (b:=v) (lies a) p
    have l := number_strict (w:=Prod.fst) (b:=(X.T d).v) t q
    omega
  have j := number_strict (w:=Prod.fst) (b:=v) z p
  have l := number_strict (w:=Prod.fst) (b:=d.v) t q
  omega

lemma delta (a : p ∈ X.star v) (b : q ∈ X.star v) (u : ℝ) :
    X.ht u p-X.ht u q=(u-v.1)*(X.slope p-X.slope q) := by
  have y := (at_vertex a).trans (at_vertex b).symm
  simp only [affine] at y ⊢
  linear_combination y

lemma constant_sign (a : d ∈ X.flags) (g : X.interior d) (m : p ∈ X.A)
    (b : X.ht d.v.1 p<d.v.2) : X.ht (X.T d).v.1 p ≤ (X.T d).v.2 := by
  by_contra! h
  have l : d.p ≠ p := fun e => b.ne (e ▸ at_vertex (thru a))
  have s := mark (thru a)
  obtain ⟨i,j⟩ := meet_star s m l
  let v := X.meet (d.p,p)
  have y : v ∈ X.path d.p :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(d.p,p),mem_offDiag.mpr ⟨s,m,l⟩,rfl⟩,i⟩
  have z := thru (across a)
  rw [T_p] at z
  rw [← at_vertex (thru a)] at b
  rw [← at_vertex z] at h
  have aa := sub_neg.mpr b
  have bb := sub_pos.mpr h
  rw [delta j i] at aa bb
  apply no_between a g y
  rcases mul_neg_iff.mp aa with ⟨r,t⟩|⟨r,t⟩ <;>
    rcases mul_pos_iff.mp bb with ⟨u,w⟩|⟨u,w⟩ <;>
    simp only [sub_pos,sub_neg,v] at * <;> grind

lemma tie_compare (a : d ∈ X.flags) (g : X.interior d) (b : p ∈ X.star d.v)
    (l : p ≠ d.p) :
    X.ht (X.T d).v.1 p < (X.T d).v.2 ↔
    (if d.fwd then X.slope p<X.slope d.p else X.slope d.p ≤ X.slope p) := by
  have z := thru (across a)
  rw [T_p] at z
  have e : X.slope p ≠ X.slope d.p := fun h => l (X.star_order _ b (thru a) h)
  rw [← at_vertex z,← sub_neg,delta b (thru a),mul_neg_iff]
  rcases time_order a g with ⟨r,t⟩|⟨r,t⟩ <;>
    simp only [sub_pos,sub_neg,r,Bool.false_eq_true,↓reduceIte] <;> grind

end Scene

end GreenNear
end

/- # A finite invariant for walking around a face -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

/-- The lower lines of the region on the right of a directed edge. A line
through the initial vertex is classified using its slope. -/
def low (X : Scene) (d : Flag) (p : P) :=
  X.ht d.v.1 p < d.v.2 ∨ (X.ht d.v.1 p = d.v.2 ∧
    (if d.fwd then X.slope p < X.slope d.p else X.slope d.p ≤ X.slope p))

def lower (X : Scene) (d : Flag) := X.A.filter (X.low d)

lemma low_own (a : d ∈ X.flags) : X.low d d.p ↔ d.fwd=false := by
  cases h : d.fwd <;> simp [low,at_vertex (thru a),h]

lemma low_tied (b : p ∈ X.star d.v) :
    X.low d p ↔ (if d.fwd then number (X.star d.v) X.slope p < X.slot d
      else X.slot d ≤ number (X.star d.v) X.slope p) := by
  cases h : d.fwd <;> simp [low,at_vertex b,h,slot,← not_lt,number_iff b]

lemma rotated (a : d ∈ X.flags) (b : p ∈ X.star d.v) :
    X.low (X.R d) p ↔ (if d.fwd then number (X.star d.v) X.slope p ≤ X.slot d
      else X.slot d < number (X.star d.v) X.slope p) := by
  have t : number (X.star d.v) X.slope p < X.mult d.v := number_lt _ b
  rw [low_tied (d:=X.R d) b,R_v]
  have z := (R_spec a).2
  cases h : d.fwd <;> simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at z ⊢
    <;> grind

lemma lower_turn (a : d ∈ X.flags) (m : p ∈ X.A) :
    X.low (X.R d) p ↔ (if p=d.p then d.fwd=true else X.low d p) := by
  by_cases t : p=d.p
  · subst p
    rw [rotated a (thru a)]
    cases d.fwd <;> simp [slot]
  rw [if_neg t]
  by_cases c : X.ht d.v.1 p=d.v.2
  · have b : p ∈ X.star d.v := mem_filter.mpr ⟨m,c⟩
    have e : number (X.star d.v) X.slope p ≠ X.slot d :=
      fun z => t (number_inj (X.star_order _) b (thru a) z)
    rw [rotated a b,low_tied b]
    split <;> omega
  simp [low,c]

lemma lower_along (a : d ∈ X.flags) (g : X.interior d) (m : p ∈ X.A)
    (l : p ≠ d.p) (b : X.low d p) : X.low (X.T d) p := by
  rcases b with b|⟨t,u⟩
  · rcases (constant_sign a g m b).lt_or_eq with h|h
    · exact .inl h
    refine .inr ⟨h,(tie_compare (across a) (reverse_interior a g) (mem_filter.mpr ⟨m,h⟩)
      (by rwa [T_p])).mp ?_⟩
    rwa [twice a]
  exact .inl ((tie_compare a g (mem_filter.mpr ⟨m,t⟩) l).mpr u)

theorem invariant (a : d ∈ X.flags) (g : X.interior d) : X.lower d=X.lower (X.F d) := by
  ext p
  rw [lower,lower,mem_filter,mem_filter,F]
  apply and_congr_right
  intro m
  rw [lower_turn (across a) m,T_p]
  by_cases l : p=d.p
  · subst p
    rw [if_pos rfl,low_own a,(T_spec a g).2.1]
    simp
  rw [if_neg l]
  refine ⟨lower_along a g m l,fun b => ?_⟩
  have t := lower_along (across a) (reverse_interior a g) m (by rwa [T_p]) b
  rwa [twice a] at t

end Scene

end GreenNear
end

/- # Leftmost corners are determined by the lower lines -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

def starts (X : Scene) := X.flags.filter fun d => d.fwd=true ∧ 0<X.slot d

lemma below (b : p ∈ X.lower d) : X.ht d.v.1 p ≤ d.v.2 := by
  rcases (mem_filter.mp b).2 with e|⟨e,_⟩
  · exact e.le
  exact e.le

lemma above (m : p ∈ X.A) (b : p ∉ X.lower d) : d.v.2 ≤ X.ht d.v.1 p :=
  le_of_not_gt fun h => b (mem_filter.mpr ⟨m,Or.inl h⟩)

lemma start_right (b : d ∈ X.starts) : d.p ∉ X.lower d := by
  obtain ⟨a,y,_⟩ := mem_filter.mp b
  intro l
  exact Bool.noConfusion (y.symm.trans ((low_own a).mp (mem_filter.mp l).2))

lemma start_left (b : d ∈ X.starts) :
    ∃ p ∈ X.star d.v, X.slope p < X.slope d.p ∧ p ∈ X.lower d := by
  obtain ⟨a,y,g⟩ := mem_filter.mp b
  obtain ⟨p,hp⟩ := card_pos.mp g
  obtain ⟨m,r⟩ := mem_filter.mp hp
  exact ⟨p,m,r,mem_filter.mpr ⟨mark m,Or.inr ⟨at_vertex m,by rwa [if_pos y]⟩⟩⟩

lemma starts_first (a : d ∈ X.starts) (l : X.lower d=X.lower e) :
    d.v.1 ≤ e.v.1 ∧ (d.v.1=e.v.1 → d.v.2=e.v.2) := by
  obtain ⟨p,b,r,u⟩ := start_left a
  have v := start_right a
  rw [l] at u v
  have h := below u
  have z := thru (mem_filter.mp a).1
  have k := above (mark z) v
  refine ⟨?_,?_⟩
  · have c := sub_nonpos.mpr (h.trans k)
    rw [delta b z] at c
    exact le_of_not_gt fun g => c.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr g) (sub_neg.mpr r))
  intro t
  rw [← t,at_vertex b] at h
  rw [← t,at_vertex z] at k
  exact le_antisymm h k

lemma starts_slope (a : d ∈ X.starts) (b : e ∈ X.starts) (l : X.lower d=X.lower e)
    (q : d.v=e.v) : X.slope d.p ≤ X.slope e.p := by
  have p := thru (mem_filter.mp b).1
  rw [← q] at p
  apply le_of_not_gt
  intro r
  apply start_right b
  rw [← l]
  exact mem_filter.mpr ⟨mark p,Or.inr ⟨at_vertex p,by rwa [if_pos (mem_filter.mp a).2.1]⟩⟩

theorem starts_unique (X : Scene) : Set.InjOn X.lower (↑X.starts : Set Flag) := by
  intro d a e b l
  obtain ⟨x,y⟩ := starts_first a l
  have r := le_antisymm x (starts_first b l.symm).1
  have v := Prod.ext r (y r)
  apply Flag.ext v _ ((mem_filter.mp a).2.1.trans (mem_filter.mp b).2.1.symm)
  exact X.slopes (mark (thru (mem_filter.mp a).1)) (mark (thru (mem_filter.mp b).1))
    (le_antisymm (starts_slope a b l v) (starts_slope b a l.symm v.symm))

def newFlags (X : Scene) (v : P) := (range (X.mult v-1)).image fun i =>
  Flag.mk v (lookup (X.star v) X.slope (i+1)) true

lemma new_spec (a : v ∈ X.verts) (t : i ∈ range (X.mult v-1)) :
    let d := Flag.mk v (lookup (X.star v) X.slope (i+1)) true
    d ∈ X.starts ∧ X.slot d=i+1 := by
  have h := mem_range.mp t
  obtain ⟨p,q⟩ := lookup_spec (X.star_order v)
    (show i+1<(X.star v).card by change i+1<X.mult v;omega)
  exact ⟨mem_filter.mpr ⟨flag_iff.mpr ⟨a,p⟩,rfl,lt_of_lt_of_eq (Nat.succ_pos _) q.symm⟩,q⟩

lemma starts_size (X : Scene) : (∑ v ∈ X.verts, (X.mult v-1)) ≤ X.starts.card := by
  have u : Set.PairwiseDisjoint (↑X.verts : Set P) X.newFlags := by
    intro v _ w _ n
    apply disjoint_left.mpr
    intro d a b
    obtain ⟨_,_,rfl⟩ := mem_image.mp a
    obtain ⟨_,_,l⟩ := mem_image.mp b
    exact n (Flag.mk.inj l).1.symm
  have s : X.verts.biUnion X.newFlags ⊆ X.starts := by
    intro d hd
    obtain ⟨v,a,b⟩ := mem_biUnion.mp hd
    obtain ⟨i,t,rfl⟩ := mem_image.mp b
    exact (new_spec a t).1
  apply le_trans _ (card_le_card s)
  rw [card_biUnion u]
  apply sum_le_sum
  intro v a
  unfold newFlags
  rw [card_image_of_injOn,card_range]
  intro i p j q h
  exact Nat.succ.inj (((new_spec a p).2.symm.trans (congrArg X.slot h)).trans (new_spec a q).2)

end Scene

end GreenNear
end

/- # Keeping starts with three bounded steps -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

def rim (X : Scene) := X.flags.filter fun d => ¬ X.interior d

lemma rim_size (X : Scene) : X.rim.card ≤ 2*X.A.card := by
  have t : ((univ : Finset Bool) ×ˢ X.A).card=2*X.A.card := by simp
  rw [← t]
  apply card_le_card_of_injOn (fun d => (d.fwd,d.p))
  · exact fun _ a => mem_product.mpr ⟨mem_univ _,mark (thru (mem_filter.mp a).1)⟩
  intro d a e b l
  obtain ⟨u,v⟩ := Prod.mk.inj l
  obtain ⟨p,h⟩ := mem_filter.mp a
  obtain ⟨q,g⟩ := mem_filter.mp b
  have r := tick_lt p
  have s := tick_lt q
  have m : X.span d=X.span e := by simp [span,v]
  apply Flag.ext (tick_unique p q v ?_) v u
  unfold interior at h g
  rw [u,m] at h
  split at h <;> split at g <;> first | contradiction | omega

def pull (X : Scene) (f : Flag → Flag) (S : Finset Flag) :=
  X.flags.filter fun d => f d ∈ S

lemma pull_le (X : Scene) {f : Flag → Flag} (l : Set.InjOn f (↑X.flags : Set Flag))
    (S : Finset Flag) : (X.pull f S).card ≤ S.card :=
  card_le_card_of_injOn f (fun _ q => (mem_filter.mp q).2)
    (fun _ a _ b => l (mem_filter.mp a).1 (mem_filter.mp b).1)

def backs (X : Scene) := X.rim ∪ (X.pull X.F X.rim ∪ X.pull X.F (X.pull X.F X.rim))

def kept (X : Scene) := X.starts \ X.backs

lemma backed (X : Scene) : X.backs.card ≤ 6*X.A.card := by
  have p := X.pull_le X.F_inj X.rim
  have q := X.pull_le X.F_inj (X.pull X.F X.rim)
  apply (card_union_le ..).trans
  apply (Nat.add_le_add_left (card_union_le ..) _).trans
  have r := X.rim_size
  omega

lemma lost (X : Scene) : (∑ v ∈ X.verts, (X.mult v-1)) ≤ X.kept.card + 6*X.A.card := by
  apply X.starts_size.trans
  rw [kept]
  have h := le_card_sdiff X.backs X.starts
  have g := X.backed
  omega

lemma kept_start (a : d ∈ X.kept) : d ∈ X.starts := (mem_sdiff.mp a).1
lemma kept_flag (a : d ∈ X.kept) : d ∈ X.flags := (mem_filter.mp (kept_start a)).1

lemma kept_steps (a : d ∈ X.kept) :
    X.interior d ∧ X.interior (X.F d) ∧ X.interior (X.F (X.F d)) := by
  have p := kept_flag a
  have r := (mem_sdiff.mp a).2
  refine ⟨of_not_not fun h => r (mem_union_left _ (mem_filter.mpr ⟨p,h⟩)),?_,?_⟩
  · by_contra b
    exact r (mem_union_right _ (mem_union_left _ (mem_filter.mpr
      ⟨p,mem_filter.mpr ⟨step p,b⟩⟩)))
  by_contra b
  exact r (mem_union_right _ (mem_union_right _ (mem_filter.mpr
    ⟨p,mem_filter.mpr ⟨step p,mem_filter.mpr ⟨step (step p),b⟩⟩⟩)))

lemma first_two (a : d ∈ X.kept) : X.lower d=X.lower (X.F (X.F d)) := by
  obtain ⟨p,q,_⟩ := kept_steps a
  have t := kept_flag a
  exact (invariant t p).trans (invariant (step t) q)

lemma first_three (a : d ∈ X.kept) : X.lower d=X.lower (X.F (X.F (X.F d))) :=
  (first_two a).trans (invariant (step (step (kept_flag a))) (kept_steps a).2.2)

end Scene

end GreenNear
end

/- # The first three flags after distinct starts are disjoint -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

variable {S : Finset Flag}

def strip (X : Scene) (S : Finset Flag) :=
  S ∪ (S.image X.F ∪ S.image (fun d => X.F (X.F d)))

def cycles (X : Scene) (d : Flag) := X.F (X.F (X.F d))=d
def broken (X : Scene) := X.flags.filter fun d => ¬ X.cycles d

lemma strip_iff :
    d ∈ X.strip S ↔ ∃ e ∈ S, e=d ∨ X.F e=d ∨ X.F (X.F e)=d := by
  constructor
  · intro l
    rcases mem_union.mp l with a|a
    · exact ⟨d,a,Or.inl rfl⟩
    rcases mem_union.mp a with b|b
    · obtain ⟨e,f,h⟩ := mem_image.mp b
      exact ⟨e,f,Or.inr (Or.inl h)⟩
    obtain ⟨e,f,h⟩ := mem_image.mp b
    exact ⟨e,f,Or.inr (Or.inr h)⟩
  rintro ⟨e,a,rfl|rfl|rfl⟩
  · exact mem_union_left _ a
  · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ a))
  exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ a))

lemma strip_flags (s : S ⊆ X.kept) : X.strip S ⊆ X.flags := by
  intro d a
  obtain ⟨e,b,rfl|rfl|rfl⟩ := strip_iff.mp a
  · exact kept_flag (s b)
  · exact step (kept_flag (s b))
  exact step (step (kept_flag (s b)))

lemma apart_one (a : d ∈ X.kept) (b : e ∈ X.kept) : d ≠ X.F e := by
  intro l
  have y := invariant (kept_flag b) (kept_steps b).1
  rw [← l] at y
  exact no_one (kept_flag b) (l.symm.trans (X.starts_unique (kept_start b) (kept_start a) y).symm)

lemma apart_two (a : d ∈ X.kept) (b : e ∈ X.kept) : d ≠ X.F (X.F e) := by
  intro l
  have y := first_two b
  rw [← l] at y
  exact no_two (kept_flag b) (kept_steps b).1
    (l.symm.trans (X.starts_unique (kept_start b) (kept_start a) y).symm)

lemma F2_inj (X : Scene) : Set.InjOn (fun d => X.F (X.F d)) (↑X.flags : Set Flag) :=
  fun _ a _ b l => X.F_inj a b (X.F_inj (step a) (step b) l)

lemma strip_count (s : S ⊆ X.kept) : (X.strip S).card=3*S.card := by
  have a : Disjoint S (S.image X.F ∪ S.image fun d => X.F (X.F d)) := by
    apply disjoint_left.mpr
    intro d p q
    rcases mem_union.mp q with q|q
    · obtain ⟨e,r,h⟩ := mem_image.mp q
      exact apart_one (s p) (s r) h.symm
    obtain ⟨e,r,h⟩ := mem_image.mp q
    exact apart_two (s p) (s r) h.symm
  have b : Disjoint (S.image X.F) (S.image fun d => X.F (X.F d)) := by
    apply disjoint_left.mpr
    intro i p q
    obtain ⟨d,m,rfl⟩ := mem_image.mp p
    obtain ⟨e,r,h⟩ := mem_image.mp q
    exact apart_one (s m) (s r) (X.F_inj (kept_flag (s m)) (step (kept_flag (s r))) h.symm)
  have f : (↑S : Set Flag) ⊆ ↑X.flags := fun _ h => kept_flag (s h)
  rw [strip,card_union_of_disjoint a,card_union_of_disjoint b,
    card_image_of_injOn (X.F_inj.mono f),card_image_of_injOn (X.F2_inj.mono f)]
  omega

lemma after_strip (a : d ∈ X.kept) (b : ¬ X.cycles d) :
    X.F (X.F (X.F d)) ∈ X.flags \ X.strip X.kept := by
  have p := kept_flag a
  refine mem_sdiff.mpr ⟨step (step (step p)),?_⟩
  intro l
  obtain ⟨e,r,h|h|h⟩ := strip_iff.mp l
  · have u := first_three a
    rw [← h] at u
    exact b (h.symm.trans (X.starts_unique (kept_start a) (kept_start r) u).symm)
  · exact apart_two r a (X.F_inj (kept_flag r) (step (step p)) h)
  exact apart_one r a (X.F2_inj (kept_flag r) (step p) h)

def spare (X : Scene) := X.flags.card-3*X.kept.card

lemma enough (X : Scene) : 3*X.kept.card ≤ X.flags.card :=
  (strip_count Subset.rfl).symm.trans_le (card_le_card (strip_flags Subset.rfl))

lemma shortage (X : Scene) : (X.kept.filter fun d => ¬ X.cycles d).card ≤ X.spare := by
  have q : (X.flags \ X.strip X.kept).card=X.spare := by
    rw [card_sdiff_of_subset (strip_flags Subset.rfl),strip_count Subset.rfl];rfl
  rw [← q]
  apply card_le_card_of_injOn (fun d => X.F (X.F (X.F d)))
  · exact fun _ a => after_strip (mem_filter.mp a).1 (mem_filter.mp a).2
  intro d a e b l
  have p := kept_flag (mem_filter.mp a).1
  have r := kept_flag (mem_filter.mp b).1
  exact X.F_inj p r (X.F2_inj (step p) (step r) l)

theorem broken_size (X : Scene) : X.broken.card ≤ 4*X.spare := by
  let S := X.kept.filter X.cycles
  have l : S ⊆ X.kept := filter_subset ..
  have r : X.strip S ⊆ X.flags \ X.broken := by
    intro d a
    refine mem_sdiff.mpr ⟨strip_flags l a,fun h => (mem_filter.mp h).2 ?_⟩
    obtain ⟨e,b,t⟩ := strip_iff.mp a
    have q : X.F (X.F (X.F e))=e := (mem_filter.mp b).2
    unfold cycles
    rcases t with rfl|rfl|rfl <;> rw [q]
  have y := card_le_card r
  have t := X.shortage
  have u : S.card + (X.kept.filter fun d => ¬ X.cycles d).card=X.kept.card :=
    card_filter_add_card_filter_not ..
  rw [strip_count l,card_sdiff_of_subset (show X.broken ⊆ X.flags from filter_subset ..)] at y
  have g : X.broken.card ≤ X.flags.card := card_filter_le ..
  unfold spare at t ⊢
  omega

end Scene

end GreenNear
end

/- # A face and multiplicity bound for arbitrary affine arrangements -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

def extra (X : Scene) := ∑ v ∈ X.verts, (X.mult v-3)

def special (X : Scene) := X.flags.filter fun d => X.mult d.v ≠ 3

def bad (X : Scene) := X.rim ∪ (X.special ∪ X.broken)

lemma reserve (X : Scene) :
    X.spare + X.extra ≤ X.doubles.card + 18*X.A.card := by
  have t : X.flags.card+X.extra ≤
      3*(∑ v ∈ X.verts, (X.mult v-1))+X.doubles.card := by
    rw [count_flags,extra,doubles,card_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro v h
    have q := two h
    split <;> omega
  have f := X.enough
  have l := X.lost
  unfold spare
  omega

lemma special_cost (X : Scene) : X.special.card ≤ 4*X.doubles.card+8*X.extra := by
  let V (v : P) := if X.mult v=3 then ∅ else X.fan v
  have s : X.special ⊆ X.verts.biUnion V := by
    intro d a
    obtain ⟨p,h⟩ := mem_filter.mp a
    apply mem_biUnion.mpr
    refine ⟨_,node p,?_⟩
    rw [show V d.v = X.fan d.v from if_neg h]
    exact in_fan.mpr ⟨rfl,thru p⟩
  apply ((card_le_card s).trans card_biUnion_le).trans
  rw [doubles,card_filter,extra,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro v h
  have z := two h
  by_cases e : X.mult v=3
  · rw [show V v=∅ from if_pos e,card_empty]
    exact Nat.zero_le _
  rw [show V v=X.fan v from if_neg e,size_fan]
  split <;> omega

/-- All but a linear multiple of the number of ordinary crossings and lines
are interior flags at a triple vertex with a triangular face on their right. -/
theorem defects (X : Scene) : X.bad.card ≤ 12*X.doubles.card+146*X.A.card := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add_left (card_union_le ..) _).trans
  have a := X.broken_size
  have b := X.special_cost
  have c := X.rim_size
  have w := X.reserve
  omega

def faults (X : Scene) : ℕ → Finset Flag
  | 0 => X.bad
  | r+1 => X.faults r ∪ (X.pull X.R (X.faults r) ∪ X.pull X.T (X.faults r))

def clean (X : Scene) (r : ℕ) (d : Flag) := d ∈ X.flags ∧ d ∉ X.faults r

lemma faults_bound (X : Scene) (r : ℕ) : (X.faults r).card ≤ 3^r*X.bad.card := by
  induction r with
  | zero => simp [faults]
  | succ r ih =>
    rw [faults,pow_succ',mul_assoc]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add_left (card_union_le ..) _).trans
    have a := X.pull_le X.R_inj (X.faults r)
    have b := X.pull_le X.T_inj (X.faults r)
    omega

lemma clean.weaken (a : X.clean n d) (l : i ≤ n) : X.clean i d := by
  induction l with
  | refl => exact a
  | step t ih =>
    apply ih
    refine ⟨a.1,fun h => a.2 ?_⟩
    rw [faults]
    exact mem_union_left _ h

lemma clean.safe (a : X.clean n d) : X.interior d ∧ X.mult d.v=3 ∧ X.cycles d := by
  have t := (a.weaken (Nat.zero_le n)).2
  rw [faults,bad] at t
  refine ⟨of_not_not fun h => t (mem_union_left _ (mem_filter.mpr ⟨a.1,h⟩)),?_,?_⟩
  · by_contra h
    exact t (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨a.1,h⟩)))
  by_contra h
  exact t (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨a.1,h⟩)))

lemma clean.rot (a : X.clean (n+1) d) : X.clean n (X.R d) := by
  refine ⟨turn a.1,fun t => a.2 ?_⟩
  rw [faults]
  exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨a.1,t⟩))

lemma clean.rev (a : X.clean (n+1) d) : X.clean n (X.T d) := by
  refine ⟨across a.1,fun t => a.2 ?_⟩
  rw [faults]
  exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨a.1,t⟩))

end Scene

end GreenNear
end
