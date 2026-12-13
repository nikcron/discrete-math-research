import ProgressionRecords

/-! # Local cubic traces and monotone links

Given a Latin table of records placed injectively on an integer lattice,
suppose a walk of length at most D n visits the locations carrying each
mark, where n bounds the number of marks. Let q² bound the number of
full records on every irreducible cubic. The number of records lying
on a cubic with at least s² local marks within distance s³ for some
s ≥ r is at most 2 n q + 127008 (D + 1) n² / r for r ≥ 144.
The curve and scale may depend on the record. See GreenWindows.maximal.

If, in each of a positive fraction of the windows of any sufficiently
large fixed radius, a dense subsystem has monotone links at just one
role, a single irreducible cubic contains all three marks of a positive
fraction of the original records. See frequent_order.

The window question comes from §§2 and 4 of Nempnett Thrubwell,
Collinear triples, cubic curves and visibility Ramsey,
https://hexagonmath.org/pdf/2612.01655v1. The proof here uses the earlier
trace bound in SquareRoot and the one-sided block estimate in SharedPairs.
-/

/- # Square windows in a discrete layout of selected triples -/

-- The window problem is inspired by the covering argument in section 2 of
-- N. Thrubwell, Collinear triples, cubic curves and visibility Ramsey.
-- Hexagon 2612.01655v1 (13 December 2026).
-- New proof using the trace and block bounds already established above.
noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


/-- Closed balls for the maximum metric on the integer lattice. -/
def box (x : ℤ × ℤ) (m : ℕ) :=
  Icc (x.1-(m:ℤ)) (x.1+m) ×ˢ Icc (x.2-(m:ℤ)) (x.2+m)

lemma box_mem :
    y ∈ box x m ↔ (x.1-(m:ℤ) ≤ y.1 ∧ y.1 ≤ x.1+m) ∧
      (x.2-(m:ℤ) ≤ y.2 ∧ y.2 ≤ x.2+m) := by
  simp only [box,mem_product,mem_Icc]

lemma box_reverse (h : x ∈ box y m) : y ∈ box x m := by
  rw [box_mem] at h ⊢
  omega

lemma box_triangle (h : x ∈ box y m) (g : y ∈ box z n) (p : m+n ≤ l) :
    x ∈ box z l := by
  rw [box_mem] at h g ⊢
  omega

lemma box_widen (h : x ∈ box y m) (p : m ≤ n) : x ∈ box y n := by
  rw [box_mem] at h ⊢
  omega

lemma box_card (x : ℤ × ℤ) (m : ℕ) : (box x m).card = (2*m+1)^2 := by
  rw [box,card_product,Int.card_Icc,Int.card_Icc,sq]
  congr 1 <;> omega

/-- Only records in the prescribed table count towards a window. -/
def patch (T : Finset Triple) (f : Triple → ℤ × ℤ) (x : ℤ × ℤ) (m : ℕ) :=
  T.filter fun t => f t ∈ box x m

lemma patch_card (p : Set.InjOn f (↑T : Set Triple)) (x : ℤ × ℤ) (m : ℕ) :
    (patch T f x m).card ≤ (2*m+1)^2 := by
  rw [← box_card x,← card_image_of_injOn (f:=f)
    (s:=patch T f x m) (fun _ a _ b e => p (mem_filter.mp a).1 (mem_filter.mp b).1 e)]
  exact card_le_card (image_subset_iff.mpr (fun _ a => (mem_filter.mp a).2))

lemma patch_sub (u : U ⊆ T) (h : y ∈ box x m) (p : n+m ≤ l) :
    patch U f y n ⊆ patch T f x l := by
  intro t ht
  obtain ⟨a,b⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨u a,box_triangle b h p⟩

lemma labels_sub (sup : supported T A) (f : Triple → ℤ × ℤ) (x : ℤ × ℤ) (m : ℕ) :
    marksOf (patch T f x m) ⊆ A :=
  marks_le fun _ h => sup _ (mem_filter.mp h).1

def uses (a : P) (t : Triple) : Prop := t.1=a ∨ t.2.1=a ∨ t.2.2=a

lemma label_iff : a ∈ marksOf U ↔ ∃ t ∈ U, uses a t := by
  simp only [marksOf, mem_union, mem_image, uses]
  grind

/-- A visiting time for each incidence, with distances measured in lattice units.
The diagram may have no geometric relation to the original points. -/
def visits (T : Finset Triple) (f : Triple → ℤ × ℤ) (b : ℕ) :=
  ∃ h : P → Triple → ℕ,
    (∀ a, ∀ t ∈ T, uses a t → h a t ≤ b) ∧
    ∀ a, ∀ t ∈ T, uses a t → ∀ u ∈ T, uses a u → ∀ m : ℕ,
      h a t ≤ h a u + m → h a u ≤ h a t + m → f t ∈ box (f u) m

lemma visits.restrict (h : visits T f b) (s : U ⊆ T) (bound : b ≤ n) : visits U f n := by
  obtain ⟨c,d,e⟩ := h
  exact ⟨c,fun a t w z => (d a t (s w) z).trans bound,
    fun a t w z u v => e a t (s w) z u (s v)⟩

end GreenWindows
end

/- # Mean number of labels in a lattice ball -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


lemma same_bucket {u v : ℕ} (hm : 0 < m) (h : u/m=v/m) : u ≤ v + m := by
  have b : u < (u/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  rw [h,add_mul,one_mul] at b
  exact b.le.trans (Nat.add_le_add_right (Nat.div_mul_le_self v m) _)

lemma bucket_size (h : visits T f b) (hm : 0 < m) (a : P) (Z : Finset (ℤ × ℤ)) :
    (Z.filter fun z => a ∈ marksOf (patch T f z (2*m))).card ≤
      (b/m+1)*(7*m)^2 := by
  obtain ⟨clock,d,v⟩ := h
  let near (i : ℕ) (z : ℤ × ℤ) := ∃ t ∈ patch T f z (2*m), uses a t ∧ clock a t / m = i
  let C (i : ℕ) := Z.filter (near i)
  have sub : (Z.filter fun z => a ∈ marksOf (patch T f z (2*m))) ⊆
      (range (b/m+1)).biUnion C := by
    intro z hz
    obtain ⟨w,u⟩ := mem_filter.mp hz
    obtain ⟨t,tv,ta⟩ := label_iff.mp u
    have le : clock a t / m ≤ b / m := Nat.div_le_div_right (d a t (mem_filter.mp tv).1 ta)
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le le),mem_filter.mpr
      ⟨w,t,tv,ta,rfl⟩⟩
  have small (i : ℕ) (_ : i ∈ range (b/m+1)) : (C i).card ≤ (7*m)^2 := by
    rcases (C i).eq_empty_or_nonempty with e|⟨z,hz⟩
    · simp [e]
    obtain ⟨u,uz,ua,ui⟩ := (mem_filter.mp hz).2
    have cov : C i ⊆ box (f u) (3*m) := by
      intro y hy
      obtain ⟨t,ty,ta,ti⟩ := (mem_filter.mp hy).2
      have g := ti.trans ui.symm
      have e := v a t (mem_filter.mp ty).1 ta u (mem_filter.mp uz).1 ua m
        (same_bucket hm g) (same_bucket hm g.symm)
      exact box_triangle (box_reverse (mem_filter.mp ty).2) e (by omega)
    apply (card_le_card cov).trans
    rw [box_card]
    exact Nat.pow_le_pow_left (by omega) _
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum small

lemma swap_membership {ι α : Type} [DecidableEq α] (A : Finset α) (S : Finset ι) (G : ι → Finset α)
    (h : ∀ i ∈ S, G i ⊆ A) :
    (∑ i ∈ S, (G i).card) = ∑ a ∈ A, (S.filter fun i => a ∈ G i).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (h i hi)]

/-- Bound summed over any collection of centers, even if a few
individual windows see far more labels than their radius. -/
theorem sum_width (v : visits T f (D*n)) (s : supported T A) (a : A.card ≤ n)
    (hm : 0 < m) (mn : m ≤ n) (Z : Finset (ℤ × ℤ)) :
    (∑ z ∈ Z, (marksOf (patch T f z (2*m))).card) ≤
      49*(D+1)*n^2*m := by
  rw [swap_membership A Z _ (fun z _ => labels_sub s f z (2*m))]
  apply (sum_le_sum (s:=A) (fun p _ => bucket_size v hm p Z)).trans
  rw [sum_const,smul_eq_mul]
  have k : (D*n/m+1)*m ≤ (D+1)*n := by
    rw [add_mul,one_mul,add_mul D,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) mn
  calc
    _ ≤ n*((D*n/m+1)*(7*m)^2) := Nat.mul_le_mul_right _ a
    _ = 49*n*m*((D*n/m+1)*m) := by ring
    _ ≤ 49*n*m*((D+1)*n) := Nat.mul_le_mul_left _ k
    _ = _ := by ring

end GreenWindows
end

/- # Counting failures to grow a cubic trace -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


/-- A cubic through this record already has r² marks among all records
within lattice distance 8r³. Its other marks need not be on this record. -/
def sees (T : Finset Triple) (f : Triple → ℤ × ℤ) (r : ℕ) (t : Triple) :=
  localCubic (marksOf (patch T f (f t) (8*r^3))) (r^2) t

def losses (T : Finset Triple) (f : Triple → ℤ × ℤ) (r : ℕ) :=
  T.filter fun t => sees T f r t ∧ ¬ sees T f (2*r) t

lemma loss_at (h : t ∈ patch (losses T f r) f x (8*r^3)) :
    t ∈ patch T f x (2*(8*r^3)) ∧
    localCubic (marksOf (patch T f x (2*(8*r^3)))) (r^2) t ∧
    ¬ localCubic (marksOf (patch T f x (2*(8*r^3)))) ((2*r)^2) t := by
  obtain ⟨p,q⟩ := mem_filter.mp h
  obtain ⟨ht,v,w⟩ := mem_filter.mp p
  refine ⟨mem_filter.mpr ⟨ht,box_widen q (by omega)⟩,?_,?_⟩
  · exact GreenGrowth.Layout.monotone_cubic (marks_mono (patch_sub Subset.rfl q (by omega))) v
  intro u
  apply w
  exact GreenGrowth.Layout.monotone_cubic (marks_mono (patch_sub Subset.rfl (box_reverse q)
    (by rw [mul_pow];omega))) u

/-- Either Bézout bounds the sum of the large traces, or there were
already so many labels that the whole ball can be paid for. -/
lemma loss_patch (l : T ⊆ L.T) (p : Set.InjOn f (↑T : Set Triple))
    (hr : 0 < r) (x : ℤ × ℤ) :
    (patch (losses T f r) f x (8*r^3)).card ≤
      (marksOf (patch T f x (2*(8*r^3)))).card * (10368*r^2) := by
  let W := marksOf (patch T f x (2*(8*r^3)))
  let G := patch (losses T f r) f x (8*r^3)
  have sup : supported G W := fun _ h => support_self _ _ (loss_at h).1
  have sub : G ⊆ T := fun _ h => (mem_filter.mp (loss_at h).1).1
  change G.card ≤ W.card * (10368*r^2)
  by_cases sc : 18*W.card ≤ (r^2)^2
  · have c : G.card ≤ 2*W.card*((2*r)^2) := by
      apply charge_traces l sup sub sc
      intro t ht
      obtain ⟨_,⟨F,u,g,h⟩,v⟩ := loss_at ht
      refine ⟨F,u,g,h,?_⟩
      by_contra! e
      exact v ⟨F,u,g,e.le⟩
    nlinarith only [c,show 0 ≤ W.card*r^2 from Nat.zero_le _]
  have ip : Set.InjOn f (↑(losses T f r) : Set Triple) :=
    fun _ a _ b e => p (mem_filter.mp a).1 (mem_filter.mp b).1 e
  have pos : 0 < r^3 := by positivity
  calc
    _ ≤ (2*(8*r^3)+1)^2 := patch_card ip _ _
    _ ≤ (24*r^3)^2 := Nat.pow_le_pow_left (by omega) _
    _ = (r^2)^2 * (576*r^2) := by ring
    _ ≤ (18*W.card) * (576*r^2) := Nat.mul_le_mul_right _ (le_of_not_ge sc)
    _ = _ := by ring

end GreenWindows
end

/- # From a single square to a uniform estimate on failed records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


/-- Count a record at all integer centers whose ball contains it. -/
lemma sum_patch (T : Finset Triple) (f : Triple → ℤ × ℤ) (m : ℕ) :
    ∃ Z : Finset (ℤ × ℤ), (∑ z ∈ Z, (patch T f z m).card) = T.card*(2*m+1)^2 := by
  let Z := T.biUnion fun t => box (f t) m
  refine ⟨Z,?_⟩
  have e (t) (h : t ∈ T) :
      Z.filter (fun z => t ∈ patch T f z m) = box (f t) m := by
    ext z
    constructor
    · exact fun hz => box_reverse (mem_filter.mp (mem_filter.mp hz).2).2
    exact fun hz => mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,h,hz⟩,
      mem_filter.mpr ⟨h,box_reverse hz⟩⟩
  rw [swap_membership T Z (fun z => patch T f z m) (fun _ _ => filter_subset ..)]
  calc
    _ = ∑ _t ∈ T, (2*m+1)^2 := sum_congr rfl fun t ht => by rw [e t ht,box_card]
    _ = _ := by rw [sum_const,smul_eq_mul]

/-- At scale r, at most 63504(D+1)n²/r records can fail to continue. -/
theorem sum_losses (l : T ⊆ L.T) (p : Set.InjOn f (↑T : Set Triple))
    (v : visits T f (D*n)) (s : supported T A) (a : A.card ≤ n)
    (hr : 0 < r) (rn : 8*r^3 ≤ n) :
    r*(losses T f r).card ≤ 63504*(D+1)*n^2 := by
  obtain ⟨Z,h⟩ := sum_patch (losses T f r) f (8*r^3)
  have w := sum_width v s a (by positivity) rn Z
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 64*r^5 by positivity)
  calc
    _ = (losses T f r).card * (8*r^3)^2 := by ring
    _ ≤ (losses T f r).card * (2*(8*r^3)+1)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := h.symm
    _ ≤ ∑ z ∈ Z, (marksOf (patch T f z (2*(8*r^3)))).card * (10368*r^2) :=
      sum_le_sum (fun z _ => loss_patch l p hr z)
    _ ≤ (49*(D+1)*n^2*(8*r^3)) * (10368*r^2) := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ w
    _ = _ := by ring

end GreenWindows
end

/- # From complete records on large traces to a single cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


/-- The parameter q bounds the square root of the number of complete
records carried by any one irreducible cubic. -/
def limited (T : Finset Triple) (q : ℕ) :=
  ∀ F, trueCubic F → (hits T F).card ≤ q^2

lemma trace_top (l : T ⊆ L.T) (h : limited T q)
    (w : X ∈ traces A s b) : (internalRecords T X).card ≤ X.card*q := by
  obtain ⟨F,u,rfl⟩ := (mem_filter.mp w).2.2.2
  have v : internalRecords T (zerosIn A F) ⊆ hits T F := by
    intro t ht
    obtain ⟨y,z,g,j⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨y,(mem_filter.mp z).2,(mem_filter.mp g).2,(mem_filter.mp j).2⟩
  rcases le_total q (zerosIn A F).card with p|p
  · exact (card_le_card v).trans ((h F u).trans (by rw [sq];exact Nat.mul_le_mul_right _ p))
  have g : supported (internalRecords T (zerosIn A F)) (zerosIn A F) :=
    fun _ e => (mem_filter.mp e).2
  have y := GreenSweep.sup_count ((filter_subset ..).trans l) g
  rw [sq] at y
  exact y.trans (Nat.mul_le_mul_left _ p)

/-- The large trace count uses the largest *complete record* family on
a cubic. A bound on the number of points of any one cubic also suffices. -/
theorem sum_top (l : T ⊆ L.T) (h : limited T q) (g : G ⊆ T) (u : supported T A)
    (scale : 18*A.card ≤ s^2) (c : ∀ t ∈ G, localCubic A s t) :
    G.card ≤ 2*A.card*q := by
  have cover : G ⊆ (traces A s A.card).biUnion (internalRecords T) := by
    intro t ht
    obtain ⟨F,v,⟨x,y,z⟩,lo⟩ := c t ht
    have a : zerosIn A F ∈ traces A s A.card :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),lo,
        card_le_card (filter_subset ..),F,v,rfl⟩
    obtain ⟨p,b,d⟩ := u _ (g ht)
    exact mem_biUnion.mpr ⟨_,a,mem_filter.mpr ⟨g ht,mem_filter.mpr ⟨p,x⟩,
      mem_filter.mpr ⟨b,y⟩,mem_filter.mpr ⟨d,z⟩⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=traces A s A.card) (fun _ z => trace_top l h z)).trans
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (trace_sum scale _)

end GreenWindows
end

/- # A maximal inequality for local cubic traces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


/-- The extra alternative at the initial scale absorbs the factor of
two from rounding to a geometric progression of radii. -/
def visible (T : Finset Triple) (f : Triple → ℤ × ℤ) (r : ℕ) :=
  T.filter fun t => sees T f r t ∨
    ∃ m ≥ r, localCubic (marksOf (patch T f (f t) (m^3))) (m^2) t

lemma lower_threshold (h : localCubic X s t) (p : m ≤ s) : localCubic X m t := by
  obtain ⟨F,u,t,h⟩ := h
  exact ⟨F,u,t,p.trans h⟩

lemma advances (T : Finset Triple) (f : Triple → ℤ × ℤ) (r : ℕ) :
    visible T f r ⊆ losses T f r ∪ visible T f (2*r) := by
  intro t ht
  obtain ⟨a,b⟩ := mem_filter.mp ht
  by_cases w : t ∈ visible T f (2*r)
  · exact mem_union_right _ w
  refine mem_union_left _ (mem_filter.mpr ⟨a,?_,fun h => w (mem_filter.mpr ⟨a,.inl h⟩)⟩)
  rcases b with b|⟨m,u,q⟩
  · exact b
  have sm : m ≤ 2*r := by
    by_contra! h
    exact w (mem_filter.mpr ⟨a,.inr ⟨m,h.le,q⟩⟩)
  have e : m^3 ≤ 8*r^3 := by simpa [mul_pow] using Nat.pow_le_pow_left sm 3
  have sub : patch T f (f t) (m^3) ⊆ patch T f (f t) (8*r^3) := by
    intro x h
    obtain ⟨d,hz⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨d,box_widen hz e⟩
  exact lower_threshold (GreenGrowth.Layout.monotone_cubic (marks_mono sub) q)
    (Nat.pow_le_pow_left u 2)

lemma visible_top (l : T ⊆ L.T) (h : limited T q) (u : supported T A)
    (scale : 18*A.card ≤ (r^2)^2) (f : Triple → ℤ × ℤ) :
    (visible T f r).card ≤ 2*A.card*q := by
  apply sum_top l h (filter_subset ..) u scale
  intro t ht
  rcases (mem_filter.mp ht).2 with p|⟨m,g,p⟩
  · exact GreenGrowth.Layout.monotone_cubic (labels_sub u _ _ _) p
  exact lower_threshold (GreenGrowth.Layout.monotone_cubic (labels_sub u _ _ _) p)
    (Nat.pow_le_pow_left g 2)

/-- A bound simultaneous over all radii. There is no assumption on
which irreducible cubic witnesses visibility, and the witnessing
polynomial, window and scale can vary independently for every record. -/
theorem maximal (l : T ⊆ L.T) (p : Set.InjOn f (↑T : Set Triple))
    (v : visits T f (D*n)) (s : supported T A) (a : A.card ≤ n)
    (h : limited T q) (hr : 144 ≤ r) :
    r*(visible T f r).card ≤ 127008*(D+1)*n^2 + r*(2*n*q) := by
  suffices ∀ j : ℕ, ∀ b : ℕ, 144 ≤ b → n < b+j →
      b*(visible T f b).card ≤ 127008*(D+1)*n^2 + b*(2*n*q) from
    this n r hr (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro b hb e
    by_cases c : 8*b^3 ≤ n
    · have y : b ≤ n := by
        have g : b^1 ≤ b^3 := Nat.pow_le_pow_right (by omega) (by decide)
        rw [pow_one] at g
        omega
      have u := ih (j-1) (by omega) (2*b) (by omega) (by omega)
      have k := sum_losses l p v s a (show 0 < b by omega) c
      have d := Nat.mul_le_mul_left b ((card_le_card (advances T f b)).trans (card_union_le ..))
      rw [mul_add] at d
      nlinarith only [k,d,u]
    have w : 18*A.card ≤ (b^2)^2 := calc
      _ ≤ 18*(8*b^3) := Nat.mul_le_mul_left _ (a.trans (le_of_not_ge c))
      _ = 144*b^3 := by ring
      _ ≤ b*b^3 := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
    have d := (visible_top l h s w f).trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 a))
    exact (Nat.mul_le_mul_left b d).trans (Nat.le_add_left _ _)

end GreenWindows
end

/- # The number of centers with a popular local cubic -/

-- For the local cubic and link questions see sections 2 and 3 of
-- N. Thrubwell, Collinear triples, cubic curves and visibility Ramsey.
-- Hexagon 2612.01655v1 (13 December 2026).
-- New proof using the trace and block bounds already established above.
noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


lemma full_trace (l : U ⊆ L.T) (h : supported U A) (F : Curve) :
    (hits U F).card ≤ (zerosIn A F).card^2 := by
  apply GreenSweep.sup_count ((filter_subset ..).trans l)
  intro t ht
  obtain ⟨p,x,y,z⟩ := mem_filter.mp ht
  obtain ⟨i,j,k⟩ := h _ p
  exact ⟨mem_filter.mpr ⟨i,x⟩,mem_filter.mpr ⟨j,y⟩,mem_filter.mpr ⟨k,z⟩⟩

lemma rich_visible (l : T ⊆ L.T) (hp : 0 < K) (c : trueCubic F)
    (lo : K*(r^2)^2 ≤ m^2) (hi : m ≤ 4*r^3)
    (dense : m^2 ≤ K*(hits (patch T f x m) F).card) :
    hits (patch T f x m) F ⊆ patch (visible T f r) f x m := by
  have g := full_trace ((filter_subset (fun t => f t ∈ box x m) T).trans l)
    (support_self _ ) F
  have w := Nat.le_of_mul_le_mul_left ((lo.trans dense).trans (Nat.mul_le_mul_left _ g)) hp
  have sz : r^2 ≤ (zerosIn (marksOf (patch T f x m)) F).card := by
    by_contra! e
    exact (not_lt.mpr w) (Nat.pow_lt_pow_left e (by decide))
  intro t ht
  obtain ⟨z,d⟩ := mem_filter.mp ht
  obtain ⟨p,q⟩ := mem_filter.mp z
  have u : patch T f x m ⊆ patch T f (f t) (8*r^3) :=
    patch_sub Subset.rfl (box_reverse q) (by omega)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨p,.inl ?_⟩,q⟩
  exact GreenGrowth.Layout.monotone_cubic (marks_mono u) ⟨F,c,d,sz⟩

lemma total_patch (T : Finset Triple) (f : Triple → ℤ × ℤ)
    (Z : Finset (ℤ × ℤ)) (m : ℕ) :
    (∑ z ∈ Z, (patch T f z m).card) ≤ T.card*(2*m+1)^2 := by
  rw [swap_membership T Z (fun z => patch T f z m) (fun _ _ => filter_subset ..)]
  have w (t) (_ : t ∈ T) : (Z.filter fun z => t ∈ patch T f z m).card ≤ (2*m+1)^2 := by
    rw [← box_card (f t)]
    exact card_le_card fun _ h => box_reverse (mem_filter.mp (mem_filter.mp h).2).2
  simpa only [sum_const,smul_eq_mul] using sum_le_sum w

theorem frequent_bound (l : T ⊆ L.T) (p : Set.InjOn f (↑T : Set Triple))
    (v : visits T f (D*n)) (s : supported T A) (a : A.card ≤ n)
    (h : limited T q) (hr : 144 ≤ r) (hp : 0 < K) (hm : 0 < m)
    (lo : K*(r^2)^2 ≤ m^2) (hi : m ≤ 4*r^3)
    (localRich : ∀ z ∈ Z, richCopy (patch T f z m) m K) :
    r*Z.card ≤ 9*K*(127008*(D+1)*n^2+r*(2*n*q)) := by
  have d (z) (hz : z ∈ Z) : m^2 ≤ K*(patch (visible T f r) f z m).card := by
    obtain ⟨F,c,g⟩ := localRich z hz
    exact g.trans (Nat.mul_le_mul_left _ (card_le_card (rich_visible l hp c lo hi g)))
  have g := sum_le_sum d
  rw [sum_const,smul_eq_mul,← mul_sum] at g
  have c := g.trans (Nat.mul_le_mul_left _ (total_patch _ _ _ _))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
  calc
    _ = r*(Z.card*m^2) := mul_assoc ..
    _ ≤ r*(K*((visible T f r).card*(2*m+1)^2)) := Nat.mul_le_mul_left _ c
    _ ≤ r*(K*((visible T f r).card*(3*m)^2)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) _)))
    _ = 9*K*(r*(visible T f r).card)*m^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (maximal l p v s a h hr))

end GreenWindows
end

/- # Locally popular cubic records force a globally popular cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


lemma usable (K B : ℕ) (p : 0 < K) (m : ℕ) (w : K*(K+B)^2 ≤ m) :
    ∃ r ≥ B, K*(r^2)^2 ≤ m^2 ∧ m ≤ 4*r^3 := by
  let r := (m/K).sqrt
  have g : K+B ≤ r := Nat.le_sqrt.mpr (Nat.le_div_iff_mul_le p |>.mpr
    (by simpa only [sq,mul_comm K] using w))
  have a : K*r^2 ≤ m := (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans (Nat.mul_div_le _ _)
  have e : m < (r+1)^2*K := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_sqrt' _)
  refine ⟨r,by omega,?_,?_⟩
  · have z := Nat.pow_le_pow_right (show 0 < K by omega) (show 1 ≤ 2 by decide)
    rw [pow_one] at z
    apply (Nat.mul_le_mul_right _ z).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left a _
  exact e.le.trans (calc
    _ ≤ (2*r)^2*r := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
    _ = _ := by ring)

lemma least_limit (T : Finset Triple) :
    ∃ q, limited T q ∧ (q=0 ∨ ∃ F, trueCubic F ∧ q^2 ≤ 4*(hits T F).card) := by
  have avail : ∃ q, limited T q := by
    refine ⟨T.card,fun F _ => (card_filter_le ..).trans ?_⟩
    nlinarith
  let q := Nat.find avail
  refine ⟨q,Nat.find_spec avail,?_⟩
  by_cases z : q=0
  · exact .inl z
  have u : ¬ limited T (q-1) := Nat.find_min avail (show q-1 < q by omega)
  unfold limited at u
  push Not at u
  obtain ⟨F,c,h⟩ := u
  refine .inr ⟨F,c,?_⟩
  by_cases d : q=1
  · rw [d]
    omega
  calc
    _ ≤ (2*(q-1))^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*(q-1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h.le

lemma limit_capture (T : Finset Triple) (p : 0 < n)
    (h : ∀ q, limited T q → n ≤ C*q) : richCopy T n (4*C^2) := by
  obtain ⟨q,b,u⟩ := least_limit T
  have g := h q b
  rcases u with rfl|⟨F,d,r⟩
  · simp only [mul_zero] at g
    omega
  refine ⟨F,d,(Nat.pow_le_pow_left g 2).trans ?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ r).trans (le_of_eq (by ring))

lemma dominant_limit (np : 0 < n) (rp : 0 < r)
    (hr : 2*C*9*K*127008*(D+1) ≤ r)
    (den : n^2 ≤ C*b)
    (up : r*b ≤ 9*K*(127008*(D+1)*n^2+r*(2*n*q))) :
    n ≤ (36*C*K)*q := by
  have w := Nat.mul_le_mul_right (n^2) hr
  have a := Nat.mul_le_mul_left r den
  have u := Nat.mul_le_mul_left C up
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos rp np)
  nlinarith only [w,a,u]

theorem local_to_global (C K D : ℕ) (hp : 0 < K) :
    ∃ M : ℕ, ∀ {A : Finset P} {T : Finset Triple} {n m : ℕ}
      {L : Latin} {f : Triple → ℤ × ℤ} {Z : Finset (ℤ × ℤ)},
      0 < n → M ≤ m → T ⊆ L.T → Set.InjOn f (↑T : Set Triple) →
      visits T f (D*n) → supported T A → A.card ≤ n →
      n^2 ≤ C*Z.card → (∀ z ∈ Z, richCopy (patch T f z m) m K) →
      richCopy T n (4*(36*C*K)^2) := by
  let B := 144 + 2*C*9*K*127008*(D+1)
  refine ⟨K*(K+B)^2,?_⟩
  intro A T n m L f Z np big l p v s a den c
  obtain ⟨r,rb,lo,hi⟩ := usable K B hp m big
  unfold B at rb
  apply limit_capture T np
  intro q h
  have mp : 0 < m := lt_of_lt_of_le (by unfold B;positivity) big
  have up := frequent_bound l p v s a h (show 144 ≤ r by omega) hp mp lo hi c
  exact dominant_limit np (by omega) (by omega) den up

end GreenWindows
end

/- # One ordered family of matchings -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}

open GreenPrivate
variable {R S : P → ℕ} {d : P → Bool}

def ranking (A : Finset P) (R : P → ℕ) :=
  Set.InjOn R (↑A : Set P) ∧ ∀ x ∈ A, R x ≤ A.card

def along (T : Finset Triple) (R S : P → ℕ) (d : P → Bool) :=
  ∀ t ∈ T, ∀ u ∈ T, t.1=u.1 → R t.2.1 ≤ R u.2.1 →
    if d t.1 then S t.2.2 ≤ S u.2.2 else S u.2.2 ≤ S t.2.2

/-- Only links at the first mark are assumed monotone. Their signs
are permitted to vary with that mark. -/
def one_order (A : Finset P) (T : Finset Triple) :=
  ∃ R S d, ranking A R ∧ ranking A S ∧ along T R S d

def slice (R : P → ℕ) (m : ℕ) (a : P) := R a / m

lemma rank_slice (u : ranking A R) (h : 0 < m) (i : ℕ) :
    (members A (slice R m) i).card ≤ m := by
  let I := Ico (i*m) (i*m+m)
  have g : Set.InjOn R (↑(members A (slice R m) i) : Set P) :=
    fun _ a _ b e => u.1 (mem_filter.mp a).1 (mem_filter.mp b).1 e
  have p : (members A (slice R m) i).image R ⊆ I := by
    refine image_subset_iff.mpr (fun x hx => ?_)
    have d : R x / m = i := (mem_filter.mp hx).2
    subst i
    have z := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (R x/m))
    rw [Nat.succ_mul] at z
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,z⟩
  rw [← card_image_of_injOn g]
  exact (card_le_card p).trans (by simp [I])

lemma rank_bins (u : ranking A R) (mn : m ≤ A.card) :
    (A.image (slice R m)).card*m ≤ 2*A.card := by
  have s : A.image (slice R m) ⊆ GreenOrders.bins A.card m :=
    image_subset_iff.mpr (fun _ e => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (u.2 _ e))))
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (card_le_card s)).trans (GreenOrders.bins_count mn)

def height (d : P → Bool) (n : ℕ) (x : P × ℕ × ℕ) :=
  (x.1, x.2.1 + (if d x.1 then x.2.2 else n - x.2.2))

lemma sum_inj (sup : supported T A) (s : ranking A S) (w : along T R S d)
    (ht : t ∈ T) (hu : u ∈ T) (e : t.1=u.1) (g : R t.2.1 ≤ R u.2.1)
    (p : height d (A.card/m) (key (slice R m) (slice S m) t) =
       height d (A.card/m) (key (slice R m) (slice S m) u)) :
    key (slice R m) (slice S m) t = key (slice R m) (slice S m) u := by
  have y : R t.2.1 / m ≤ R u.2.1 / m := Nat.div_le_div_right g
  have a : S t.2.2 / m ≤ A.card / m :=
    Nat.div_le_div_right (s.2 _ (sup _ ht).2.2)
  have b : S u.2.2 / m ≤ A.card / m :=
    Nat.div_le_div_right (s.2 _ (sup _ hu).2.2)
  have v := w _ ht _ hu e g
  simp only [height,GreenPrivate.key,slice,← e,Prod.mk.injEq,eq_self,true_and] at p ⊢
  cases h : d t.1
  · simp only [h, Bool.false_eq_true,if_false] at p v
    have j : S u.2.2 / m ≤ S t.2.2 / m := Nat.div_le_div_right v
    omega
  · simp only [h, if_true] at p v
    have j : S t.2.2 / m ≤ S u.2.2 / m := Nat.div_le_div_right v
    omega

end GreenWindows
end

/- # Every monotone link meets few pairs of blocks -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}

open GreenPrivate
variable {R S : P → ℕ} {d : P → Bool}

lemma key_count (sup : supported T A) (s : ranking A S) (u : ranking A R)
    (w : along T R S d) (mn : m ≤ A.card) :
    (T.image (GreenPrivate.key (slice R m) (slice S m))).card*m ≤ 3*A.card^2 := by
  let V := T.image (GreenPrivate.key (slice R m) (slice S m))
  let I := A.card/m
  have inj : Set.InjOn (height d I) (↑V : Set (P × ℕ × ℕ)) := by
    intro g hg b hb h
    obtain ⟨t,tv,rfl⟩ := mem_image.mp hg
    obtain ⟨y,yv,rfl⟩ := mem_image.mp hb
    have e : t.1=y.1 := (Prod.mk.inj h).1
    rcases le_total (R t.2.1) (R y.2.1) with a|a
    · exact sum_inj sup s w tv yv e a h
    exact (sum_inj sup s w yv tv e.symm a h.symm).symm
  have z : V.image (height d I) ⊆ A ×ˢ range (2*I+1) := by
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨t,h,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b,c⟩ := sup _ h
    have x : R t.2.1/m ≤ I := Nat.div_le_div_right (u.2 _ b)
    have y : S t.2.2/m ≤ I := Nat.div_le_div_right (s.2 _ c)
    refine mem_product.mpr ⟨a,mem_range.mpr ?_⟩
    have b : (if d t.1 then S t.2.2/m else I-S t.2.2/m) ≤ I := by
      split
      · exact y
      · exact Nat.sub_le _ _
    exact Nat.lt_succ_of_le ((Nat.add_le_add x b).trans (by omega))
  change V.card*m ≤ _
  rw [← card_image_of_injOn inj]
  apply (Nat.mul_le_mul_right _ (card_le_card z)).trans
  rw [card_product,card_range,mul_assoc]
  have f : (2*I+1)*m ≤ 3*A.card := by
    have y : I*m ≤ A.card := Nat.div_mul_le_self _ _
    rw [add_mul,mul_assoc,one_mul]
    omega
  exact (Nat.mul_le_mul_left _ f).trans (le_of_eq (by ring))

lemma order_efficient (w : one_order A T) (sup : supported T A) (mp : 0 < m)
    (mn : m ≤ A.card) : efficient A T m 3 := by
  obtain ⟨R,S,d,u,s,h⟩ := w
  exact ⟨slice R m,slice S m,(rank_bins u mn).trans (by omega),
    rank_slice u mp,rank_slice s mp,key_count sup s u h mn⟩

theorem ordered_capture (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Triple},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
      A.card^2 ≤ C*T.card → one_order A T → richCopy T A.card K := by
  obtain ⟨b,h⟩ := block_capture k C 3 hk hc (by decide)
  obtain ⟨K,N,z,w⟩ := h (b+1) (by omega)
  refine ⟨K,N+b+1,z,?_⟩
  intro A T big cap d den o
  exact w (by omega) cap d den (order_efficient o d.support (by omega) (by omega))

end GreenWindows
end

/- # Local monotone links on a positive proportion of windows -/

noncomputable section
open scoped Classical
open Finset

namespace GreenWindows

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
variable {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ} {Z : Finset (ℤ × ℤ)}


def link_patch (T : Finset Triple) (m C : ℕ) :=
  ∃ U ⊆ T, m^2 ≤ C*U.card ∧ (marksOf U).card ≤ C*m ∧ one_order (marksOf U) U

lemma on_support (h : triples A T) : triples (marksOf T) T := by
  intro t ht
  obtain ⟨x,y,z⟩ := support_self T _ ht
  exact ⟨x,y,z,(h t ht).2.2.2⟩

theorem link_patches (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Triple} {m : ℕ} {L : Latin},
      N ≤ m → Green69.AtMostOnLine k A → triples A T →
      T ⊆ L.T → link_patch T m C → richCopy T m K := by
  obtain ⟨K,N,z,h⟩ := ordered_capture k (C^2*C) hk (by positivity)
  refine ⟨C*K,C*N,by positivity,?_⟩
  rintro A T m L big cap d sub ⟨U,u,g,s,p⟩
  have v := GreenSweep.sup_count (u.trans sub) (support_self U)
  have w := g.trans (Nat.mul_le_mul_left C v)
  have a : m ≤ C*(marksOf U).card := by
    have q : C ≤ C^2 := by nlinarith
    by_contra! e
    have x := Nat.pow_lt_pow_left e (show 2 ≠ 0 by decide)
    rw [mul_pow] at x
    exact x.not_ge (w.trans (Nat.mul_le_mul_right _ q))
  have b := d.sub u
  have c : Green69.AtMostOnLine k (marksOf U) :=
    fun X t => cap X (t.trans (marks_le b.support))
  have den : (marksOf U).card^2 ≤ C^2*C*U.card := calc
    _ ≤ (C*m)^2 := Nat.pow_le_pow_left s _
    _ ≤ _ := by rw [mul_pow,mul_assoc];exact Nat.mul_le_mul_left _ g
  obtain ⟨F,y,r⟩ := h (Nat.le_of_mul_le_mul_left (big.trans a) hc) c (on_support b) den p
  refine ⟨F,y,w.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (r.trans (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ u))))

/-- Local orders can depend arbitrarily on the center. Neither the order
nor a single witnessing cubic needs to be shared between windows. -/
theorem frequent_order (k C D : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K M : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Triple} {n m : ℕ}
      {L : Latin} {f : Triple → ℤ × ℤ} {Z : Finset (ℤ × ℤ)},
      0 < n → M ≤ m → Green69.AtMostOnLine k A → triples A T → T ⊆ L.T →
      Set.InjOn f (↑T : Set Triple) → visits T f (D*n) → A.card ≤ n →
      n^2 ≤ C*Z.card → (∀ z ∈ Z, link_patch (patch T f z m) m C) →
      richCopy T n K := by
  obtain ⟨K,N,z,h⟩ := link_patches k C hk hc
  obtain ⟨M,w⟩ := local_to_global C K D z
  refine ⟨4*(36*C*K)^2,N+M,by positivity,?_⟩
  intro A T n m L f Z np big cap t l p v s den u
  apply w np (show M ≤ m by omega) l p v t.support s den
  exact fun z a => h (by omega) cap (t.sub (filter_subset ..)) ((filter_subset ..).trans l) (u z a)

end GreenWindows
end
