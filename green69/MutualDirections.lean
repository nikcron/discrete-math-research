import PrivateIntervals

/-! # Bounding the largest group of mutually covered marks suffices

Extend the private angular interval theorem from no mutual pair to
a bounded maximum size of a set in which every point covers every
other one. Count bracketing anchor pairs first. After fixing the
anchors and the sign, the problematic pairs are comparabilities of
a partial order, with equality of scores allowed. Color by maximum
predecessor chain length and retain one class. This permits even
quadratically many mutual pairs in the full interval system.
See GreenOrders.clique_capture.
-/

/- # Bounded reciprocal cliques and coloring by lengths of chains -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s : ℝ}
    {theta : P → ℝ} {R : P → P → Prop} {S : Finset P}
variable {F G Ht : P → ℝ} {M : Finset P}

/-- A strict order comparing two scores in opposite directions.
Ties of both scores use an injective auxiliary key. -/
def before (F G H : P → ℝ) (x y : P) :=
  F x ≤ F y ∧ G y ≤ G x ∧ (F x < F y ∨ G y < G x ∨ H x < H y)

lemma before.trans (u : before F G Ht x y) (v : before F G Ht y z) : before F G Ht x z := by
  unfold before at *
  grind

lemma before.irrefl (F G H : P → ℝ) (x : P) : ¬ before F G H x x := by simp [before]

def overlap (F G : P → ℝ) (x y : P) := (F x-F y)*(G x-G y) ≤ 0

lemma before.hit (u : before F G Ht x y) : overlap F G x y :=
  mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u.1) (sub_nonneg.mpr u.2.1)

lemma overlap.ordered (u : overlap F G x y) (v : Ht x ≠ Ht y) :
    before F G Ht x y ∨ before F G Ht y x := by
  unfold before
  unfold overlap at u
  rw [mul_nonpos_iff] at u
  simp only [sub_nonpos,sub_nonneg] at u
  grind

def chainOn (F G H : P → ℝ) (U : Finset P) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → before F G H x y ∨ before F G H y x

def prior (S : Finset P) (F G H : P → ℝ) (p : P) :=
  S.powerset.filter fun U => chainOn F G H U ∧ ∀ x ∈ U, before F G H x p

def depth (S : Finset P) (F G H : P → ℝ) (p : P) :=
  (prior S F G H p).sup Finset.card

lemma top_chain (S : Finset P) (F G H : P → ℝ) (p : P) :
    ∃ U ∈ prior S F G H p, depth S F G H p=U.card := by
  have g : (prior S F G H p).Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [chainOn]⟩⟩
  exact exists_mem_eq_sup _ g _

lemma depth_lt (s : x ∈ S) (v : before F G Ht x y) : depth S F G Ht x < depth S F G Ht y := by
  obtain ⟨U,h,e⟩ := top_chain S F G Ht x
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  have n : x ∉ U := fun t => before.irrefl _ _ _ _ (c x t)
  have f : insert x U ∈ prior S F G Ht y := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset s (mem_powerset.mp a)),?_,?_⟩
    · intro p g q d l
      rcases mem_insert.mp g with rfl|gp <;> rcases mem_insert.mp d with rfl|dq
      · exact (l rfl).elim
      · exact Or.inr (c _ dq)
      · exact Or.inl (c _ gp)
      exact b p gp q dq l
    intro q r
    rcases mem_insert.mp r with rfl|d
    · exact v
    exact (c _ d).trans v
  have l : (insert x U).card ≤ depth S F G Ht y := Finset.le_sup (f:=Finset.card) f
  rwa [card_insert_of_notMem n,← e] at l

def cliques (R : P → P → Prop) (A : Finset P) (J : ℕ) :=
  ∀ U ⊆ A, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R x y) → U.card ≤ J

lemma coloring (s : S ⊆ A) (u : cliques R A J)
    (link : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → overlap F G x y → R x y) :
    ∃ c : P → ℕ, (∀ p, c p ≤ J) ∧ ∀ x ∈ S, ∀ y ∈ S, x≠y → c x=c y → ¬ overlap F G x y := by
  obtain ⟨t,h⟩ := GreenSweep.general_view S
  let H := GreenSweep.horiz t
  refine ⟨depth S F G H,?_,?_⟩
  · intro p
    obtain ⟨U,a,e⟩ := top_chain S F G H p
    obtain ⟨b,w,_⟩ := mem_filter.mp a
    have r := mem_powerset.mp b
    rw [e]
    apply u U (r.trans s)
    intro x g y q d
    apply link x (r g) y (r q) d
    rcases w x g y q d with z|z
    · exact z.hit
    unfold overlap
    rw [show (F x-F y)*(G x-G y)=(F y-F x)*(G y-G x) by ring]
    exact z.hit
  intro x a y b d e f
  have n : H x≠H y := fun l => d (h a b l)
  rcases f.ordered n with z|z
  · exact e.not_lt (depth_lt a z)
  exact e.not_gt (depth_lt b z)

end GreenOrders
end

/- # The graph of shared directions between the chosen anchors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s : ℝ}
    {theta : P → ℝ} {R : P → P → Prop} {S : Finset P}
variable {F G Ht : P → ℝ} {M : Finset P}

def firstHeight (a b c : P) (s : ℝ) (x : P) := ht (crossView a b c s x) 0
def lastHeight (a b c : P) (s : ℝ) (x : P) := ht (crossView a b c s x) 1

lemma test_order (d : orient a b x ≠ 0) (e : orient a b y ≠ 0) (v : orient a b c ≠ 0)
    (s : ℝ) : overlap (firstHeight a b c s) (lastHeight a b c s) x y ↔ test a b s x y ≤ 0 := by
  let z := -orient a b c/(orient a b x*orient a b y)
  have f : z≠0 := div_ne_zero (neg_ne_zero.mpr v) (mul_ne_zero d e)
  have k : (firstHeight a b c s x-firstHeight a b c s y)*
      (lastHeight a b c s x-lastHeight a b c s y)=z^2*test a b s x y := by
    unfold firstHeight lastHeight
    rw [cross_diff d e,cross_diff d e,beam_eq,beam_eq]
    unfold z test
    ring
  unfold overlap
  rw [k]
  exact ⟨fun h => le_of_not_gt fun t => h.not_gt (mul_pos (sq_pos_of_ne_zero f) t),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)⟩

lemma off_axis (o : Planar A k L) (u : Intervals A theta R)
    (h : p ∈ poles (signed L.T theta a b s)) : orient a b p ≠ 0 := by
  have g := pole_mem o h
  obtain ⟨t,z,rfl⟩ := mem_image.mp h
  obtain ⟨_,i,j,m,n⟩ := mem_filter.mp (mem_filter.mp z).1
  obtain ⟨ay,al⟩ := seen_from o i
  obtain ⟨by',bl⟩ := seen_from o j
  have l := u.regular _ g _ ay al
  have d := u.regular _ g _ by' bl
  rw [show orient a b t.2.1=orient b t.2.1 a by
    simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub];ring,orient_angle d l]
  exact mul_ne_zero (mul_ne_zero d l) (sub_ne_zero.mpr (m.trans n).ne')

lemma signed_coloring (o : Planar A k L) (u : Intervals A theta R)
    (d : respects R L.T) (w : cliques R A J) (ab : a≠b) (s : ℝ) :
    let V := poles (signed L.T theta a b s)
    ∃ c : P → ℕ, (∀ p, c p ≤ J) ∧ ∀ x ∈ V, ∀ y ∈ V, x≠y → c x=c y → 0<test a b s x y := by
  let V := poles (signed L.T theta a b s)
  obtain ⟨c,v⟩ := third_anchor ab
  have y : V ⊆ A := fun _ h => pole_mem o h
  have j (x) (i : x ∈ V) (z) (l : z ∈ V) (f : x≠z)
      (g : overlap (firstHeight a b c s) (lastHeight a b c s) x z) : R x z := by
    have q := (test_order (off_axis o u i) (off_axis o u l) v _).mp g
    exact over_pole o u d i (y l) f.symm (by rwa [test_symm])
  obtain ⟨f,g,h⟩ := coloring y w j
  refine ⟨f,g,?_⟩
  intro x i z l k eq
  exact lt_of_not_ge fun r => h x i z l k eq
    ((test_order (off_axis o u i) (off_axis o u l) v _).mpr r)

lemma select_color (c : P → ℕ) (g : ∀ p, c p ≤ J) (T : Finset Triple) :
    ∃ i, T.card ≤ (J+1)*(part T (fun t => c t.2.1) i).card := by
  let f (t : Triple) := c t.2.1
  obtain ⟨i,_,h⟩ := (range (J+1)).exists_max_image (fun j => (part T f j).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨i,?_⟩
  have p := part_le (S:=T) (f:=f) (T:=range (J+1))
    (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (g t.2.1))) h
  rwa [card_range] at p

end GreenOrders
end

/- # It suffices to exclude a large group of mutually covered marks -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s : ℝ}
    {theta : P → ℝ} {R : P → P → Prop} {S : Finset P}
variable {F G Ht : P → ℝ} {M : Finset P}

lemma keep_color (o : Planar A k L) (u : Intervals A theta R)
    (d : respects R L.T) (w : cliques R A J) (ab : a≠b) (sg : s≠0) :
    ∃ V ⊆ signed L.T theta a b s, (signed L.T theta a b s).card ≤ (J+1)*V.card ∧
      splitAt (poles V) V a b s := by
  let W := signed L.T theta a b s
  obtain ⟨f,g,h⟩ := signed_coloring o u d w ab s
  obtain ⟨j,q⟩ := select_color f g W
  let V := part W (fun t => f t.2.1) j
  have v : V ⊆ W := filter_subset ..
  have m (p : P) (r : p ∈ poles V) : p ∈ poles W ∧ f p=j := by
    obtain ⟨t,tv,rfl⟩ := mem_image.mp r
    exact ⟨mem_image_of_mem _ (v tv),(mem_filter.mp tv).2⟩
  refine ⟨V,v,q,ab,sg,?_,?_⟩
  · intro p x z y l
    exact h p (m _ x).1 z (m _ y).1 l ((m _ x).2.trans (m _ y).2.symm)
  intro t r
  refine ⟨mem_image_of_mem _ r,?_⟩
  obtain ⟨b,k⟩ := mem_filter.mp (v r)
  obtain ⟨p,i,j,e,f⟩ := mem_filter.mp b
  obtain ⟨ay,al⟩ := seen_from o i
  obtain ⟨by',bl⟩ := seen_from o j
  obtain ⟨x,p,_,l,_⟩ := triples.of_table o Subset.rfl t p
  exact middle_negative (u.regular _ p _ x l) (u.regular _ p _ ay al)
    (u.regular _ p _ by' bl) k e f

/-- Each pivot may cover an arbitrary interval of angular positions.
It suffices to bound the number of marks in any set where each
contains the direction to every other in its assigned interval. -/
theorem clique_capture (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A : Finset P} {T : Finset Triple} {theta : P → ℝ} {R : P → P → Prop},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      Intervals A theta R → respects R T → cliques R A J → richCopy T A.card K := by
  let D := C*extraction k
  have dp : 0<D := Nat.mul_pos cp (extraction_pos kp)
  have f := charge_pos dp
  obtain ⟨K,N,z,l⟩ := anchor_capture k (charge D*(J+1)) kp (by positivity)
  refine ⟨K,N+8*D*k+1,z,?_⟩
  intro A T theta R big cap t den u dir w
  have np : 0<A.card := by omega
  obtain ⟨L,o,g,q⟩ := t.extract cap
  have d : A.card^2 ≤ D*L.T.card :=
    den.trans ((Nat.mul_le_mul_left C q).trans_eq (by unfold D;ring))
  obtain ⟨m,mp,km,v,r⟩ := take_center (n:=A.card) dp kp (by omega)
  obtain ⟨⟨a,b⟩,_,p⟩ := max_pair o theta m np
  obtain ⟨s,h,sg⟩ := bracket_sign o u a b
  have many := anchor_fraction mp r (middle_mass o u km v d) p sg
  have neq : a≠b := by
    obtain ⟨i,x⟩ := dense_nonempty np many
    obtain ⟨_,_,_,p,y⟩ := mem_filter.mp (mem_filter.mp x).1
    exact fun e => (p.trans y).ne (congrArg (angle theta i.2.1) e)
  obtain ⟨V,i,j,bw⟩ := keep_color o u (fun _ q => dir _ (g q)) w neq h
  have sub : V ⊆ T := i.trans (signed_sub.trans g)
  have high : A.card^2 ≤ charge D*(J+1)*V.card := by
    rw [mul_assoc]
    exact many.trans (Nat.mul_le_mul_left _ j)
  exact GreenLabels.rich_mono sub le_rfl (l (by omega) cap (t.sub sub) high bw)

end GreenOrders
end
