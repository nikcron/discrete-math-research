import AnchorPairs

/-! # A private angular interval at each middle mark

At each pivot choose an interval of directions, with the angular cut
allowed to vary from pivot to pivot. Suppose each chosen triple uses
a direction in the interval of its pivot and no two pivots include
their common direction in both intervals. For a fixed line cap and
positive density, one true cubic contains all three marks of a positive
proportion of the chosen records.

See GreenOrders.Intervals, respects, free and private_intervals. Trim
end positions at each pivot and count pairs of anchors bracketing the
remaining records. A shared pair and one of the two possible signs then
give the test from AnchorPairs.
-/

/- # Private angular intervals around individual pivots -/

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

open GreenSweep (horiz)

/-- Each pivot may choose its own cut in the circle of unoriented directions. -/
def base (theta : P → ℝ) (p x : P) := horiz (theta p) x-horiz (theta p) p
def angle (theta : P → ℝ) (p x : P) := (x.2-p.2)/base theta p x

structure Intervals (A : Finset P) (theta : P → ℝ) (R : P → P → Prop) : Prop where
  regular : ∀ p ∈ A, ∀ x ∈ A, x≠p → base theta p x ≠ 0
  convex : ∀ p ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ A, a≠p → b≠p → x≠p →
    R p a → R p b → angle theta p a ≤ angle theta p x →
    angle theta p x ≤ angle theta p b → R p x

def respects (R : P → P → Prop) (T : Finset Triple) := ∀ t ∈ T, R t.2.1 t.1

def free (R : P → P → Prop) (A : Finset P) :=
  ∀ p ∈ A, ∀ q ∈ A, p≠q → R p q → R q p → False

lemma orient_angle (d : base theta p x ≠ 0) (e : base theta p a ≠ 0) :
    orient x p a = base theta p x*base theta p a*(angle theta p x-angle theta p a) := by
  unfold angle
  field_simp
  simp only [orient,wedge,base,horiz,Prod.fst_sub,Prod.snd_sub]
  ring

lemma angle_fiber (h : Intervals A theta R) (cap : Green69.AtMostOnLine k A) (pA : p∈A)
    (u : S ⊆ A) (v : ∀ x ∈ S, x ≠ p) (c : ℝ) : (part S (angle theta p) c).card ≤ k := by
  let w : P := (1-c*theta p,c)
  have f : w≠0 := by
    intro e
    have d : c=0 := congrArg Prod.snd e
    simp [w,d] at e
  apply le_trans _ (parallel_small (capped_of_green cap) p f)
  apply card_le_card
  intro x t
  obtain ⟨m,y⟩ := mem_filter.mp t
  have a : x.2-p.2=c*base theta p x := (div_eq_iff (h.regular _ pA _ (u m) (v x m))).mp y
  refine mem_filter.mpr ⟨u m,?_⟩
  simp only [wedge,w,Prod.fst_sub,Prod.snd_sub,base,horiz] at a ⊢
  linear_combination a

lemma angular_test (d : base theta p x ≠ 0) (e : base theta p a ≠ 0)
    (f : base theta p b ≠ 0) (s : ℝ) :
    test a b s x p =
    (base theta p x)^2*(s*(base theta p a*base theta p b))*
      ((angle theta p x-angle theta p a)*(angle theta p x-angle theta p b)) := by
  rw [test,orient_angle d e,orient_angle d f]
  ring

def sideOK (theta : P → ℝ) (a b : P) (s : ℝ) (p : P) :=
  0<s*(base theta p a*base theta p b)

lemma middle_negative (d : base theta p x ≠ 0) (e : base theta p a ≠ 0)
    (f : base theta p b ≠ 0) (z : sideOK theta a b s p)
    (l : angle theta p a < angle theta p x) (r : angle theta p x < angle theta p b) :
    test a b s x p < 0 := by
  rw [angular_test d e f]
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero d) z)
    (mul_neg_of_pos_of_neg (sub_pos.mpr l) (sub_neg.mpr r))

lemma force_middle (d : base theta p x ≠ 0) (e : base theta p a ≠ 0)
    (f : base theta p b ≠ 0) (z : sideOK theta a b s p)
    (l : angle theta p a < angle theta p b) (t : test a b s x p ≤ 0) :
    angle theta p a ≤ angle theta p x ∧ angle theta p x ≤ angle theta p b := by
  rw [angular_test d e f] at t
  have h := mul_pos (sq_pos_of_ne_zero d) (show 0<s*(base theta p a*base theta p b) from z)
  constructor
  · exact le_of_not_gt fun q => t.not_gt (mul_pos h
      (mul_pos_of_neg_of_neg (sub_neg.mpr q) (sub_neg.mpr (q.trans l))))
  exact le_of_not_gt fun q => t.not_gt (mul_pos h
    (mul_pos (sub_pos.mpr (l.trans q)) (sub_pos.mpr q)))

lemma test_symm (a b p q : P) (s : ℝ) : test a b s p q=test a b s q p := by
  unfold test orient
  rw [wedge_swap (p-a),wedge_swap (p-b)]
  ring

end GreenOrders
end

/- # Removing the two ends of the order at each pivot -/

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

section Bands

variable {I : Type} {V : Finset I} {f : I → ℝ}

def lowerEnd (V : Finset I) (f : I → ℝ) (m : ℕ) :=
  V.filter fun x => (V.filter fun y => f y < f x).card < m

lemma lower_count (b : ∀ t, (part V f t).card ≤ k) (m : ℕ) :
    (lowerEnd V f m).card ≤ m+k := by
  by_cases a : (lowerEnd V f m).Nonempty
  · obtain ⟨x,h,g⟩ := (lowerEnd V f m).exists_max_image f a
    have sub : lowerEnd V f m ⊆ (V.filter fun y => f y < f x) ∪ part V f (f x) := by
      intro y p
      have t := (mem_filter.mp p).1
      rcases (g y p).lt_or_eq with l|l
      · exact mem_union_left _ (mem_filter.mpr ⟨t,l⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨t,l⟩)
    exact ((card_le_card sub).trans (card_union_le ..)).trans
      (Nat.add_le_add (mem_filter.mp h).2.le (b _))
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  exact Nat.zero_le _

def interior (V : Finset I) (f : I → ℝ) (m : ℕ) :=
  V.filter fun x => m ≤ (V.filter fun y => f y < f x).card ∧
    m ≤ (V.filter fun y => f x < f y).card

lemma interior_count (b : ∀ t, (part V f t).card ≤ k) (m : ℕ) :
    V.card ≤ (interior V f m).card + 2*(m+k) := by
  let g (x) := -f x
  have t (r) : (part V g r).card ≤ k := by
    apply le_trans _ (b (-r))
    apply card_le_card
    intro x h
    obtain ⟨q,y⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨q,(neg_eq_iff_eq_neg.mp y)⟩
  have s : V ⊆ interior V f m ∪ (lowerEnd V f m ∪ lowerEnd V g m) := by
    intro x h
    simp only [interior,lowerEnd,g,mem_union,mem_filter,h,neg_lt_neg_iff,true_and]
    omega
  apply ((card_le_card s).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (lower_count b m) (lower_count t m))

end Bands

def atPivot (T : Finset Triple) (p : P) := part T (fun t => t.2.1) p

def directions (theta : P → ℝ) (p : P) (t : Triple) := angle theta p t.1

lemma first_inj (L : Latin) (p : P) :
    Set.InjOn Prod.fst (↑(atPivot L.T p) : Set Triple) := by
  rintro ⟨x,y,z⟩ u ⟨a,b,c⟩ v l
  obtain ⟨q,d⟩ := mem_filter.mp u
  obtain ⟨s,e⟩ := mem_filter.mp v
  change x=a at l
  change y=p at d
  change b=p at e
  subst a y b
  rw [L.xy _ _ _ _ q s]

lemma dir_limited (o : Planar A k L) (u : Intervals A theta R) (pA : p∈A) (t : ℝ) :
    (part (atPivot L.T p) (directions theta p) t).card ≤ k := by
  let V := (atPivot L.T p).image Prod.fst
  have g : V ⊆ A ∧ ∀ x ∈ V, x ≠ p := by
    constructor
    · intro x l
      obtain ⟨i,h,rfl⟩ := mem_image.mp l
      exact (valid_all o (mem_filter.mp h).1).1
    intro x l
    obtain ⟨i,h,rfl⟩ := mem_image.mp l
    obtain ⟨a,s⟩ := mem_filter.mp h
    rw [← s]
    exact (triples.of_table o Subset.rfl i a).2.2.2.1
  apply le_trans _ (angle_fiber u o.cap pA g.1 g.2 t)
  exact card_le_card_of_injOn Prod.fst (fun _ q => mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_filter.mp q).1,(mem_filter.mp q).2⟩)
    (fun _ a _ b => first_inj L p (mem_filter.mp a).1 (mem_filter.mp b).1)

def central (T : Finset Triple) (theta : P → ℝ) (m : ℕ) :=
  T.filter fun t => t ∈ interior (atPivot T t.2.1) (directions theta t.2.1) m

lemma central_count (o : Planar A k L) (u : Intervals A theta R) (m : ℕ) :
    L.T.card ≤ (central L.T theta m).card + A.card*(2*(m+k)) := by
  have a : ∀ t ∈ L.T, t.2.1 ∈ A := fun _ h => (valid_all o h).2.1
  have b : ∀ t ∈ central L.T theta m, t.2.1 ∈ A :=
    fun _ h => a _ (mem_filter.mp h).1
  rw [card_eq_sum_card_fiberwise (s:=L.T) (t:=A) (f:=fun t : Triple => t.2.1) a,
    card_eq_sum_card_fiberwise (s:=central L.T theta m) (t:=A) (f:=fun t : Triple => t.2.1) b,
    ← smul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  apply (interior_count (dir_limited o u h) m).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro t z
  obtain ⟨e,_⟩ := mem_filter.mp z
  obtain ⟨r,l⟩ := mem_filter.mp e
  change t.2.1=p at l
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,by rwa [l]⟩,l⟩

end GreenOrders
end

/- # Choosing an anchor pair for many records at once -/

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

def seen (T : Finset Triple) (p : P) := (atPivot T p).image Prod.fst

def encloses (T : Finset Triple) (theta : P → ℝ) (t : Triple) (w : P × P) :=
  w.1 ∈ seen T t.2.1 ∧ w.2 ∈ seen T t.2.1 ∧
  angle theta t.2.1 w.1 < angle theta t.2.1 t.1 ∧
  angle theta t.2.1 t.1 < angle theta t.2.1 w.2

def brackets (T : Finset Triple) (theta : P → ℝ) (w : P × P) :=
  T.filter fun t => encloses T theta t w

lemma seen_from (o : Planar A k L) (x : a ∈ seen L.T p) : a ∈ A ∧ a ≠ p := by
  obtain ⟨i,h,rfl⟩ := mem_image.mp x
  obtain ⟨u,v⟩ := mem_filter.mp h
  change i.2.1=p at v
  obtain ⟨m,_,_,l,_⟩ := triples.of_table o Subset.rfl i u
  exact ⟨m,v ▸ l⟩

lemma seen_dir (u : respects R T) (x : a ∈ seen T p) : R p a := by
  obtain ⟨i,h,rfl⟩ := mem_image.mp x
  obtain ⟨g,f⟩ := mem_filter.mp h
  change i.2.1=p at f
  exact f ▸ u _ g

lemma anchors_many (o : Planar A k L) (q : t ∈ central L.T theta m) :
    m^2 ≤ ((A ×ˢ A).filter (encloses L.T theta t)).card := by
  let S := atPivot L.T t.2.1
  let g := directions theta t.2.1
  let U := S.filter fun w => g w < g t
  let V := S.filter fun w => g t < g w
  have a : U ⊆ S := filter_subset ..
  have b : V ⊆ S := filter_subset ..
  have i : (U.image Prod.fst).card=U.card :=
    card_image_of_injOn (fun _ x _ y => first_inj L _ (a x) (a y))
  have j : (V.image Prod.fst).card=V.card :=
    card_image_of_injOn (fun _ x _ y => first_inj L _ (b x) (b y))
  have u : (U.image Prod.fst ×ˢ V.image Prod.fst) ⊆ (A ×ˢ A).filter (encloses L.T theta t) := by
    intro w h
    obtain ⟨p,z⟩ := mem_product.mp h
    have l := image_mono Prod.fst a p
    have r := image_mono Prod.fst b z
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(seen_from o l).1,(seen_from o r).1⟩,l,r,?_,?_⟩
    · obtain ⟨s,e,f⟩ := mem_image.mp p
      rw [← f]
      exact (mem_filter.mp e).2
    obtain ⟨s,e,f⟩ := mem_image.mp z
    rw [← f]
    exact (mem_filter.mp e).2
  obtain ⟨v,x,y⟩ := mem_filter.mp (mem_filter.mp q).2
  apply le_trans _ (card_le_card u)
  rw [card_product,i,j,sq]
  exact Nat.mul_le_mul x y

lemma max_pair (o : Planar A k L) (theta : P → ℝ) (m : ℕ) (ap : 0<A.card) :
    ∃ w ∈ A ×ˢ A, (central L.T theta m).card*m^2 ≤
      A.card^2*(brackets L.T theta w).card := by
  let H := A ×ˢ A
  let Q := central L.T theta m
  have s : Q ⊆ L.T := filter_subset ..
  have z : Q.card*m^2 ≤ ∑ t ∈ Q, (H.filter (encloses L.T theta t)).card := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ t => anchors_many o t
  have l : (∑ t ∈ Q, (H.filter (encloses L.T theta t)).card)=
      ∑ w ∈ H, (Q.filter fun t => encloses L.T theta t w).card := by
    simp only [card_filter]
    exact sum_comm
  have g : H.Nonempty := (card_pos.mp ap).product (card_pos.mp ap)
  obtain ⟨w,e,f⟩ := H.exists_max_image (fun w => (brackets L.T theta w).card) g
  refine ⟨w,e,?_⟩
  apply (z.trans_eq l).trans
  rw [sq,← card_product]
  exact sum_le_card_nsmul _ _ _ (fun b h => (card_le_card (filter_subset_filter _ s)).trans (f b h))

end GreenOrders
end

/- # Projective intervals of opposite sign cannot meet on a secant -/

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

def signed (T : Finset Triple) (theta : P → ℝ) (a b : P) (s : ℝ) :=
  (brackets T theta (a,b)).filter fun t => sideOK theta a b s t.2.1

def poles (T : Finset Triple) := T.image fun t => t.2.1

lemma signed_sub : signed T theta a b s ⊆ T := (filter_subset ..).trans (filter_subset ..)

lemma bracket_sign (o : Planar A k L) (u : Intervals A theta R)
    (a b : P) : ∃ s : ℝ, s≠0 ∧
    (brackets L.T theta (a,b)).card ≤ 2*(signed L.T theta a b s).card := by
  let V := brackets L.T theta (a,b)
  have f : V ⊆ signed L.T theta a b 1 ∪ signed L.T theta a b (-1) := by
    intro w e
    obtain ⟨r,h,g,_⟩ := mem_filter.mp e
    obtain ⟨ay,al⟩ := seen_from o h
    obtain ⟨by',bl⟩ := seen_from o g
    have d := (valid_all o r).2.1
    have p := mul_ne_zero (u.regular _ d _ ay al) (u.regular _ d _ by' bl)
    rcases lt_or_gt_of_ne p with q|q
    · exact mem_union_right _ (mem_filter.mpr ⟨e,by simpa [sideOK] using q⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨e,by simpa [sideOK] using q⟩)
  have g := (card_le_card f).trans (card_union_le ..)
  rcases le_total (signed L.T theta a b 1).card (signed L.T theta a b (-1)).card with l|l
  · exact ⟨-1,by norm_num,g.trans (by omega)⟩
  exact ⟨1,by norm_num,g.trans (by omega)⟩

lemma pole_mem (o : Planar A k L) (h : p ∈ poles (signed L.T theta a b s)) : p ∈ A := by
  obtain ⟨i,t,rfl⟩ := mem_image.mp h
  exact (valid_all o (signed_sub t)).2.1

lemma over_pole (o : Planar A k L) (u : Intervals A theta R) (d : respects R L.T)
    (h : p ∈ poles (signed L.T theta a b s)) (e : x∈A) (l : x≠p)
    (g : test a b s x p ≤ 0) : R p x := by
  have pA := pole_mem o h
  obtain ⟨t,z,rfl⟩ := mem_image.mp h
  obtain ⟨y,k⟩ := mem_filter.mp z
  obtain ⟨_,i,j,m,n⟩ := mem_filter.mp y
  obtain ⟨ay,al⟩ := seen_from o i
  obtain ⟨by',bl⟩ := seen_from o j
  obtain ⟨q,r⟩ := force_middle (u.regular _ pA _ e l)
    (u.regular _ pA _ ay al) (u.regular _ pA _ by' bl) k (m.trans n) g
  exact u.convex _ pA _ ay _ by' _ e al bl l (seen_dir d i) (seen_dir d j) q r

lemma split_poles (o : Planar A k L) (u : Intervals A theta R) (d : respects R L.T)
    (w : free R A) (ab : a≠b) (sg : s≠0) :
    splitAt (poles (signed L.T theta a b s)) (signed L.T theta a b s) a b s := by
  refine ⟨ab,sg,?_,?_⟩
  · intro p g q h l
    have x := pole_mem o g
    have y := pole_mem o h
    by_contra! e
    exact w _ x _ y l
      (over_pole o u d g y l.symm (by rwa [test_symm])) (over_pole o u d h x l e)
  intro t r
  refine ⟨mem_image_of_mem _ r,?_⟩
  obtain ⟨b,k⟩ := mem_filter.mp r
  obtain ⟨f,i,j,m,n⟩ := mem_filter.mp b
  obtain ⟨ay,al⟩ := seen_from o i
  obtain ⟨by',bl⟩ := seen_from o j
  obtain ⟨x,p,_,l,_⟩ := triples.of_table o Subset.rfl t f
  exact middle_negative (u.regular _ p _ x l) (u.regular _ p _ ay al)
    (u.regular _ p _ by' bl) k m n

end GreenOrders
end

/- # Private angular intervals need only avoid reciprocal pairs -/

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

def charge (D : ℕ) := 4*D*(16*D)^2

lemma charge_pos (dp : 0<D) : 0<charge D := by unfold charge;positivity

lemma take_center (dp : 0<D) (kp : 0<k) (big : 8*D*k ≤ n) :
    ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ 8*D*m ≤ n ∧ n ≤ 16*D*m := by
  let m := n/(8*D)
  have f : 0<8*D := by positivity
  have a : k ≤ m := (Nat.le_div_iff_mul_le f).mpr (by rwa [mul_comm])
  have t := kp.trans_le a
  refine ⟨m,t,a,Nat.mul_div_le ..,?_⟩
  have q : 8*D*m+n%(8*D)=n := Nat.div_add_mod _ _
  have g := Nat.mod_lt n f
  have u := Nat.le_mul_of_pos_right (8*D) t
  linarith only [q,g,u]

lemma middle_mass (o : Planar A k L) (u : Intervals A theta R)
    (l : k ≤ m) (t : 8*D*m ≤ A.card) (e : A.card^2 ≤ D*L.T.card) :
    A.card^2 ≤ 2*D*(central L.T theta m).card := by
  have q := central_count o u m
  linarith only [e,Nat.mul_le_mul_right A.card t,Nat.mul_le_mul_left (2*D) q,
    Nat.mul_le_mul_left (4*D*A.card) l]

lemma anchor_fraction {x y z : ℕ} (p : 0 < m) (upper : n ≤ 16*D*m)
    (d : n^2 ≤ 2*D*x) (f : x*m^2 ≤ n^2*y) (q : y ≤ 2*z) :
    n^2 ≤ charge D*z := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p 2)
  calc
    _ ≤ 2*D*(x*m^2) := (Nat.mul_le_mul_right _ d).trans_eq (by ring)
    _ ≤ 2*D*((16*D*m)^2*(2*z)) := Nat.mul_le_mul_left _
      (f.trans (Nat.mul_le_mul (Nat.pow_le_pow_left upper 2) q))
    _ = _ := by unfold charge;ring

theorem private_intervals (k C : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A : Finset P} {T : Finset Triple} {theta : P → ℝ} {R : P → P → Prop},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      Intervals A theta R → respects R T → free R A → richCopy T A.card K := by
  let D := C*extraction k
  have dp : 0<D := Nat.mul_pos cp (extraction_pos kp)
  obtain ⟨K,N,z,l⟩ := anchor_capture k (charge D) kp (charge_pos dp)
  refine ⟨K,N+8*D*k+1,z,?_⟩
  intro A T theta R big cap t den u dir w
  have np : 0<A.card := by omega
  obtain ⟨L,o,g,q⟩ := t.extract cap
  have d : A.card^2 ≤ D*L.T.card :=
    den.trans ((Nat.mul_le_mul_left C q).trans_eq (by unfold D;ring))
  obtain ⟨m,mp,km,v,r⟩ := take_center (n:=A.card) dp kp (by omega)
  obtain ⟨⟨a,b⟩,_,f⟩ := max_pair o theta m np
  obtain ⟨s,h,sg⟩ := bracket_sign o u a b
  have many := anchor_fraction mp r (middle_mass o u km v d) f sg
  have neq : a≠b := by
    obtain ⟨i,x⟩ := dense_nonempty np many
    obtain ⟨_,_,_,p,y⟩ := mem_filter.mp (mem_filter.mp x).1
    exact fun e => (p.trans y).ne (congrArg (angle theta i.2.1) e)
  have p := split_poles o u (fun _ q => dir _ (g q)) w neq h
  have s' : signed L.T theta a b s ⊆ T := signed_sub.trans g
  exact GreenLabels.rich_mono s' le_rfl (l (by omega) cap (t.sub s') many p)

end GreenOrders
end
