import OnePivot

/-! # Green 69 as a four-cycle problem for a bounded set of pivots

Extension to OnePivot.lean, which extends Returns.lean and Layers.lean.
All prerequisites from CongressionalInsights and other sources are
included and credited there. In the two equivalences below the combinatorial
side is a remaining open statement.
-/

/- # A fourth moment for the graph of any palette of pivots -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenRect

open GreenBlocks GreenFreeze


variable {A B W : Finset P} {k C : ℕ} {L : Latin} {T U : Finset Triple}

def twins {I J : Type} [DecidableEq I] [DecidableEq J] (S : Finset I) (f : I → J) :=
  (S ×ˢ S).filter fun z => f z.1=f z.2

lemma count_twins {I J : Type} [DecidableEq I] [DecidableEq J] {S : Finset I} {V : Finset J}
    (f : I → J) (m : ∀ i ∈ S, f i ∈ V) :
    S.card^2 ≤ V.card*(twins S f).card := by
  let D (j : J) := part S f j ×ˢ part S f j
  have p : (bundle V D).card ≤ (twins S f).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨a,b⟩ := mem_product.mp (mem_bundle.mp hz).2
      obtain ⟨u,i⟩ := mem_filter.mp a
      obtain ⟨v,j⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨mem_product.mpr ⟨u,v⟩,i.trans j.symm⟩
    intro z hz w hw e
    have a : f z.2.1=z.1 := (mem_filter.mp (mem_product.mp (mem_bundle.mp hz).2).1).2
    have b : f w.2.1=w.1 := (mem_filter.mp (mem_product.mp (mem_bundle.mp hw).2).1).2
    exact Prod.ext (a.symm.trans ((congrArg (fun q => f q.1) e).trans b)) e
  have eq : S.card=∑ i ∈ V, (part S f i).card := card_eq_sum_card_fiberwise m
  have cs := sum_mul_sq_le_sq_mul_sq V (fun _ => 1) (fun i => (part S f i).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,← eq] at cs
  rw [bundle_size] at p
  simp only [D,card_product,← sq] at p
  exact cs.trans (Nat.mul_le_mul_left _ p)

def hit (T : Finset Triple) (x z : P) := ∃ t ∈ T, t.1=x ∧ t.2.2=z

def opposite (T : Finset Triple) (t : Triple) :=
  T.filter fun u => hit T t.1 u.2.2 ∧ hit T u.1 t.2.2

/-- Ordered four-cycles, allowing vertex coincidences. -/
def rectangles (T : Finset Triple) := bundle T (opposite T)

lemma rect_mem {t u : Triple} :
    (t,u) ∈ rectangles T ↔ t ∈ T ∧ u ∈ T ∧ hit T t.1 u.2.2 ∧ hit T u.1 t.2.2 := by
  rw [rectangles,mem_bundle]
  exact and_congr_right' mem_filter

lemma rect_flip {t u : Triple} (a : (t,u) ∈ rectangles T) : (u,t) ∈ rectangles T := by
  obtain ⟨p,q,r,s⟩ := rect_mem.mp a
  exact rect_mem.mpr ⟨q,p,s,r⟩

lemma rect_sub (s : U ⊆ T) : rectangles U ⊆ rectangles T := by
  rintro ⟨t,u⟩ h
  obtain ⟨p,q,⟨v,a,b⟩,⟨w,c,d⟩⟩ := rect_mem.mp h
  exact rect_mem.mpr ⟨s p,s q,⟨v,s a,b⟩,⟨w,s c,d⟩⟩

def tipsRight (r : Triple × Triple) : P × P := (r.1.2.2,r.2.2.2)

lemma twins_pay (s : T ⊆ L.T) :
    (twins (twins T Prod.fst) tipsRight).card ≤ (rectangles T).card := by
  apply card_le_card_of_injOn (fun e => (e.1.1,e.2.2))
  · rintro ⟨⟨t,v⟩,⟨w,u⟩⟩ h
    obtain ⟨p,eq⟩ := mem_filter.mp h
    obtain ⟨a,c⟩ := mem_product.mp p
    obtain ⟨d,x⟩ := mem_filter.mp a
    obtain ⟨f,y⟩ := mem_filter.mp c
    obtain ⟨ht,hv⟩ := mem_product.mp d
    obtain ⟨hw,hu⟩ := mem_product.mp f
    obtain ⟨b,g⟩ := Prod.mk.inj eq
    exact rect_mem.mpr ⟨ht,hu,⟨v,hv,x.symm,g⟩,⟨w,hw,y,b.symm⟩⟩
  have fill {e : (Triple × Triple) × Triple × Triple}
      (h : e ∈ twins (twins T Prod.fst) tipsRight) :
      e.1.2 ∈ T ∧ e.2.1 ∈ T ∧ e.1.2.1=e.1.1.1 ∧ e.1.2.2.2=e.2.2.2.2 ∧
        e.2.1.1=e.2.2.1 ∧ e.2.1.2.2=e.1.1.2.2 := by
    obtain ⟨p,eq⟩ := mem_filter.mp h
    obtain ⟨a,c⟩ := mem_product.mp p
    obtain ⟨d,x⟩ := mem_filter.mp a
    obtain ⟨f,y⟩ := mem_filter.mp c
    obtain ⟨b,g⟩ := Prod.mk.inj eq
    exact ⟨(mem_product.mp d).2,(mem_product.mp f).1,x.symm,g,y,b.symm⟩
  intro e he g hg eq
  obtain ⟨d,f,x,y,z,w⟩ := fill he
  obtain ⟨j,l,a,b,c,r⟩ := fill hg
  obtain ⟨p,q⟩ := Prod.mk.inj eq
  exact Prod.ext (Prod.ext p (xz_inj s d j (x.trans ((congrArg Prod.fst p).trans a.symm))
    (y.trans ((congrArg (fun t : Triple => t.2.2) q).trans b.symm))))
    (Prod.ext (xz_inj s f l (z.trans ((congrArg Prod.fst q).trans c.symm))
      (w.trans ((congrArg (fun t : Triple => t.2.2) p).trans r.symm))) q)

lemma local_lower (s : T ⊆ L.T) (sup : supported T W) :
    T.card^4 ≤ W.card^4*(rectangles T).card := by
  have c := count_twins (S:=T) (V:=W) Prod.fst (fun _ h => (sup _ h).1)
  have f := count_twins (S:=twins T Prod.fst) (V:=W ×ˢ W) tipsRight
    (fun _ h => mem_product.mpr ⟨(sup _ (mem_product.mp (mem_filter.mp h).1).1).2.2,
      (sup _ (mem_product.mp (mem_filter.mp h).1).2).2.2⟩)
  rw [card_product,← sq] at f
  apply le_trans (show T.card^4 ≤ (T.card^2)^2 from le_of_eq (by ring))
  apply (Nat.pow_le_pow_left c 2).trans
  rw [mul_pow,show W.card^4=(W.card^2)^2 by ring,sq (W.card^2),mul_assoc]
  exact Nat.mul_le_mul_left _ (f.trans (Nat.mul_le_mul_left _ (twins_pay s)))



end GreenRect
end

/- # An upper bound for the sum of local fourth moments -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenRect

open GreenBlocks GreenFreeze


variable {A B W : Finset P} {k C a n m D : ℕ} {L : Latin} {T U : Finset Triple}

lemma sum_four {ι : Type} (S : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ S, f i)^4 ≤ S.card^3 * ∑ i ∈ S,(f i)^4 := by
  have a := sum_mul_sq_le_sq_mul_sq S (fun _ => 1) f
  have b := sum_mul_sq_le_sq_mul_sq S (fun _ => 1) (fun i => (f i)^2)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,← pow_mul,
      show 2*2=4 by decide] at a b
  rw [show 4=2*2 by decide,pow_mul (∑ i ∈ S, f i)]
  apply (Nat.pow_le_pow_left a 2).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ b).trans (le_of_eq (by ring))


lemma pay_rectangles (H : Finset ℕ) (T : Finset Triple) (f : Triple → ℕ) :
    (∑ i ∈ H, (rectangles (part T f i)).card) ≤ (rectangles T).card := by
  rw [← bundle_size]
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    exact rect_sub (filter_subset ..) (mem_bundle.mp hz).2
  intro u hu v hv e
  have p : f u.2.1=u.1 := (mem_filter.mp (mem_bundle.mp (mem_bundle.mp hu).2).1).2
  have q : f v.2.1=v.1 := (mem_filter.mp (mem_bundle.mp (mem_bundle.mp hv).2).1).2
  exact Prod.ext (p.symm.trans ((congrArg (fun w : Triple × Triple => f w.1) e).trans q)) e

lemma by_windows (s : T ⊆ L.T) {H : Finset ℕ} (f : Triple → ℕ)
    (keys : ∀ t ∈ T, f t ∈ H) (few : m*H.card ≤ 2*n)
    (cover : ∀ i ∈ H, ∃ W : Finset P, W.card ≤ a*m ∧ supported (part T f i) W)
    (dense : m*n ≤ D*T.card) (mp : 0 < m) (np : 0 < n) :
    n*m^3 ≤ (8*D^4*a^4)*(rectangles T).card := by
  have cap (i : ℕ) (hi : i ∈ H) :
      (part T f i).card^4 ≤ (a*m)^4*(rectangles (part T f i)).card := by
    obtain ⟨W,sz,h⟩ := cover i hi
    exact (local_lower ((filter_subset ..).trans s) h).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sz _))
  have e : T.card = ∑ i ∈ H, (part T f i).card :=
    card_eq_sum_card_fiberwise (s:=T) (t:=H) (f:=f) keys
  have p : T.card^4 ≤ H.card^3*((a*m)^4*(rectangles T).card) := by
    rw [e]
    apply (sum_four H (fun i => (part T f i).card)).trans
    apply Nat.mul_le_mul_left
    apply (sum_le_sum cap).trans
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (pay_rectangles H T f)
  have f1 : (m*n)^4 ≤ D^4*(H.card^3*((a*m)^4*(rectangles T).card)) := by
    apply (Nat.pow_le_pow_left dense 4).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ p
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^3*m^4 by positivity)
  calc
    _ = m^3*(m*n)^4 := by ring
    _ ≤ m^3*(D^4*(H.card^3*((a*m)^4*(rectangles T).card))) := Nat.mul_le_mul_left _ f1
    _ = (m*H.card)^3*(D^4*((a*m)^4*(rectangles T).card)) := by ring
    _ ≤ (2*n)^3*(D^4*((a*m)^4*(rectangles T).card)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left few _)
    _ = _ := by ring



end GreenRect
end

/- # Common supports for all edges opposite a given edge -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenRect

open GreenBlocks GreenFreeze


variable {A B W : Finset P} {k C a n m D : ℕ} {L : Latin} {T U : Finset Triple}

def palette (T : Finset Triple) (B : Finset P) := T.filter fun t => t.2.1 ∈ B

def leftStar (T : Finset Triple) (x : P) := T.filter fun t => t.1=x
def rightStar (T : Finset Triple) (z : P) := T.filter fun t => t.2.2=z

lemma left_bound (s : T ⊆ L.T) (p : ∀ t ∈ T, t.2.1 ∈ B) (x : P) :
    (leftStar T x).card ≤ B.card := by
  apply card_le_card_of_injOn (fun t : Triple => t.2.1) (fun _ h => p _ (mem_filter.mp h).1)
  intro t ht u hu e
  obtain ⟨a,y⟩ := mem_filter.mp ht
  obtain ⟨b,z⟩ := mem_filter.mp hu
  have t' : (t.1,t.2.1,t.2.2) ∈ L.T := s a
  change t.2.1=u.2.1 at e
  rw [y.trans z.symm,e] at t'
  exact Prod.ext (y.trans z.symm) (Prod.ext e (L.xy _ _ _ _ t' (s b)))

lemma right_bound (s : T ⊆ L.T) (p : ∀ t ∈ T, t.2.1 ∈ B) (z : P) :
    (rightStar T z).card ≤ B.card := by
  apply card_le_card_of_injOn (fun t : Triple => t.2.1) (fun _ h => p _ (mem_filter.mp h).1)
  intro t ht u hu e
  obtain ⟨a,y⟩ := mem_filter.mp ht
  obtain ⟨b,x⟩ := mem_filter.mp hu
  have t' : (t.1,t.2.1,t.2.2) ∈ L.T := s a
  change t.2.1=u.2.1 at e
  rw [y.trans x.symm,e] at t'
  exact Prod.ext (L.yz _ _ _ _ t' (s b)) (Prod.ext e (y.trans x.symm))

lemma size_le (o : Planar A k L) (s : T ⊆ L.T) (p : ∀ t ∈ T, t.2.1 ∈ B) :
    T.card ≤ A.card*B.card :=
  part_le (f:=Prod.fst) (fun _ h => (valid_all o (s h)).1) (fun x _ => left_bound s p x)

lemma touched_le (s : T ⊆ L.T) (p : ∀ t ∈ T, t.2.1 ∈ B)
    (u : U ⊆ T) (ends : ∀ t ∈ U, t.1 ∈ W ∨ t.2.2 ∈ W) :
    U.card ≤ 2*W.card*B.card := by
  have v : ∀ t ∈ U, t.2.1 ∈ B := fun _ h => p _ (u h)
  let X := U.filter fun t => t.1 ∈ W
  let Z := U.filter fun t => t.2.2 ∈ W
  have cov : U ⊆ X ∪ Z := by
    intro t ht
    have e := ends t ht
    simp only [X,Z,mem_union,mem_filter]
    tauto
  have x : X.card ≤ W.card*B.card :=
    part_le (f:=Prod.fst) (fun _ h => (mem_filter.mp h).2)
      (fun a _ => left_bound (L:=L) ((filter_subset ..).trans (u.trans s))
        (fun _ h => v _ (mem_filter.mp h).1) a)
  have z : Z.card ≤ W.card*B.card :=
    part_le (f:=fun t : Triple => t.2.2) (fun _ h => (mem_filter.mp h).2)
      (fun a _ => right_bound (L:=L) ((filter_subset ..).trans (u.trans s))
        (fun _ h => v _ (mem_filter.mp h).1) a)
  apply (card_le_card cov).trans
  exact (card_union_le ..).trans ((Nat.add_le_add x z).trans (le_of_eq (by ring)))

def xNeighbors (T : Finset Triple) (z : P) := (rightStar T z).image Prod.fst
def zNeighbors (T : Finset Triple) (x : P) := (leftStar T x).image fun t => t.2.2

lemma opposite_ends (T : Finset Triple) (t : Triple) {u : Triple} (h : u ∈ opposite T t) :
    u.1 ∈ xNeighbors T t.2.2 ∧ u.2.2 ∈ zNeighbors T t.1 := by
  obtain ⟨_,⟨a,h,x,z⟩,⟨b,g,y,w⟩⟩ := mem_filter.mp h
  exact ⟨mem_image.mpr ⟨b,mem_filter.mpr ⟨g,w⟩,y⟩,
    mem_image.mpr ⟨a,mem_filter.mpr ⟨h,x⟩,z⟩⟩

lemma opposite_bound (s : T ⊆ L.T) (p : ∀ t ∈ T, t.2.1 ∈ B) (t : Triple) :
    (opposite T t).card ≤ B.card^2 := by
  rw [sq]
  have a : (xNeighbors T t.2.2).card ≤ B.card := card_image_le.trans (right_bound s p _)
  have b : (zNeighbors T t.1).card ≤ B.card := card_image_le.trans (left_bound s p _)
  apply le_trans _ (Nat.mul_le_mul a b)
  rw [← card_product]
  apply card_le_card_of_injOn tipsOf _ (tips_inj ((filter_subset ..).trans s))
  intro u hu
  exact mem_product.mpr (opposite_ends T t hu)

lemma opposite_cover (o : Planar A k L) (s : T ⊆ L.T)
    (p : ∀ t ∈ T, t.2.1 ∈ B) (bs : B ⊆ A) (t : Triple) :
    ∃ W ⊆ A, W.card ≤ 3*B.card ∧ supported (opposite T t) W := by
  let X := xNeighbors T t.2.2
  let Z := zNeighbors T t.1
  have x : X ⊆ A := image_subset_iff.mpr (fun _ h => (valid_all o (s (mem_filter.mp h).1)).1)
  have z : Z ⊆ A := image_subset_iff.mpr (fun _ h => (valid_all o (s (mem_filter.mp h).1)).2.2)
  have a : X.card ≤ B.card := card_image_le.trans (right_bound s p _)
  have b : Z.card ≤ B.card := card_image_le.trans (left_bound s p _)
  refine ⟨B ∪ (X ∪ Z),union_subset bs (union_subset x z),?_,?_⟩
  · have e := (card_union_le B (X ∪ Z)).trans (Nat.add_le_add_left (card_union_le X Z) _)
    omega
  intro u hu
  obtain ⟨c,d⟩ := opposite_ends T t hu
  exact ⟨mem_union_right _ (mem_union_left _ c),mem_union_left _ (p _ (mem_filter.mp hu).1),
    mem_union_right _ (mem_union_right _ d)⟩


end GreenRect
end

/- # Outside the exceptional curve the normalized fourth moment is small -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenRect

open GreenBlocks GreenFreeze


variable {A B W : Finset P} {k C a n m D : ℕ} {L : Latin} {T U : Finset Triple}

def cleanOpp (T : Finset Triple) (F : Curve) (t : Triple) :=
  (opposite T t).filter fun u => value F u.1 ≠ 0 ∧ value F u.2.2 ≠ 0

lemma split_cost (T : Finset Triple) (F : Curve) :
    (rectangles T).card ≤ (bundle T (cleanOpp T F)).card+
      (bundle (tipsOn T F) (opposite T)).card := by
  let V := bundle T (cleanOpp T F)
  let W := bundle (tipsOn T F) (opposite T)
  have cov : rectangles T ⊆ V ∪ W.image Prod.swap := by
    rintro ⟨t,u⟩ h
    obtain ⟨a,b,c⟩ := rect_mem.mp h
    by_cases v : value F u.1=0 ∨ value F u.2.2=0
    · exact mem_union_right _ (mem_image.mpr ⟨(u,t),mem_bundle.mpr
        ⟨mem_filter.mpr ⟨b,v⟩,(mem_bundle.mp (rect_flip h)).2⟩,rfl⟩)
    exact mem_union_left _ (mem_bundle.mpr
      ⟨a,mem_filter.mpr ⟨(mem_bundle.mp h).2,not_or.mp v⟩⟩)
  exact (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

def zerosIn (A : Finset P) (F : Curve) := A.filter fun x => value F x=0

lemma dirty_cost (o : Planar A k L) (s : T ⊆ L.T)
    (p : ∀ t ∈ T, t.2.1 ∈ B) (size : B.card ≤ m) (F : Curve) :
    (bundle (tipsOn T F) (opposite T)).card ≤ 2*(zerosIn A F).card*m^3 := by
  have large : (tipsOn T F).card ≤ 2*(zerosIn A F).card*B.card := by
    apply touched_le s p (filter_subset ..)
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨x,_,z⟩ := valid_all o (s a)
    exact b.imp (fun g => mem_filter.mpr ⟨x,g⟩) (fun g => mem_filter.mpr ⟨z,g⟩)
  rw [bundle_size]
  apply le_trans (show (∑ t ∈ tipsOn T F, (opposite T t).card) ≤
    (tipsOn T F).card*B.card^2 from sum_le_card_nsmul _ _ _ (fun t _ => opposite_bound s p t))
  apply (Nat.mul_le_mul_right _ large).trans
  rw [mul_assoc (2*_)]
  exact Nat.mul_le_mul_left _ (by rw [← pow_succ']; exact Nat.pow_le_pow_left size 3)


lemma clean_cost (o : Planar A k L) (s : T ⊆ L.T)
    (p : ∀ t ∈ T, t.2.1 ∈ B) (bs : B ⊆ A) (size : B.card ≤ m)
    {F : Curve} (test : testOn A L B (3*m) (18*C) F) :
    2*C*(bundle T (cleanOpp T F)).card ≤ A.card*m^3 := by
  have bound (t : Triple) : 2*C*(cleanOpp T F t).card ≤ m^2 := by
    obtain ⟨W,ws,nw,h⟩ := opposite_cover o s p bs t
    have e : cleanOpp T F t ⊆ opposite T t := filter_subset ..
    have f : cleanOpp T F t ⊆ T := e.trans (filter_subset ..)
    have z := test (f.trans s) ws (nw.trans (Nat.mul_le_mul_left _ size))
      (fun _ ht => h _ (e ht)) (fun _ ht => p _ (f ht)) (fun _ ht => (mem_filter.mp ht).2)
    linarith only [z]
  rw [bundle_size,mul_sum]
  apply le_trans (show (∑ t ∈ T, 2*C*(cleanOpp T F t).card) ≤
    T.card*m^2 from sum_le_card_nsmul _ _ _ (fun t _ => bound t))
  exact (Nat.mul_le_mul_right _ ((size_le o s p).trans (Nat.mul_le_mul_left _ size))).trans
    (le_of_eq (by ring))

theorem rect_curve (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ d : ℕ, ∀ {A B : Finset P} {L : Latin} {T : Finset Triple},
      Planar A k L → T ⊆ L.T → (∀ t ∈ T, t.2.1 ∈ B) → B ⊆ A → B.card ≤ m →
      A.card*m^3 ≤ C*(rectangles T).card →
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧ A.card ≤ 4*C*(zerosIn A F).card := by
  obtain ⟨N,h⟩ := local_barrier k (18*C) hk (by positivity)
  refine ⟨N+1,?_⟩
  intro m big
  obtain ⟨d,q⟩ := h (3*m) (by omega)
  refine ⟨d,?_⟩
  intro A B L T o s p bs size mass
  obtain ⟨F,nf,df,t⟩ := q B (by omega)
  have f : testOn A L B (3*m) (18*C) F := fun a b c e g v => t o a b c e g v
  have a := clean_cost o s p bs size f
  have b := dirty_cost o s p size F
  refine ⟨F,nf,df,Nat.le_of_mul_le_mul_right ?_ (pow_pos (show 0 < m by omega) 3)⟩
  linarith only [mass,a,Nat.mul_le_mul_left (2*C) b,Nat.mul_le_mul_left (2*C) (split_cost T F)]



end GreenRect
end

/- # Finding a pivot palette from a set with bounded crossing number -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenRect

open GreenBlocks GreenFreeze


variable {A M X : Finset P} {k C J m : ℕ} {L : Latin} {T : Finset Triple}

/-- A union of at most m matchings, selected by pivot. -/
def plentiful (T : Finset Triple) (A : Finset P) (m E : ℕ) :=
  ∃ B ⊆ A, B.card ≤ m ∧ A.card*m^3 ≤ E*(rectangles (palette T B)).card

def anyRole (T : Finset Triple) (A : Finset P) (m E : ℕ) :=
  plentiful T A m E ∨ plentiful (spin T) A m E ∨ plentiful (spin (spin T)) A m E

def rectCost (k C J : ℕ) := 8*(2*C*J)^4*(boxSize k (stride C J))^4

lemma good_palette (o : Planar A k L) (sub : T ⊆ L.T)
    (piv : ∀ t ∈ T, t.2.1 ∈ M) (ms : M ⊆ A)
    (dense : A.card^2 ≤ C*T.card) (h : bounded_crossings A M J) (mp : 0 < m) (ml : m ≤ A.card) :
    plentiful L.T A m (rectCost k C J) := by
  obtain ⟨U,u⟩ := h m mp ml
  obtain ⟨j,hj,many⟩ := focus sub piv ms (mp.trans_le ml) dense u
  obtain ⟨b,hb,eq⟩ := mem_image.mp hj
  let B := part M U.group j
  let V := short M U T (stride C J) j
  have sm : B.card ≤ m := (card_le_card (filter_subset_filter _ ms)).trans (U.bound j)
  have st : V ⊆ palette L.T B := by
    intro t ht
    obtain ⟨a,e⟩ := mem_filter.mp (mem_filter.mp ht).1
    exact mem_filter.mpr ⟨sub a,mem_filter.mpr ⟨piv _ a,e⟩⟩
  let H := range (A.card/m+1)
  have few : m*H.card ≤ 2*A.card := by
    unfold H
    rw [card_range,mul_add,mul_one]
    have z := Nat.mul_div_le A.card m
    omega
  have cov (i : ℕ) (_hi : i ∈ H) : ∃ W : Finset P, W.card ≤ boxSize k (stride C J)*m ∧
      supported (part V (index A b m) i) W := by
    obtain ⟨W,_,s,g⟩ := support_window o sub piv ms mp (b:=b) (j:=j) (U:=U)
      (mem_filter.mpr ⟨hb,eq⟩) (q:=stride C J) Subset.rfl i
    exact ⟨W,s,g⟩
  refine ⟨B,(filter_subset ..).trans ms,sm,?_⟩
  have d := by_windows (L:=L) (st.trans (filter_subset ..)) (index A b m)
    (fun _ _ => index_bound ..) few cov many mp (mp.trans_le ml)
  exact d.trans (Nat.mul_le_mul_left _ (card_le_card (rect_sub st)))

lemma covered (T : Finset Triple) (M : Finset P) :
    (incident T M).card ≤ (palette T M).card+(palette (spin T) M).card+
      (palette (spin (spin T)) M).card := by
  let X := T.filter fun t => t.1 ∈ M
  let Z := T.filter fun t => t.2.2 ∈ M
  have c : incident T M ⊆ (palette T M ∪ Z) ∪ X := by
    intro t ht
    simp only [incident,palette,Z,X,mem_filter,mem_union] at ht ⊢
    tauto
  have a : spin Z ⊆ palette (spin T) M := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have b : spin (spin X) ⊆ palette (spin (spin T)) M := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mp hu).1),
      (mem_filter.mp hu).2⟩
  have e := card_le_card a
  have f := card_le_card b
  rw [spin_card] at e
  rw [spin_card,spin_card] at f
  exact (card_le_card c).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left e _)) f))

lemma in_core (o : Planar A k L) (r : core A L.T C) (xs : X ⊆ A)
    (large : A.card ≤ J*X.card) (cross : bounded_crossings A X J)
    (mp : 0 < m) (ml : m ≤ A.card) :
    anyRole L.T A m (rectCost k (3*(J*C)) J) := by
  have d : A.card^2 ≤ (J*C)*(incident L.T X).card := by
    rw [sq,mul_assoc]
    apply (Nat.mul_le_mul_left _ large).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (r _ xs)
  have pick {M : Latin} (p : Planar A k M)
      (h : A.card^2 ≤ (3*(J*C))*(palette M.T X).card) :
      plentiful M.T A m (rectCost k (3*(J*C)) J) :=
    good_palette p (filter_subset ..) (fun _ ht => (mem_filter.mp ht).2) xs h cross mp ml
  by_contra! e
  have a := lt_of_not_ge (mt (pick o) (fun h => e (.inl h)))
  have b := lt_of_not_ge (mt (pick (next_planar o)) (fun h => e (.inr (.inl h))))
  have g := lt_of_not_ge (mt (pick (next_planar (next_planar o))) (fun h => e (.inr (.inr h))))
  have f : A.card^2 ≤ J*C*((palette L.T X).card+(palette (nextTable L).T X).card+
      (palette (nextTable (nextTable L)).T X).card) := d.trans (Nat.mul_le_mul_left _ (covered ..))
  linarith only [a,b,g,f]


end GreenRect
end

/- # Green 69 as a four-cycle problem for a bounded set of pivots -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenRect

open GreenBlocks GreenFreeze


variable {A : Finset P} {k C E m D d : ℕ} {L : Latin} {T : Finset Triple}

/-- For arbitrarily large fixed m, find m or fewer pivot colors
retaining a positive fraction of the sharp fourth moment scale n m³.
Both the minimum sample size and the demanded saving in returns
can depend on m. The fraction cannot. -/
def fourCase : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ E : ℕ, 0 < E ∧
    ∀ b : ℕ, ∃ m ≥ b, ∃ N D : ℕ,
    ∀ (A : Finset P) (L : Latin), N ≤ A.card → Planar A k L → separateLines L →
      A.card^2 ≤ C*L.T.card → core A L.T C → quietAll L.T A.card D →
      anyRole L.T A m E

lemma plentiful_mono {F : ℕ} (a : plentiful T A m E) (le : E ≤ F) :
    plentiful T A m F := by
  obtain ⟨B,s,h,p⟩ := a
  exact ⟨B,s,h,p.trans (Nat.mul_le_mul_right _ le)⟩

lemma quiet_mono {n F : ℕ} (a : quietAll T n F) (le : D ≤ F) :
    quietAll T n D := by
  have one {U : Finset Triple} (q : quiet U n F) : quiet U n D :=
    fun f g => (Nat.mul_le_mul_right _ le).trans (q f g)
  exact ⟨one a.1,one a.2.1,one a.2.2⟩

theorem four_of_crossing (r : crossingCase) : fourCase := by
  intro k C hk hc
  obtain ⟨J,g⟩ := r k C hk hc
  let E := rectCost k (3*(J*C)) J
  refine ⟨E+1,Nat.succ_pos _,?_⟩
  intro b
  refine ⟨b+1,Nat.le_succ _,b+1,J,?_⟩
  intro A L big o s dense h q
  obtain ⟨X,xs,sz,m⟩ := g A L o s dense h q
  rcases in_core o h xs sz m (Nat.succ_pos _) big with a|a|a
  · exact .inl (plentiful_mono a (Nat.le_succ _))
  · exact .inr (.inl (plentiful_mono a (Nat.le_succ _)))
  exact .inr (.inr (plentiful_mono a (Nat.le_succ _)))

theorem crossing_of_four (r : fourCase) : crossingCase := by
  intro k C hk hc
  obtain ⟨E,he,h⟩ := r k C hk hc
  obtain ⟨b,bar⟩ := rect_curve k E hk he
  obtain ⟨m,mb,N,D,large⟩ := h b
  obtain ⟨d,test⟩ := bar m mb
  let K := curveBound k d
  let J := 4*E+N+D+K+1
  refine ⟨J,?_⟩
  intro A L o s dense t q
  by_cases big : N ≤ A.card
  · have mny := large A L big o s dense t (quiet_mono q (by unfold J;omega))
    have get {M : Latin} (p : Planar A k M) (g : plentiful M.T A m E) :
        ∃ X ⊆ A, A.card ≤ J*X.card ∧ bounded_crossings A X J := by
      obtain ⟨B,bs,sm,num⟩ := g
      obtain ⟨F,nf,df,many⟩ := test p (filter_subset ..) (fun _ z => (mem_filter.mp z).2) bs sm num
      have sub : zerosIn A F ⊆ A := filter_subset ..
      have u := curve_partitions (capped_of_green o.cap) sub nf df (fun _ z => (mem_filter.mp z).2)
      exact ⟨_,sub,many.trans (Nat.mul_le_mul_right _ (by unfold J;omega)),
        u.mono Subset.rfl (by change K ≤ J;unfold J;omega)⟩
    rcases mny with a|a|a
    · exact get o a
    · exact get (next_planar o) a
    exact get (next_planar (next_planar o)) a
  exact ⟨A,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    bounded_small _ (by unfold J;omega)⟩

theorem four_equivalent : fourCase ↔ (type_of% @Green69.green_69) :=
  (show fourCase ↔ crossingCase from ⟨crossing_of_four,four_of_crossing⟩).trans crossing_equivalent



end GreenRect
end

/- # An equivalent fourth moment criterion at every scale -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenRect

open GreenBlocks GreenFreeze


variable {A W : Finset P} {k C E m : ℕ} {L : Latin} {T U : Finset Triple}

/-- For every positive integer m up to the number of marks. No
simplification, core condition or assumption on returns is needed. -/
def uniformCase : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ E : ℕ, 0 < E ∧
    ∀ (A : Finset P) (L : Latin), Planar A k L → A.card^2 ≤ C*L.T.card →
      ∀ m : ℕ, 0 < m → m ≤ A.card → anyRole L.T A m E

lemma plentiful_up (s : U ⊆ T) (ws : W ⊆ A)
    (le : A.card ≤ C*W.card) (big : m ≤ A.card)
    (h : plentiful U W (min m W.card) E) :
    plentiful T A m (C^4*E) := by
  obtain ⟨B,bs,sz,p⟩ := h
  have sm : m ≤ C*min m W.card := by
    by_cases q : m ≤ W.card
    · rw [min_eq_left q]
      rcases Nat.eq_zero_or_pos C with r|r
      · rw [r,zero_mul] at le
        omega
      exact Nat.le_mul_of_pos_left _ r
    rw [min_eq_right (lt_of_not_ge q).le]
    exact big.trans le
  have t : palette U B ⊆ palette T B := filter_subset_filter _ s
  refine ⟨B,bs.trans ws,sz.trans (min_le_left ..),?_⟩
  apply (Nat.mul_le_mul le (Nat.pow_le_pow_left sm 3)).trans
  rw [mul_assoc (C^4)]
  apply le_trans _ (Nat.mul_le_mul_left _ (p.trans (Nat.mul_le_mul_left _ (card_le_card (rect_sub t)))))
  exact le_of_eq (by ring)

lemma spread_core (o : Planar A k L) (s : W ⊆ A) (d : A.card^2 ≤ C*(internalRecords L.T W).card) :
    A.card ≤ C*W.card := by
  have p := trim_planar o s
  have le : (trimTable L W).T.card ≤ W.card*A.card := by
    rw [← card_product]
    apply card_le_card_of_injOn tipsOf _ (tips_inj (L:=trimTable L W) Subset.rfl)
    intro t ht
    have v := (p.valid _ ht).2.1
    exact mem_product.mpr ⟨(v 0).1,s (v 2).1⟩
  rcases Nat.eq_zero_or_pos A.card with eq|pos
  · rw [eq]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← sq,mul_assoc]
  exact d.trans (Nat.mul_le_mul_left _ le)

theorem uniform_of_green (g : type_of% @Green69.green_69) : uniformCase := by
  intro k C hk hc
  obtain ⟨c,hc',h⟩ := g k ((2*C:ℝ)+1)⁻¹ (by positivity)
  obtain ⟨N,hn⟩ := exists_nat_gt c⁻¹
  let J := max N (curveBound k 3)
  let E := rectCost k (3*(J*(2*C))) J
  refine ⟨(2*C)^4*(E+1),by positivity,?_⟩
  intro A L o dense m pos le
  obtain ⟨W,ws,big,r⟩ := find_core o dense
  have size := spread_core o ws big
  have wp : 0 < W.card := Nat.pos_of_mul_pos_left ((pos.trans_le le).trans_le size)
  let M := trimTable L W
  have p : Planar W k M := trim_planar o ws
  have d : W.card^2 ≤ 2*C*M.T.card := (Nat.pow_le_pow_left (card_le_card ws) _).trans big
  have e : ((2*C:ℝ)+1)⁻¹*(W.card:ℝ)^2 ≤ Green69.numPairsWithThird W := by
    apply (inv_mul_le_iff₀ (by positivity : 0 < (2*C:ℝ)+1)).mpr
    exact_mod_cast d.trans (Nat.mul_le_mul (Nat.le_succ _) (table_rich p))
  obtain ⟨X,xs,sz,F,nf,df,z⟩ := h W p.cap e
  have i : (1:ℝ) ≤ N*c := (div_le_iff₀ hc').mp (by rw [one_div]; exact hn.le)
  have f : (W.card:ℝ) ≤ N*X.card := by
    apply (le_mul_of_one_le_left (by positivity) i).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left sz (by positivity)
  have n : W.card ≤ N*X.card := by exact_mod_cast f
  have many : W.card ≤ J*X.card := n.trans (Nat.mul_le_mul_right _ (le_max_left ..))
  have cross : bounded_crossings W X J :=
    (curve_partitions (capped_of_green p.cap) xs nf df z).mono Subset.rfl (le_max_right ..)
  have sub : M.T ⊆ L.T := filter_subset ..
  rcases in_core p r xs many cross (lt_min pos wp) (min_le_right ..) with a|a|a
  · exact .inl (plentiful_up sub ws size le (plentiful_mono a (Nat.le_succ _)))
  · exact .inr (.inl (plentiful_up (spin_sub sub) ws size le (plentiful_mono a (Nat.le_succ _))))
  exact .inr (.inr (plentiful_up (spin_sub (spin_sub sub)) ws size le (plentiful_mono a (Nat.le_succ _))))

theorem four_of_uniform (h : uniformCase) : fourCase := by
  intro k C hk hc
  obtain ⟨E,p,t⟩ := h k C hk hc
  exact ⟨E,p,fun b => ⟨b+1,Nat.le_succ _,b+1,1,
    fun A L le o _ d _ _ => t A L o d _ (Nat.succ_pos _) le⟩⟩

theorem uniform_equivalent : uniformCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => four_equivalent.mp (four_of_uniform h),uniform_of_green⟩



end GreenRect
end
