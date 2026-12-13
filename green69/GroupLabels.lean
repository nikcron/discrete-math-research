import FixedPivots

/-! # Group labels and cubic capture

Use after Layers, Returns, OnePivot, FourCycles, LocalPairs, CubicPieces,
SquareRoot and FixedPivots, preserving the credits in those files.
For a dense family of selected collinear triples (x,y,z), assume
f(x) h(z) = g(y) in an arbitrary group and a uniform bound on the
crossing numbers of the f-fibers, relative to their own sizes.
One irreducible cubic then carries a positive fraction of those very
triples. See group_labels and the special case scalar_labels.

The small-fiber case uses the cube count from earlier work. For large
fibers, a pair counting argument finds dense blocks. The complete-triple
capture theorem applies in each block. Two applications of the short
list estimate combine the local cubics.
-/

/- # A cube count from restricted transitions of the first role -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
variable {G : Type*} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}

lemma transition_cubes (o : Planar A k L) (sub : T ⊆ L.T)
    (pos : 0 < A.card) (den : A.card^2 ≤ C*T.card)
    (thin : ∀ w, (near (L.B ×ˢ L.B) (layer L T) w).card ≤ H*A.card) :
    A.card^5 ≤ C^8*H*L.cubes.card := by
  let Q := L.B ×ˢ L.B
  let F := layer L T
  have b : Q.card ≤ A.card^2 := by
    rw [show Q=L.B ×ˢ L.B from rfl,card_product,← sq]
    exact Nat.pow_le_pow_left (card_le_card o.cols) 2
  have a : A.card^4 ≤ C^4*∑ q ∈ Q, (F q).card^2 := by
    have d := positive_layers o sub pos den
    have cs := sum_mul_sq_le_sq_mul_sq Q (fun _ => 1) (fun q => (F q).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 2)
    calc
      _ = (A.card^3)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left d 2
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (cs.trans (Nat.mul_le_mul_right _ b))
      _ = _ := by ring
  have small : (bundle (L.A ×ˢ L.A) (near Q F)).card ≤ H*A.card^3 := by
    rw [bundle_size]
    calc
      _ ≤ (L.A ×ˢ L.A).card*(H*A.card) := sum_le_card_nsmul _ _ _ (fun w _ => thin w)
      _ ≤ (A.card*A.card)*(H*A.card) := by
        rw [card_product]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_le_card o.rows) (card_le_card o.rows))
      _ = _ := by ring
  have e := (cs_pairs L Q F sub Subset.rfl (fun _ _ => Subset.rfl)).trans
    (Nat.mul_le_mul_right _ small)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 3)
  calc
    _ = (A.card^4)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left a 2
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ e
    _ = _ := by ring

/-- Labels can be in any group, with no commutativity assumption. -/
def law (T : Finset Triple) (f g h : P → G) :=
  ∀ t ∈ T, f t.1*h t.2.2=g t.2.1

lemma law.sub (u : law T f g h) (s : U ⊆ T) : law U f g h := fun _ e => u _ (s e)

def delta (f : P → G) (w : Pair) := f w.2*(f w.1)⁻¹

lemma layer_delta (u : law T f g h) {q w : Pair} (v : w ∈ layer L T q) :
    delta f w=delta g q := by
  obtain ⟨z,a,b⟩ := on_layer v
  have m : f w.1*h z=g q.1 := u _ a
  have n : f w.2*h z=g q.2 := u _ b
  rw [delta,delta,← m,← n,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

end GreenLabels
end

/- # Group labels with bounded first-coordinate multiplicity -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
variable {G : Type} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}

abbrev fiber (A : Finset P) (f : P → G) (a : G) := part A f a

def light (A : Finset P) (f : P → G) (H : ℕ) (t : Triple) :=
  (fiber A f (f t.1)).card ≤ H

lemma short_near (o : Planar A k L) (sub : T ⊆ L.T)
    (u : law T f g h) (s : ∀ t ∈ T, light A f H t) (w : Pair) :
    (near (L.B ×ˢ L.B) (layer L T) w).card ≤ H*A.card := by
  let W := near (L.B ×ˢ L.B) (layer L T) w
  have p (a : Pair) (ha : a ∈ W) :
      a.1 ∈ A ∧ a.2 ∈ A ∧ (fiber A f (f a.2)).card ≤ H ∧ delta f a=delta f w := by
    obtain ⟨q,hq,e⟩ := mem_biUnion.mp ha
    obtain ⟨z,x,y⟩ := on_layer e
    exact ⟨(valid_all o (sub x)).1,(valid_all o (sub y)).1,s _ y,
      (layer_delta u e).trans (layer_delta u (mem_filter.mp hq).2).symm⟩
  rw [mul_comm]
  apply part_le (f:=Prod.fst) (fun _ q => (p _ q).1)
  intro x _
  rcases (part W Prod.fst x).eq_empty_or_nonempty with e|⟨b,hb⟩
  · rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨b',r⟩ := mem_filter.mp hb
  obtain ⟨_,_,lt,y⟩ := p _ b'
  apply le_trans _ lt
  apply card_le_card_of_injOn Prod.snd
  · intro a ha
    obtain ⟨a',v⟩ := mem_filter.mp ha
    obtain ⟨_,aa,_,l⟩ := p _ a'
    have z := l.trans y.symm
    rw [delta,delta,v.trans r.symm] at z
    exact mem_filter.mpr ⟨aa,mul_right_cancel z⟩
  intro a ha b hb eq
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq

theorem small_first (k C H : ℕ) (hk : 0 < k) (hc : 0 < C) (hp : 0 < H) :
    ∃ B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple}
      {G : Type} [Group G] {f g h : P → G}, N ≤ A.card → Planar A k L → T ⊆ L.T →
      A.card^2 ≤ C*T.card → law T f g h → (∀ t ∈ T, light A f H t) → richCopy T A.card B := by
  obtain ⟨B,N,bp,cap⟩ := cubes_capture k (C^8*H) hk (by positivity)
  refine ⟨B,N+B*(9*k)+1,bp,?_⟩
  intro A L T G _ f g h big o sub den u s
  have p := restrict_planar o sub
  have d := transition_cubes p Subset.rfl (by omega) den (short_near p Subset.rfl u s)
  exact (cap (by omega) p d).exact_degree o sub (by omega)


end GreenLabels
end

/- # Three estimates for a block of records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
variable {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}
    {W : Finset P} {F : Curve} {B : Finset Curve}

def housed (T : Finset Triple) (X Y Z : Finset P) :=
  ∀ t ∈ T, t.1 ∈ X ∧ t.2.1 ∈ Y ∧ t.2.2 ∈ Z

lemma xy_bound (s : T ⊆ L.T) (p : housed T X Y Z) : T.card ≤ X.card*Y.card := by
  apply part_le (f:=Prod.fst) (fun _ q => (p _ q).1)
  exact fun x _ => left_bound s (fun _ q => (p _ q).2.1) x

lemma yz_bound (s : T ⊆ L.T) (p : housed T X Y Z) : T.card ≤ Y.card*Z.card := by
  rw [mul_comm]
  apply part_le (f:=fun t : Triple => t.2.2) (fun _ q => (p _ q).2.2)
  exact fun z _ => right_bound s (fun _ q => (p _ q).2.1) z

lemma xz_bound (s : T ⊆ L.T) (p : housed T X Y Z) : T.card ≤ X.card*Z.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.2))
    (fun _ a => mem_product.mpr ⟨(p _ a).1,(p _ a).2.2⟩)
  intro t ht u hu e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have v : (t.1,t.2.1,t.2.2) ∈ L.T := s ht
  rw [a,b] at v
  exact Prod.ext a (Prod.ext (L.xz _ _ _ _ v (s hu)) b)

def cost (X Y Z : Finset P) := X.card*Y.card+X.card*Z.card+Y.card*Z.card

lemma side_bound {a b c d D : ℕ} (b' : 0 < b)
    (ab : a*b ≤ D*d) (bc : d ≤ b*c) (ac : a*c ≤ D*d) :
    a*a ≤ D^2*d := by
  have z : a ≤ D*c := by
    apply Nat.le_of_mul_le_mul_right _ b'
    rw [mul_assoc,mul_comm c]
    exact ab.trans (Nat.mul_le_mul_left _ bc)
  calc
    _ ≤ a*(D*c) := Nat.mul_le_mul_left _ z
    _ = D*(a*c) := by ring
    _ ≤ D*(D*d) := Nat.mul_le_mul_left _ ac
    _ = D^2*d := by ring

lemma affordable (s : T ⊆ L.T) (p : housed T X Y Z) (nt : T.Nonempty)
    (h : cost X Y Z ≤ D*T.card) :
    (X ∪ Y ∪ Z).card^2 ≤ 9*D^2*T.card := by
  obtain ⟨t,ht⟩ := nt
  obtain ⟨x,y,_⟩ := p _ ht
  have a : 0 < X.card := card_pos.mpr ⟨_,x⟩
  have b : 0 < Y.card := card_pos.mpr ⟨_,y⟩
  unfold cost at h
  have u := side_bound b (by omega : X.card*Y.card ≤ D*T.card)
    (yz_bound s p) (by omega)
  have v := side_bound a (by rw [mul_comm Y.card];omega : Y.card*X.card ≤ D*T.card)
    (xz_bound s p) (by omega)
  have w := side_bound a (by rw [mul_comm Z.card];omega : Z.card*X.card ≤ D*T.card)
    (xy_bound s p) (by rw [mul_comm Z.card];omega)
  apply (Nat.pow_le_pow_left ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le X Y) Z.card)) 2).trans
  nlinarith only [u,v,w,sq_nonneg ((X.card : ℤ)-Y.card),sq_nonneg ((Y.card : ℤ)-Z.card),
    sq_nonneg ((Z.card : ℤ)-X.card)]

end GreenLabels
end

/- # Capturing dense blocks by one common list for each first label -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
open GreenGrowth
variable {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}
    {W : Finset P} {F : Curve} {B : Finset Curve}

def localCapture (k E J K N : ℕ) :=
  ∀ {A X : Finset P} {T : Finset Triple}, N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
    A.card^2 ≤ E*(incident T X).card → bounded_crossings A X (J+1) → X ⊆ A →
    ∃ F, trueCubic F ∧ A.card^2 ≤ K*(GreenRecords.hits (incident T X) F).card

lemma local_capture (k D J : ℕ) (hk : 0 < k) (dp : 0 < D) :
    ∃ K N : ℕ, 0 < K ∧ localCapture k (9*D^2) J K N :=
  selected_capture k (9*D^2) (J+1) hk (by positivity) (by positivity)

lemma support_local (a : triples A T) (p : housed T X Y Z) : triples (X ∪ Y ∪ Z) T := by
  intro t ht
  obtain ⟨x,y,z⟩ := p _ ht
  exact ⟨mem_union_left _ (mem_union_left _ x),mem_union_left _ (mem_union_right _ y),
    mem_union_right _ z,(a _ ht).2.2.2⟩

lemma share_first (s : T ⊆ L.T) (p : housed T X Y Z) (xp : 0 < X.card)
    (many : (X ∪ Y ∪ Z).card^2 ≤ K*(GreenRecords.hits T F).card) :
    X.card ≤ K*(zerosIn X F).card := by
  let W := X ∪ Y ∪ Z
  have xs : X ⊆ W := (subset_union_left ..).trans (subset_union_left ..)
  have ys : Y ⊆ W := (subset_union_right ..).trans (subset_union_left ..)
  have q : housed (GreenRecords.hits T F) (zerosIn X F) Y Z := by
    intro t ht
    obtain ⟨r,h⟩ := mem_filter.mp ht
    obtain ⟨x,y,z⟩ := p _ r
    exact ⟨mem_filter.mpr ⟨x,h.1⟩,y,z⟩
  apply Nat.le_of_mul_le_mul_right _ (xp.trans_le (card_le_card xs))
  have b := xy_bound ((filter_subset ..).trans s) q
  rw [mul_assoc]
  apply (Nat.mul_le_mul_right _ (card_le_card xs)).trans
  rw [← sq]
  exact many.trans (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ (card_le_card ys))))

def listed (T : Finset Triple) (B : Finset Curve) :=
  T.filter fun t => ∃ F ∈ B, carried t F

lemma capture_box {N : ℕ} (test : localCapture k (9*D^2) J K N)
    (o : Planar A k L) (s : T ⊆ L.T) (p : housed T X Y Z)
    (x : X ⊆ A) (y : Y ⊆ A) (z : Z ⊆ A) (size : N ≤ X.card)
    (bc : bounded_crossings X X J) (list : catalogue K X.card X B)
    (low : cost X Y Z ≤ D*T.card) : T.card ≤ K*(listed T B).card := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  let W := X ∪ Y ∪ Z
  have wa : W ⊆ A := union_subset (union_subset x y) z
  have xs : X ⊆ W := (subset_union_left ..).trans (subset_union_left ..)
  have cap : Green69.AtMostOnLine k W := fun R rs => o.cap R (rs.trans wa)
  have a := support_local (triples.of_table o s) p
  have eq : incident T X = T := filter_true_of_mem fun t ht => .inl (p _ ht).1
  have le : W.card^2 ≤ 9*D^2*(incident T X).card := by rw [eq]; exact affordable s p ne low
  obtain ⟨F,u,d⟩ := test (size.trans (card_le_card xs)) cap a le
    (GreenFreeze.enlarge Subset.rfl xs bc) xs
  rw [eq] at d
  have xp : 0 < X.card := card_pos.mpr ⟨_,(p _ ne.choose_spec).1⟩
  obtain ⟨G,hg,l⟩ := list.2.2 F u (share_first s p xp d)
  apply (GreenSweep.sup_count s a.support).trans
  apply d.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨w,j⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨w,_,hg,hit_dvd l j⟩

end GreenLabels
end

/- # Charging all three pair projections once -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
variable {G : Type} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}
    {q : G × G} {R : G → Finset Curve}

def stamp (f g : P → G) (t : Triple) := (f t.1,g t.2.1)

def first (A : Finset P) (f : P → G) (q : G × G) := fiber A f q.1
def middle (A : Finset P) (g : P → G) (q : G × G) := fiber A g q.2
def last (A : Finset P) (h : P → G) (q : G × G) := fiber A h (q.1⁻¹*q.2)

lemma stamp_inside (o : Planar A k L) (sub : T ⊆ L.T) (u : law T f g h) (q : G × G) :
    housed (part T (stamp f g) q) (first A f q) (middle A g q) (last A h q) := by
  intro t ht
  obtain ⟨r,e⟩ := mem_filter.mp ht
  obtain ⟨x,y,z⟩ := valid_all o (sub r)
  subst q
  exact ⟨mem_filter.mpr ⟨x,rfl⟩,mem_filter.mpr ⟨y,rfl⟩,mem_filter.mpr ⟨z,
    show h t.2.2=(f t.1)⁻¹*g t.2.1 by rw [← u _ r,inv_mul_cancel_left]⟩⟩

lemma product_charge {I : Type} (A : Finset P) (Q : Finset I) (X Y : I → Finset P)
    (code : Pair → I) (xs : ∀ i, X i ⊆ A) (ys : ∀ i, Y i ⊆ A)
    (u : ∀ i, ∀ x ∈ X i, ∀ y ∈ Y i, code (x,y)=i) :
    ∑ i ∈ Q, (X i).card*(Y i).card ≤ A.card^2 := by
  have s (i) : X i ×ˢ Y i ⊆ (A ×ˢ A).filter fun w => code w=i := by
    rintro ⟨x,y⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨xs _ a,ys _ b⟩,u _ _ a _ b⟩
  apply le_trans (b:=∑ i ∈ Q, ((A ×ˢ A).filter fun w => code w=i).card)
  · exact sum_le_sum (fun i _ => by rw [← card_product]; exact card_le_card (s i))
  apply (sum_card_fiberwise_eq_card_filter (A ×ˢ A) Q code).le.trans
  apply (card_filter_le ..).trans
  rw [card_product,sq]

lemma total_charge (A : Finset P) (f g h : P → G) (Q : Finset (G × G)) :
    ∑ q ∈ Q, GreenLabels.cost (first A f q) (middle A g q) (last A h q) ≤ 3*A.card^2 := by
  have x (q) : first A f q ⊆ A := filter_subset ..
  have y (q) : middle A g q ⊆ A := filter_subset ..
  have z (q) : last A h q ⊆ A := filter_subset ..
  have a := product_charge A Q _ _ (fun t => (f t.1,g t.2)) x y
    (fun _ _ u _ v => Prod.ext (mem_filter.mp u).2 (mem_filter.mp v).2)
  have b := product_charge A Q _ _ (fun t => (f t.1,f t.1*h t.2)) x z (by
    intro q i hi j hj
    change (f i,f i*h j)=q
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,mul_inv_cancel_left])
  have c := product_charge A Q _ _ (fun t => (g t.1*(h t.2)⁻¹,g t.1)) y z (by
    intro q i hi j hj
    change (g i*(h j)⁻¹,g i)=q
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,mul_inv_rev,inv_inv,mul_inv_cancel_left])
  simp only [GreenLabels.cost,sum_add_distrib]
  omega

end GreenLabels
end

/- # A common list of cubic curves for each large label class -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
open GreenGrowth
variable {G : Type} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}
    {q : G × G} {R : G → Finset Curve}

def controlled (A : Finset P) (f : P → G) (J : ℕ) :=
  ∀ a, bounded_crossings (fiber A f a) (fiber A f a) J

def cert (f : P → G) (R : G → Finset Curve) (t : Triple) :=
  ∃ F ∈ R (f t.1), carried t F

def certified (T : Finset Triple) (f : P → G) (R : G → Finset Curve) :=
  T.filter (cert f R)

omit [Group G] in
lemma listed_at (T : Finset Triple) (f g : P → G) (q : G × G) (R : G → Finset Curve) :
    listed (part T (stamp f g) q) (R q.1) ⊆ part (certified T f R) (stamp f g) q := by
  intro t ht
  obtain ⟨a,b⟩ := mem_filter.mp ht
  obtain ⟨m,e⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,by subst q;exact b⟩,e⟩

def ready (A : Finset P) (f : P → G) (K N : ℕ) (R : G → Finset Curve) :=
  ∀ a, N ≤ (fiber A f a).card → catalogue K (fiber A f a).card (fiber A f a) (R a)

omit [Group G] in
lemma prepare_labels (A : Finset P) (f : P → G) (kp : 0 < K) (N : ℕ) :
    ∃ R, ready A f K (N+18*K^2+1) R := by
  have v (a : G) (size : N+18*K^2+1 ≤ (fiber A f a).card) :
      ∃ B, catalogue K (fiber A f a).card (fiber A f a) B :=
    small_catalogue kp (by omega) (by omega) le_rfl
  choose! R hr using v
  exact ⟨R,hr⟩

lemma estimate_label {N : ℕ} (test : localCapture k (9*D^2) J K N)
    (o : Planar A k L) (sub : T ⊆ L.T) (u : law T f g h)
    (bc : controlled A f J) (large : ∀ t ∈ T, N ≤ (fiber A f (f t.1)).card)
    (r : ready A f K N R) (hq : q ∈ T.image (stamp f g)) :
    D*(part T (stamp f g) q).card ≤ GreenLabels.cost (first A f q) (middle A g q) (last A h q)
      + D*K*(part (certified T f R) (stamp f g) q).card := by
  let c := GreenLabels.cost (first A f q) (middle A g q) (last A h q)
  by_cases m : c ≤ D*(part T (stamp f g) q).card
  · have size : N ≤ (first A f q).card := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      exact large t ht
    have e := capture_box test o ((filter_subset ..).trans sub) (stamp_inside o sub u q)
      (filter_subset ..) (filter_subset ..) (filter_subset ..) size (bc q.1) (r _ size) m
    apply le_add_left
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (card_le_card (listed_at T f g q R))))
  exact le_add_right (le_of_not_ge m)

end GreenLabels
end

/- # A positive proportion of records are captured in the large classes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
open GreenGrowth
variable {G : Type} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}
    {q : G × G} {R : G → Finset Curve}

lemma parts_sum {I J : Type} [DecidableEq J] {T : Finset I} {U : Finset J} {p : I → J}
    (m : ∀ t ∈ T, p t ∈ U) :
    ∑ i ∈ U, (part T p i).card = T.card := (card_eq_sum_card_fiberwise (f:=p) m).symm

lemma total_estimate {N : ℕ} (test : localCapture k (9*D^2) J K N)
    (o : Planar A k L) (sub : T ⊆ L.T) (u : law T f g h)
    (bc : controlled A f J) (large : ∀ t ∈ T, N ≤ (fiber A f (f t.1)).card)
    (r : ready A f K N R) :
    D*T.card ≤ 3*A.card^2 + D*K*(certified T f R).card := by
  let Q := T.image (stamp f g)
  have both := sum_le_sum (s:=Q) (fun _ q => estimate_label test o sub u bc large r q)
  have one : ∑ q ∈ Q, (part T (stamp f g) q).card=T.card :=
    parts_sum (fun _ e => mem_image_of_mem _ e)
  have two : ∑ q ∈ Q, (part (certified T f R) (stamp f g) q).card=(certified T f R).card :=
    parts_sum (fun _ e => mem_image_of_mem _ (mem_filter.mp e).1)
  rw [← mul_sum,one,sum_add_distrib,← mul_sum,two] at both
  exact both.trans (Nat.add_le_add_right (total_charge A f g h Q) _)

lemma dense_lists {N : ℕ} (test : localCapture k (9*(6*C)^2) J K N)
    (o : Planar A k L) (sub : T ⊆ L.T) (u : law T f g h)
    (bc : controlled A f J) (large : ∀ t ∈ T, N ≤ (fiber A f (f t.1)).card)
    (r : ready A f K N R) (den : A.card^2 ≤ C*T.card) :
    A.card^2 ≤ 2*C*K*(certified T f R).card := by
  linarith only [den,total_estimate test o sub u bc large r]

omit [Group G] in
lemma dense_fiber
    (f : P → G) (pos : 0 < A.card) (den : A.card^2 ≤ C*T.card) :
    ∃ a : G, (fiber A f a).card*A.card ≤ C*(part T (fun t => f t.1) a).card ∧
      (part T (fun t => f t.1) a).Nonempty := by
  let j (t : Triple) := f t.1
  let Q := T.image j
  have n : Q.Nonempty := (dense_nonempty pos den).image _
  have one : ∑ a ∈ Q, (part T j a).card=T.card :=
    parts_sum (fun _ e => mem_image_of_mem _ e)
  have two : ∑ a ∈ Q, (fiber A f a).card ≤ A.card := by
    exact (sum_card_fiberwise_eq_card_filter A Q f).le.trans (card_filter_le ..)
  by_contra! no
  have w (a) (ha : a ∈ Q) : C*(part T j a).card < (fiber A f a).card*A.card := by
    by_contra! d
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact (show (part T j (j t)).Nonempty from ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩).ne_empty (no _ d)
  have y := sum_lt_sum_of_nonempty n w
  rw [← mul_sum,one,← sum_mul] at y
  rw [sq] at den
  exact y.not_ge ((Nat.mul_le_mul_right _ two).trans den)

end GreenLabels
end

/- # A large first class forces a cubic on many marks of the whole sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
open GreenGrowth
variable {G : Type} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}
    {q : G × G} {R : G → Finset Curve}
    {B : Finset Curve} {F : Curve}

lemma one_listed (T : Finset Triple) (B : Finset Curve) (ne : B.Nonempty) :
    ∃ F ∈ B, (listed T B).card ≤ B.card*(GreenRecords.hits T F).card := by
  obtain ⟨F,u,l⟩ := B.exists_max_image (fun F => (GreenRecords.hits T F).card) ne
  refine ⟨F,u,?_⟩
  have v : listed T B ⊆ B.biUnion (GreenRecords.hits T) := by
    intro t ht
    obtain ⟨q,G,hg,p⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨_,hg,mem_filter.mpr ⟨q,p⟩⟩
  apply (card_le_card v).trans
  apply card_biUnion_le.trans
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul B (fun G => (GreenRecords.hits T G).card) (GreenRecords.hits T F).card l

omit [Group G] in
lemma cubic_trace {N : ℕ} (o : Planar A k L) (sub : T ⊆ L.T)
    (s : U ⊆ certified T f R) (pos : 0 < A.card) (den : A.card^2 ≤ C*U.card)
    (large : ∀ t ∈ T, N ≤ (fiber A f (f t.1)).card)
    (r : ready A f K N R) :
    ∃ F, trueCubic F ∧ A.card ≤ C*(2*K)*(zerosIn A F).card ∧
      ∃ t ∈ U, carried t F := by
  obtain ⟨a,rich,n⟩ := dense_fiber f pos den
  let X := fiber A f a
  let S := part U (fun t => f t.1) a
  have inc : S ⊆ U := filter_subset ..
  have ok : U ⊆ T := s.trans (filter_subset ..)
  have sup (t) (ht : t ∈ S) : t.1 ∈ X :=
    mem_filter.mpr ⟨(valid_all o (sub (ok (inc ht)))).1,(mem_filter.mp ht).2⟩
  have fit (t) (ht : t ∈ S) : ∃ F ∈ R a, carried t F := by
    have e : f t.1=a := (mem_filter.mp ht).2
    rw [← e]
    exact (mem_filter.mp (s (inc ht))).2
  obtain ⟨t,ht⟩ := n
  have xp : 0 < X.card := card_pos.mpr ⟨_,sup _ ht⟩
  have enough : N ≤ X.card := by
    have e : f t.1=a := (mem_filter.mp ht).2
    unfold X
    rw [← e]
    exact large t (ok (inc ht))
  have cat := r a enough
  obtain ⟨G,hg,_⟩ := fit t ht
  obtain ⟨F,hF,v⟩ := one_listed S (R a) ⟨G,hg⟩
  have cov : S ⊆ listed S (R a) := fun w h => mem_filter.mpr ⟨h,fit _ h⟩
  have total : X.card*A.card ≤ C*(2*K)*(GreenRecords.hits S F).card := by
    rw [mul_assoc]
    exact rich.trans (Nat.mul_le_mul_left _ ((card_le_card cov).trans
      (v.trans (Nat.mul_le_mul_right _ cat.1))))
  have p : housed (GreenRecords.hits S F) X (zerosIn A F) A := by
    intro w hw
    obtain ⟨g,i⟩ := mem_filter.mp hw
    obtain ⟨_,a',b'⟩ := valid_all o (sub (ok (inc g)))
    exact ⟨sup _ g,mem_filter.mpr ⟨a',i.2.1⟩,b'⟩
  have bound := xy_bound ((filter_subset ..).trans ((inc.trans ok).trans sub)) p
  have m := Nat.pos_of_mul_pos_left ((Nat.mul_pos xp pos).trans_le total)
  obtain ⟨u,hu⟩ := card_pos.mp m
  refine ⟨F,(cat.2.1 _ hF).1,?_,u,inc (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  apply Nat.le_of_mul_le_mul_left _ xp
  rw [mul_left_comm X.card]
  exact total.trans (Nat.mul_le_mul_left _ bound)

end GreenLabels
end

/- # Global capture from lists on the first role -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
open GreenGrowth
variable {G : Type} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}
    {q : G × G} {R : G → Finset Curve}

def globalBudget (C K : ℕ) := 2*C*(2*K)

def recordBudget (C K : ℕ) := 2*C*(2*globalBudget C K)

omit [Group G] in
lemma from_certified {N : ℕ} (kp : 0 < K) (cp : 0 < C) (o : Planar A k L) (sub : T ⊆ L.T)
    (pos : 0 < A.card) (big : 18*(globalBudget C K)^2 ≤ A.card)
    (large : ∀ t ∈ T, N ≤ (fiber A f (f t.1)).card)
    (r : ready A f K N R) (den : A.card^2 ≤ C*(certified T f R).card) :
    richCopy T A.card (recordBudget C K) := by
  obtain ⟨B,hb⟩ := small_catalogue (show 0 < globalBudget C K by unfold globalBudget;positivity)
    pos big le_rfl
  let V := certified T f R
  let U := V \ listed T B
  have us : U ⊆ V := sdiff_subset
  have z : 2*C*U.card < A.card^2 := by
    by_contra! p
    obtain ⟨F,u,d,t,ht,h⟩ := cubic_trace o sub us pos p large r
    obtain ⟨G,hg,a⟩ := hb.2.2 F u d
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr
      ⟨(mem_filter.mp (us ht)).1,G,hg,hit_dvd a h⟩)
  have size : V.card ≤ (listed T B).card+U.card := by
    rw [add_comm]
    exact (card_le_card (show V ⊆ U ∪ listed T B from fun t ht => by
      by_cases q : t ∈ listed T B
      · exact mem_union_right _ q
      exact mem_union_left _ (mem_sdiff.mpr ⟨ht,q⟩))).trans (card_union_le ..)
  have high : A.card^2 ≤ 2*C*(listed T B).card := by
    change A.card^2 ≤ C*V.card at den
    linarith only [den,z,Nat.mul_le_mul_left C size]
  obtain ⟨t,ht⟩ := dense_nonempty pos high
  obtain ⟨G,g,_⟩ := (mem_filter.mp ht).2
  obtain ⟨F,u,d⟩ := one_listed T B ⟨G,g⟩
  refine ⟨F,(hb.2.1 _ u).1,?_⟩
  rw [recordBudget,mul_assoc]
  exact high.trans (Nat.mul_le_mul_left _ (d.trans (Nat.mul_le_mul_right _ hb.1)))

theorem large_first (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ B M N : ℕ, 0 < B ∧ 0 < M ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple}
      {G : Type} [Group G] {f g h : P → G}, N ≤ A.card → Planar A k L → T ⊆ L.T →
      A.card^2 ≤ C*T.card → law T f g h → controlled A f J →
      (∀ t ∈ T, M ≤ (fiber A f (f t.1)).card) → richCopy T A.card B := by
  obtain ⟨K,N,kp,h⟩ := local_capture k (6*C) J hk (by positivity)
  let M := N+18*K^2+1
  let D := 2*C*K
  have dp : 0 < D := by unfold D;positivity
  refine ⟨recordBudget D K,M,18*(globalBudget D K)^2+1,?_,by unfold M;omega,?_⟩
  · unfold recordBudget globalBudget
    positivity
  intro A L T G _ f g z big o sub den u bc large
  obtain ⟨R,r⟩ := prepare_labels A f kp N
  have test : localCapture k (9*(6*C)^2) J K M :=
    fun m => h ((show N ≤ M by unfold M;omega).trans m)
  exact from_certified kp dp o sub (by omega) (by omega) large r
    (dense_lists test o sub u bc large r den)


end GreenLabels
end

/- # Group-labelled triples in the inverse orchard problem -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLabels

open GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze
open GreenSweep GreenRect GreenChanges
variable {G : Type} [Group G] {f g h : P → G} {A X Y Z : Finset P}
    {L : Latin} {T U : Finset Triple} {k C K H D J r m : ℕ}

lemma rich_mono (s : U ⊆ T) (hk : K ≤ H) (p : richCopy U m K) : richCopy T m H := by
  obtain ⟨F,u,v⟩ := p
  exact ⟨F,u,v.trans (Nat.mul_le_mul hk (card_le_card (filter_subset_filter _ s)))⟩

theorem labels_table (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple}
      {G : Type} [Group G] {f g h : P → G}, N ≤ A.card → Planar A k L → T ⊆ L.T →
      A.card^2 ≤ C*T.card → law T f g h → controlled A f J → richCopy T A.card B := by
  obtain ⟨B,M,N,bp,mp,p⟩ := large_first k (2*C) J hk (by positivity)
  obtain ⟨H,R,_,q⟩ := small_first k (2*C) M hk (by positivity) mp
  refine ⟨B+H,N+R,by omega,?_⟩
  intro A L T G _ f g h big o s den l bc
  let X := T.filter (light A f M)
  let Y := T.filter fun t => ¬ light A f M t
  have xs : X ⊆ T := filter_subset ..
  have ys : Y ⊆ T := filter_subset ..
  by_cases d : A.card^2 ≤ 2*C*X.card
  · exact rich_mono xs (Nat.le_add_left _ _) (q (by omega) o (xs.trans s) d
      (l.sub xs) (fun _ z => (mem_filter.mp z).2))
  have mass : X.card+Y.card=T.card := card_filter_add_card_filter_not ..
  have y : A.card^2 ≤ 2*C*Y.card := by
    linarith only [den,lt_of_not_ge d,congrArg (C*·) mass]
  apply rich_mono ys (Nat.le_add_right _ _)
  exact p (by omega) o (ys.trans s) y (l.sub ys) bc
    (fun _ z => le_of_not_ge (mem_filter.mp z).2)

/-- A dense set of arbitrarily selected ordered collinear triples,
labelled by a group law with controlled first fibers, forces an
irreducible cubic carrying a positive fraction of those very triples. -/
theorem group_labels (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {T : Finset Triple}
      {G : Type} [Group G] {f g h : P → G}, N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
      A.card^2 ≤ C*T.card → law T f g h → controlled A f J → richCopy T A.card B := by
  obtain ⟨B,N,u,v⟩ := labels_table k (C*extraction k) J hk (Nat.mul_pos hc (extraction_pos hk))
  refine ⟨B,N,u,?_⟩
  intro A T G _ f g h big cap t den l bc
  obtain ⟨L,o,s,z⟩ := t.extract cap
  apply rich_mono s le_rfl
  apply v big o Subset.rfl _ (l.sub s) bc
  rw [mul_assoc]
  exact den.trans (Nat.mul_le_mul_left _ z)

theorem scalar_labels (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {T : Finset Triple} {f g h : P → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      (∀ t ∈ T, f t.1+h t.2.2=g t.2.1) →
      (∀ a, bounded_crossings (part A f a) (part A f a) J) → richCopy T A.card B := by
  obtain ⟨B,N,u,v⟩ := group_labels k C J hk hc
  refine ⟨B,N,u,?_⟩
  intro A T f g h big cap t den l bc
  apply v (G:=Multiplicative ℝ) (f:=Multiplicative.ofAdd ∘ f)
    (g:=Multiplicative.ofAdd ∘ g) (h:=Multiplicative.ofAdd ∘ h) big cap t den
  · exact l
  exact fun a => bc (Multiplicative.toAdd a)


end GreenLabels
end
