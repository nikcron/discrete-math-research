import CubicPieces

/-! # Cubic growth across nested sweep samples

Use after Layers, Returns, OnePivot, FourCycles, LocalPairs and CubicPieces.
The first parts are unconditional sampling and growth estimates.
See Layout.count_split, Layout.mean_bound, Layout.square_mean and localize.
In particular a dense table avoiding linear cubics yields smaller dense
tables on which no record lies on any irreducible cubic using more
than a fixed constant times the square root of the number of marks.

Three equivalences with the exact formal conjecture appear at the end.
The assertions squareCase, intervalCase and linearCase are open.
Their proofs here are equivalences only.
-/

/- # A sweep code represents exactly one interval of the two anchor profiles -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V U A R : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y z : β} {m r k : ℕ}

lemma chain (p : same F S a t u) (q : same F S a u v) : same F S a t v :=
  fun i hi => (p i hi).trans (q i hi)

lemma chain_gap (p : stays F S t u a b) (q : stays F S u v a b) : stays F S t v a b :=
  ⟨chain p.1 q.1,chain p.2 q.2⟩

lemma moment (F : Sweep α β) (S : Finset α) (a b : α) (t : ℝ) :
    stays F S t t a b := ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

def spans (t u v : ℝ) := t ≤ u ∧ u ≤ v ∨ v ≤ u ∧ u ≤ t

lemma spans.rev (h : spans t u v) : spans v u t := h.symm

lemma restrict_time (p : stays F S t v a b) (h : spans t u v) :
    stays F S t u a b := by
  rcases h with ⟨j,l⟩|⟨j,l⟩
  · exact ⟨p.1.convex j l,p.2.convex j l⟩
  exact chain_gap p ⟨p.1.flip.convex j l,p.2.flip.convex j l⟩

lemma history (h : same F S a t u) : changed F S a t = changed F S a u := by
  have sub {r s : ℝ} (p : same F S a r s) : changed F S a r ⊆ changed F S a s := by
    intro x hx
    obtain ⟨j,w,l,d⟩ := mem_filter.mp hx
    rcases le_total w s with ws|sw
    · exact mem_filter.mpr ⟨j,w,ws,fun e => d (e.trans (p.flip x j))⟩
    exact (d (p.flip.convex sw l x j |>.symm.trans (p.flip x j))).elim
  exact Subset.antisymm (sub h) (sub h.flip)

lemma owner_stable (p : stays F S t u a b) (o : owns F S a b t) :
    owns F S a b u := by
  intro v hv e
  rcases le_total v t with vt|tv
  · exact chain p.2.flip (o _ vt (chain p.1 e))
  exact chain p.2.flip (p.2.convex tv hv)

lemma same_key (h : stays F S t u a b) :
    encode F S t a b=encode F S u a b := by
  have eq : owns F S a b t ↔ owns F S a b u := ⟨owner_stable h,owner_stable h.symmetry⟩
  unfold encode
  simp only [eq,history h.1,history h.2]

lemma key_iff (p : Gap F S t a b) (q : Gap F S u c d) :
    encode F S t a b = encode F S u c d ↔ a=c ∧ b=d ∧ stays F S t u a b := by
  refine ⟨read_code p q,?_⟩
  rintro ⟨rfl,rfl,h⟩
  exact same_key h

lemma same_hits (p : betweenGap F S t y a b) (q : betweenGap F S u z c d)
    (e : encode F S t a b = encode F S u c d) :
    conflicts F S t y x → conflicts F S u z x := by
  obtain ⟨rfl,rfl,h⟩ := (key_iff p.loc q.loc).mp e
  rintro ⟨i,j,v,g,s,r⟩
  obtain ⟨rfl,rfl⟩ := p.unique g
  exact ⟨_,_,v,q,chain_gap h.symmetry s,r⟩

end GreenGrowth
end

/- # Locating a fine gap in a coarser one -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V U A R : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y z : β} {m r k : ℕ}

lemma includes_gap (s : S ⊆ U) (p : betweenGap F S t y a b)
    (q : betweenGap F U t y c d) (h : stays F U t u c d) :
    F.pos u a ≤ F.pos u c ∧ F.pos u d ≤ F.pos u b := by
  have l := s p.loc.left
  have r := s p.loc.right
  exact ⟨(h.1.above l).mp ((q.loc.away _ l).resolve_right (p.lo.trans q.hi).not_ge),
    (h.2.below r).mp ((q.loc.away _ r).resolve_left (q.lo.trans p.hi).not_ge)⟩

lemma nested_same (s : S ⊆ U) (p : betweenGap F S t y a b)
    (q : betweenGap F U t y c d) (h : stays F U t u c d)
    (g : betweenGap F U u z c d) (r : stays F S t u a b) :
    betweenGap F S u z a b := by
  obtain ⟨l,w⟩ := includes_gap s p q h
  exact ⟨p.loc.transport r.1 r.2,l.trans_lt g.lo,g.hi.trans_le w⟩

lemma separated_time {a' b' c' d' : α}
    (s : S ⊆ U)
    (p : betweenGap F S t y a b) (q : betweenGap F U t y c d)
    (p' : betweenGap F S u z a' b') (q' : betweenGap F U u z c' d')
    (e : encode F U t c d=encode F U u c' d')
    (h : encode F S t a b ≠ encode F S u a' b') : ¬stays F S t u a b := by
  intro r
  obtain ⟨rfl,rfl,m⟩ := (key_iff q.loc q'.loc).mp e
  obtain ⟨rfl,rfl⟩ := (nested_same s p q m q' r).unique p'
  exact h (same_key r)

/-- At the boundary time each included gap starts either at the
coarser left boundary or at a conflicting mark of the fine sample. -/
lemma starts_inside (s : V ⊆ U)
    (p : betweenGap F (V ∪ R) t y a b) (q : betweenGap F (U ∪ R) t y c d)
    (fine : stays F (U ∪ R) t u c d) (coarse : stays F (V ∪ R) t u a b) :
    c ∈ insert a (hits F U R t y V) := by
  obtain ⟨l,r⟩ := includes_gap (union_subset_union s Subset.rfl) p q fine
  rcases l.eq_or_lt with f|f
  · exact mem_insert.mpr (.inl (F.one u f.symm))
  have g : F.pos u c < F.pos u d := (q.loc.transport fine.1 fine.2).lt
  have cf : conflicts F (V ∪ R) t y c := ⟨a,b,u,p,coarse,f,g.trans_le r⟩
  have mem : c ∈ U := (mem_union.mp q.loc.left).resolve_right fun h => cf.fresh (mem_union_right _ h)
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem,cf⟩)

end GreenGrowth
end

/- # Events and their labels under a changing sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

structure Layout (ι α β : Type) [LinearOrder β] where
  sweep : Sweep α β
  pool : Finset α
  ends : Finset α
  events : Finset ι
  site : ι → Event α β
  bound : ℕ
  height : ends.card ≤ 2
  prepared : ∀ i ∈ events, Ready sweep pool ends bound (site i)

namespace Layout

variable {ι α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout ι α β} {U V : Finset α} {i j h : ι} {t u : ℝ} {a b : α} {k m r : ℕ}

def time (D : Layout ι α β) (i : ι) := (D.site i).time

def level (D : Layout ι α β) (i : ι) := (D.site i).level

def active (D : Layout ι α β) (U : Finset α) :=
  D.events.filter fun i => Disjoint U (D.site i).forbidden

def anchor (D : Layout ι α β) (U : Finset α) (i : ι) : α × α :=
  if g : ∃ w : α × α, clear D.sweep (U ∪ D.ends) (D.site i) w.1 w.2 then g.choose
  else Classical.arbitrary _

def left (D : Layout ι α β) (U : Finset α) (i : ι) := (D.anchor U i).1
def right (D : Layout ι α β) (U : Finset α) (i : ι) := (D.anchor U i).2

def label (D : Layout ι α β) (U : Finset α) (i : ι) :=
  encode D.sweep (U ∪ D.ends) (D.time i) (D.left U i) (D.right U i)

def localEvents (D : Layout ι α β) (U : Finset α) (i : ι) :=
  (D.active U).filter fun j => D.label U j=D.label U i

def zone (D : Layout ι α β) (U V : Finset α) (i : ι) :=
  hits D.sweep U D.ends (D.time i) (D.level i) V

def persists (D : Layout ι α β) (U : Finset α) (i : ι) (t : ℝ) :=
  stays D.sweep (U ∪ D.ends) (D.time i) t (D.left U i) (D.right U i)

omit [Nonempty α] in
lemma active_mono (s : V ⊆ U) : D.active U ⊆ D.active V := by
  intro i hi
  obtain ⟨v,g⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨v,Disjoint.mono s Subset.rfl g⟩

lemma anchor_clear (s : U ⊆ D.pool) (p : i ∈ D.active U) :
    clear D.sweep (U ∪ D.ends) (D.site i) (D.left U i) (D.right U i) := by
  obtain ⟨a,b,c⟩ := (D.prepared i (mem_filter.mp p).1).gaps U s (mem_filter.mp p).2
  have g : ∃ w : α × α, clear D.sweep (U ∪ D.ends) (D.site i) w.1 w.2 :=
    ⟨(a,b),c⟩
  unfold left right anchor
  rw [dif_pos g]
  exact g.choose_spec

lemma gap (s : U ⊆ D.pool) (p : i ∈ D.active U) :
    betweenGap D.sweep (U ∪ D.ends) (D.time i) (D.level i) (D.left U i) (D.right U i) :=
  (anchor_clear s p).1

lemma label_mem (s : U ⊆ D.pool) (p : i ∈ D.active U) :
    D.label U i ∈ codes (U ∪ D.ends) := encode_mem (gap s p).loc

lemma same_label (s : U ⊆ D.pool) (p : i ∈ D.active U) (q : j ∈ D.active U)
    (e : D.label U i=D.label U j) :
    D.left U i=D.left U j ∧ D.right U i=D.right U j ∧ D.persists U i (D.time j) :=
  (key_iff (gap s p).loc (gap s q).loc).mp e

lemma zone_eq (W : Finset α) (s : U ⊆ D.pool) (p : i ∈ D.active U) (q : j ∈ D.active U)
    (e : D.label U i=D.label U j) : D.zone W U i=D.zone W U j := by
  ext x
  simp only [zone,hits,mem_filter]
  exact and_congr_right' ⟨same_hits (gap s p) (gap s q) e,same_hits (gap s q) (gap s p) e.symm⟩

lemma in_local (p : i ∈ D.active U) : i ∈ D.localEvents U i := mem_filter.mpr ⟨p,rfl⟩

lemma local_eq (e : D.label U i=D.label U j) : D.localEvents U i=D.localEvents U j := by
  unfold localEvents
  rw [e]

end Layout

end GreenGrowth
end

/- # Each split fine gap spans a first or last event of the coarse gap -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

namespace Layout

variable {ι α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout ι α β} {U V : Finset α} {i j h : ι} {t u : ℝ} {a b : α} {k m r : ℕ}

lemma at_time (s : U ⊆ D.pool) (p : i ∈ D.active U) (x : D.persists U i t) :
    Gap D.sweep (U ∪ D.ends) t (D.left U i) (D.right U i) :=
  (gap s p).loc.transport x.1 x.2

lemma left_unique (s : U ⊆ D.pool) (p : i ∈ D.active U) (q : j ∈ D.active U)
    (x : D.persists U i t) (z : D.persists U j t) (e : D.left U i=D.left U j) :
    D.label U i=D.label U j := by
  have g := at_time s p x
  have r := at_time s q z
  rw [← e] at r
  have w := g.right_eq r
  unfold label
  rw [same_key x,same_key z,e,w]

lemma stop_time (s : U ⊆ D.pool) (v : V ⊆ U)
    (p : i ∈ D.active U) (q : j ∈ D.active U)
    (e : D.label U i=D.label U j) (ne : D.label V i ≠ D.label V j) :
    ¬ D.persists V i (D.time j) :=
  separated_time (union_subset_union v Subset.rfl) (gap (v.trans s) (active_mono v p)) (gap s p)
    (gap (v.trans s) (active_mono v q)) (gap s q) e ne

lemma straddles (s : U ⊆ D.pool) (v : V ⊆ U)
    (p : i ∈ D.active U) (bad : ¬ D.localEvents U i ⊆ D.localEvents V i)
    (start : D.persists V i t) (finish : D.persists V i u)
    (lo : t ≤ D.time i) (hi : D.time i ≤ u) :
    D.persists U i t ∨ D.persists U i u := by
  obtain ⟨j,hj,b⟩ := not_subset.mp bad
  obtain ⟨q,e⟩ := mem_filter.mp hj
  have ne : D.label V i ≠ D.label V j := fun z =>
    b (mem_filter.mpr ⟨active_mono v q,z.symm⟩)
  have no := stop_time s v p q e.symm ne
  have fg := (same_label s p q e.symm).2.2
  rcases le_total (D.time j) (D.time i) with h|h
  · have m : D.time j < t := lt_of_not_ge fun g => no (restrict_time start (.inr ⟨g,h⟩))
    exact .inl (restrict_time fg (.inr ⟨m.le,lo⟩))
  have m : u < D.time j := lt_of_not_ge fun g => no (restrict_time finish (.inl ⟨h,g⟩))
  exact .inr (restrict_time fg (.inl ⟨hi,m.le⟩))

lemma mark_start (s : U ⊆ D.pool) (v : V ⊆ U)
    (p : i ∈ D.active U) (q : j ∈ D.active V)
    (g : D.label V i=D.label V j) (z : D.persists U i t) (w : D.persists V i t) :
    D.left U i ∈ insert (D.left V j) (D.zone U V j) := by
  have m := active_mono v p
  have a := (same_label (v.trans s) m q g).1
  rw [← a,← zone_eq U (v.trans s) m q g]
  exact starts_inside v (gap (v.trans s) m) (gap s p) z w

end Layout

end GreenGrowth
end

/- # An overlay estimate for two nested samples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

namespace Layout

variable {ι α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout ι α β} {U V : Finset α} {i j h : ι} {t u : ℝ} {a b : α} {k m r : ℕ}

variable {T P : Finset ι} {b : ℕ}

lemma count_boundary (s : U ⊆ D.pool) (v : V ⊆ U)
    (q : j ∈ D.active U) (cost : (D.zone U V j).card ≤ b)
    (sub : T ⊆ D.active U) (common : ∀ i ∈ T, D.label V i=D.label V j)
    (span : ∀ i ∈ T, D.persists U i (D.time j)) :
    (T.image (D.label U)).card ≤ b+1 := by
  let _ : Nonempty ι := ⟨j⟩
  have rep (l) (hl : l ∈ T.image (D.label U)) :
      ∃ i ∈ T, D.label U i=l := mem_image.mp hl
  choose! pick hp e using rep
  apply le_trans _ ((card_insert_le (D.left V j) (D.zone U V j)).trans (Nat.succ_le_succ cost))
  apply card_le_card_of_injOn (fun l => D.left U (pick l))
  · intro l hl
    have m := hp l hl
    exact mark_start s v (sub m) (active_mono v q) (common _ m) (span _ m)
      (same_label (v.trans s) (active_mono v (sub m)) (active_mono v q) (common _ m)).2.2
  intro l hl r hr h
  have a := hp l hl
  have c := hp r hr
  exact (e l hl).symm.trans ((left_unique s (sub a) (sub c) (span _ a) (span _ c) h).trans (e r hr))

lemma count_split_in_label (s : U ⊆ D.pool) (v : V ⊆ U)
    (sub : T ⊆ D.active U)
    (bad : ∀ i ∈ T, ¬ D.localEvents U i ⊆ D.localEvents V i)
    (cost : ∀ i ∈ T, (D.zone U V i).card ≤ b)
    (same : ∀ i ∈ T, ∀ j ∈ T, D.label V i=D.label V j) :
    (T.image (D.label U)).card ≤ 2*(b+1) := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨l,hl,lo⟩ := T.exists_min_image D.time ne
  obtain ⟨r,hr,hi⟩ := T.exists_max_image D.time ne
  let W := fun j => T.filter fun i => D.persists U i (D.time j)
  have size (j) (hj : j ∈ T) : ((W j).image (D.label U)).card ≤ b+1 :=
    count_boundary s v (sub hj) (cost _ hj) ((filter_subset ..).trans sub)
      (fun _ h => same _ (mem_filter.mp h).1 _ hj) (fun _ h => (mem_filter.mp h).2)
  have covers : T ⊆ W l ∪ W r := by
    intro i p
    have h (j) (q : j ∈ T) : D.persists V i (D.time j) :=
      (same_label (v.trans s) (active_mono v (sub p)) (active_mono v (sub q)) (same _ p _ q)).2.2
    exact mem_union.mpr ((straddles s v (sub p) (bad _ p) (h _ hl) (h _ hr) (lo _ p)
      (hi _ p)).imp (fun m => mem_filter.mpr ⟨p,m⟩) (fun m => mem_filter.mpr ⟨p,m⟩))
  apply (card_le_card (image_mono (D.label U) covers)).trans
  rw [image_union,two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (size _ hl) (size _ hr))

theorem count_split (s : U ⊆ D.pool) (v : V ⊆ U)
    (sub : T ⊆ D.active U)
    (bad : ∀ i ∈ T, ¬ D.localEvents U i ⊆ D.localEvents V i)
    (cost : ∀ i ∈ T, (D.zone U V i).card ≤ b) :
    (T.image (D.label U)).card ≤ (codes (V ∪ D.ends)).card*(2*(b+1)) := by
  let W := fun l => (part T (D.label V) l).image (D.label U)
  have cov : T.image (D.label U) ⊆ (codes (V ∪ D.ends)).biUnion W := by
    intro x hx
    obtain ⟨i,p,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨_,label_mem (v.trans s) (active_mono v (sub p)),
      mem_image_of_mem _ (mem_filter.mpr ⟨p,rfl⟩)⟩
  apply (card_le_card cov).trans
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro l _
  exact count_split_in_label s v ((filter_subset ..).trans sub)
    (fun _ h => bad _ (mem_filter.mp h).1) (fun _ h => cost _ (mem_filter.mp h).1)
    (fun _ p _ q => (mem_filter.mp p).2.trans (mem_filter.mp q).2.symm)


end Layout

end GreenGrowth
end

/- # A second moment bound for sets of large size and small pairwise intersections -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

variable {α : Type} {A X Y : Finset α} {Q : Finset (Finset α)} {s k : ℕ}

def membership (Q : Finset (Finset α)) (x : α) := (Q.filter fun X => x ∈ X).card

lemma membership_sum (sub : ∀ X ∈ Q, X ⊆ A) :
    (∑ x ∈ A, membership Q x) = ∑ X ∈ Q, X.card := by
  simp only [membership,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun X h => by rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub X h)]

lemma double_membership (sub : ∀ X ∈ Q, X ⊆ A) :
    (∑ x ∈ A, (membership Q x)^2) = ∑ X ∈ Q, ∑ Y ∈ Q, (X ∩ Y).card := by
  have e (x) : (membership Q x)^2 =
      ∑ X ∈ Q, ∑ Y ∈ Q, if x ∈ X ∩ Y then 1 else 0 := by
    simp only [membership,sq,card_filter,sum_mul,mul_sum,mem_inter]
    apply sum_congr rfl
    intro X _
    apply sum_congr rfl
    intro Y _
    by_cases h : x ∈ X <;> simp [h]
  rw [sum_congr rfl (fun x _ => e x),sum_comm]
  apply sum_congr rfl
  intro X hx
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (inter_subset_left.trans (sub X hx))]

lemma overlaps (sub : ∀ X ∈ Q, X ⊆ A)
    (thin : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → (X ∩ Y).card ≤ k) :
    (∑ X ∈ Q, X.card)^2 ≤ A.card*((∑ X ∈ Q, X.card) + k*Q.card^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => 1) (membership Q)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,membership_sum sub,
    double_membership sub] at cs
  apply cs.trans
  apply Nat.mul_le_mul_left
  have z (X) (hx : X ∈ Q) :
      ∑ Y ∈ Q, (X ∩ Y).card ≤ X.card + Q.card*k := by
    have le (Y) (hy : Y ∈ Q) : (X ∩ Y).card ≤ (if X=Y then X.card else 0) + k := by
      by_cases e : X=Y
      · simp [e]
      simpa [e] using thin X hx Y hy e
    simpa [sum_add_distrib,hx] using sum_le_sum le
  apply (sum_le_sum z).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

/-- Above the square-root scale bounded intersections make the total
number of memberships linear in the ground set. -/
theorem sum_large (sub : ∀ X ∈ Q, X ⊆ A)
    (thin : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → (X ∩ Y).card ≤ k)
    (size : ∀ X ∈ Q, s ≤ X.card) (scale : 2*k*A.card ≤ s^2) :
    ∑ X ∈ Q, X.card ≤ 2*A.card := by
  let M := ∑ X ∈ Q, X.card
  have u : Q.card*s ≤ M := by simpa [M] using (sum_le_sum size)
  have f : 2*A.card*(k*Q.card^2) ≤ M^2 := calc
    _ = Q.card^2*(2*k*A.card) := by ring
    _ ≤ Q.card^2*s^2 := Nat.mul_le_mul_left _ scale
    _ ≤ M^2 := by rw [← mul_pow];exact Nat.pow_le_pow_left u _
  have g : M^2 ≤ A.card*(M+k*Q.card^2) := overlaps sub thin
  change M ≤ 2*A.card
  by_contra! h
  have w := Nat.mul_lt_mul_of_pos_right h (show 0 < M by omega)
  nlinarith only [w,g,f]

end GreenGrowth
end

/- # Charging all the triples on large cubic traces in a single cell -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

variable {A W X Y : Finset P} {s k n m r b : ℕ} {L : Latin} {T G : Finset Triple}
    {F H : Curve}

lemma zeros_order (A : Finset P) (h : F ∣ H) : zerosIn A F ⊆ zerosIn A H := by
  intro x hx
  obtain ⟨a,g⟩ := mem_filter.mp hx
  have p := hit_dvd (p:=x) (q:=x) (r:=x) h ⟨g,g,g⟩
  exact mem_filter.mpr ⟨a,p.1⟩

lemma nine (f : trueCubic F) (h : trueCubic H) (ne : zerosIn W F ≠ zerosIn W H) :
    (zerosIn W F ∩ zerosIn W H).card ≤ 9 := by
  have nd : ¬ F ∣ H := by
    intro d
    have e := f.1.associated_of_dvd h.1 d
    exact ne (Subset.antisymm (zeros_order _ d) (zeros_order _ e.symm.dvd))
  have p := bezout (U:=zerosIn W F ∩ zerosIn W H) f.1 nd
    (fun _ hw => (mem_filter.mp (mem_inter.mp hw).1).2)
    (fun _ hw => (mem_filter.mp (mem_inter.mp hw).2).2)
  rw [h.2,f.2] at p
  exact p

def traces (W : Finset P) (s b : ℕ) :=
  W.powerset.filter fun X => s ≤ X.card ∧ X.card ≤ b ∧ ∃ F, trueCubic F ∧ X=zerosIn W F

lemma trace_sum (scale : 18*W.card ≤ s^2) (b : ℕ) :
    ∑ X ∈ traces W s b, X.card ≤ 2*W.card := by
  apply sum_large (A:=W) (k:=9) (s:=s)
    (fun _ w => mem_powerset.mp (mem_filter.mp w).1) _
    (fun _ w => (mem_filter.mp w).2.1) scale
  intro X hx Y hy ne
  obtain ⟨F,u,rfl⟩ := (mem_filter.mp hx).2.2.2
  obtain ⟨H,v,rfl⟩ := (mem_filter.mp hy).2.2.2
  convert! nine u v ne using 2
  ext x
  simp only [mem_inter]

def carried (t : Triple) (F : Curve) :=
  GreenRecords.hit F t.1 t.2.1 t.2.2

def localCubic (W : Finset P) (s : ℕ) (t : Triple) : Prop :=
  ∃ F, trueCubic F ∧ carried t F ∧ s ≤ (zerosIn W F).card

lemma charge_traces (l : T ⊆ L.T) (sup : supported G W) (sub : G ⊆ T)
    (scale : 18*W.card ≤ s^2)
    (h : ∀ t ∈ G, ∃ F, trueCubic F ∧ carried t F ∧ s ≤ (zerosIn W F).card ∧
        (zerosIn W F).card ≤ b) :
    G.card ≤ 2*W.card*b := by
  have cover : G ⊆ (traces W s b).biUnion (internalRecords T) := by
    intro t ht
    obtain ⟨F,u,⟨x,y,z⟩,lo,hi⟩ := h _ ht
    have a : zerosIn W F ∈ traces W s b :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),lo,hi,F,u,rfl⟩
    obtain ⟨p,q,r⟩ := sup _ ht
    exact mem_biUnion.mpr ⟨_,a,mem_filter.mpr ⟨sub ht,mem_filter.mpr ⟨p,x⟩,
      mem_filter.mpr ⟨q,y⟩,mem_filter.mpr ⟨r,z⟩⟩⟩
  have cost (X) (hx : X ∈ traces W s b) : (internalRecords T X).card ≤ X.card*b := by
    have z : supported (internalRecords T X) X := fun _ h => (mem_filter.mp h).2
    have a := sup_count ((filter_subset ..).trans l) z
    rw [sq] at a
    exact a.trans (Nat.mul_le_mul_left _ (mem_filter.mp hx).2.2.1)
  apply (card_le_card cover).trans
  apply (card_biUnion_le.trans (sum_le_sum cost)).trans
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (trace_sum scale b)

end GreenGrowth
end

/- # Which ground marks occur in one trapezoid? -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

variable {A W X Y : Finset P} {s k n m r b : ℕ} {L : Latin} {T G : Finset Triple}
    {F H : Curve}

def marksOf (T : Finset Triple) : Finset P :=
  (T.image Prod.fst) ∪ (T.image fun x => x.2.1) ∪ (T.image fun x => x.2.2)

lemma support_self (T : Finset Triple) : supported T (marksOf T) := by
  intro t ht
  exact ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ht)),
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ht)),
    mem_union_right _ (mem_image_of_mem _ ht)⟩

lemma marks_le (sup : supported T W) : marksOf T ⊆ W :=
  union_subset (union_subset (image_subset_iff.mpr (fun _ z => (sup _ z).1))
    (image_subset_iff.mpr (fun _ z => (sup _ z).2.1)))
    (image_subset_iff.mpr (fun _ z => (sup _ z).2.2))

lemma marks_mono (s : T ⊆ G) : marksOf T ⊆ marksOf G :=
  marks_le fun _ h => support_self G _ (s h)

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

def points (D : Layout Triple α β) (U : Finset α) (i : Triple) :=
  marksOf (D.localEvents U i)

structure Realized (D : Layout Triple α β) (A : Finset P) (L : Latin) : Prop where
  size : D.pool.card=A.card
  sub : D.events ⊆ L.T
  sup : supported D.events A
  zone_bound : ∀ {U i}, U ⊆ D.pool → i ∈ D.active U →
    (D.points U i).card ≤ (D.zone D.pool U i).card

omit [Nonempty α] in
lemma in_table (h : i ∈ D.active U) : i ∈ D.events := (mem_filter.mp h).1

lemma local_sub (D : Layout Triple α β) (U : Finset α) (i : Triple) :
    D.localEvents U i ⊆ D.events := fun _ h => in_table (mem_filter.mp h).1

lemma Realized.local_small (p : D.Realized A L) (U : Finset α) (i : Triple) :
    D.points U i ⊆ A := marks_le fun _ h => p.sup _ (local_sub _ _ _ h)

lemma Realized.count (p : D.Realized A L) : D.events.card ≤ A.card^2 :=
  sup_count p.sub p.sup

lemma Realized.local_count (p : D.Realized A L) (U : Finset α) (i : Triple) :
    (D.localEvents U i).card ≤ (D.points U i).card^2 :=
  sup_count ((local_sub _ _ _).trans p.sub) (support_self _)

lemma points_eq (e : D.label U i=D.label U j) : D.points U i=D.points U j :=
  congrArg marksOf (local_eq e)

lemma contact (hi : i ∈ D.active U) : i.1 ∈ D.points U i ∧ i.2.1 ∈ D.points U i ∧
    i.2.2 ∈ D.points U i := support_self _ i (in_local hi)

end Layout

end GreenGrowth
end

/- # Counting the fine records lost to split gaps or to small cubic traces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

/-- Records on some irreducible cubic using at least s of their cell's
own marks. Any such cubic is allowed for each individual record. -/
def live (D : Layout Triple α β) (U : Finset α) (m s : ℕ) :=
  (D.active U).filter fun i => (D.points U i).card ≤ m ∧ localCubic (D.points U i) s i

def excess (D : Layout Triple α β) (U V : Finset α) (m : ℕ) :=
  D.events.filter fun i => m < (D.zone U V i).card

lemma split_cost (p : D.Realized A L) (us : U ⊆ D.pool) (v : V ⊆ U)
    (sub : T ⊆ D.live U m s)
    (bad : ∀ i ∈ T, ¬ D.localEvents U i ⊆ D.localEvents V i)
    (small : ∀ i ∈ T, (D.zone U V i).card ≤ l) :
    T.card ≤ (codes (V ∪ D.ends)).card*(2*(l+1))*m^2 := by
  have a : T ⊆ D.active U := sub.trans (filter_subset ..)
  apply le_trans _ (Nat.mul_le_mul_right _ (count_split us v a bad small))
  apply part_le_image
  intro i hi
  have t : part T (D.label U) (D.label U i) ⊆ D.localEvents U i := filter_subset_filter _ a
  exact (card_le_card t).trans ((p.local_count U i).trans
    (Nat.pow_le_pow_left (mem_filter.mp (sub hi)).2.1 2))

lemma weak_cost (p : D.Realized A L) (v : V ⊆ D.pool)
    (sub : T ⊆ D.active V) (scale : 18*m ≤ s^2)
    (small : ∀ i ∈ T, (D.points V i).card ≤ m)
    (rich : ∀ i ∈ T, localCubic (D.points V i) s i)
    (weak : ∀ i ∈ T, ¬ localCubic (D.points V i) b i) :
    T.card ≤ (codes (V ∪ D.ends)).card*(2*m*b) := by
  have sz : (T.image (D.label V)).card ≤ (codes (V ∪ D.ends)).card :=
    card_le_card (image_subset_iff.mpr fun _ w => label_mem v (sub w))
  apply le_trans _ (Nat.mul_le_mul_right _ sz)
  apply part_le_image
  intro i hi
  let G := part T (D.label V) (D.label V i)
  have st : G ⊆ T := filter_subset ..
  have r : G ⊆ D.localEvents V i := filter_subset_filter _ sub
  have sup : supported G (D.points V i) := fun j h => support_self _ j (r h)
  apply le_trans _ (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (small _ hi)))
  apply charge_traces p.sub sup (r.trans (local_sub _ _ _)) ((Nat.mul_le_mul_left 18 (small _ hi)).trans scale)
  intro j hj
  rw [← points_eq (mem_filter.mp hj).2]
  obtain ⟨F,u,t,h⟩ := rich j (st hj)
  refine ⟨F,u,t,h,?_⟩
  by_contra! e
  exact weak j (st hj) ⟨F,u,t,e.le⟩

lemma monotone_cubic (sub : X ⊆ W) (h : localCubic X s i) : localCubic W s i := by
  obtain ⟨F,u,t,h⟩ := h
  exact ⟨F,u,t,h.trans (card_le_card (filter_subset_filter _ sub))⟩

end Layout

end GreenGrowth
end

/- # Transfer cubic triples to a larger scale and handle the largest scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

/-- Deterministic transfer between nested samples. Two excess terms
will be small on average. All other errors are bounded uniformly. -/
theorem transition (p : D.Realized A L) (us : U ⊆ D.pool) (v : V ⊆ U)
    (scale : 18*n ≤ s^2) (m l b : ℕ) :
    (D.live U m s).card ≤ (D.live V n b).card +
      ((D.excess D.pool V n).card+(D.excess U V l).card) +
      ((codes (V ∪ D.ends)).card*(2*(l+1))*m^2 + (codes (V ∪ D.ends)).card*(2*n*b)) := by
  let R := (D.live U m s).filter fun i => (D.zone U V i).card ≤ l ∧
    ¬ D.localEvents U i ⊆ D.localEvents V i
  let S := (D.active V).filter fun i => (D.points V i).card ≤ n ∧
    localCubic (D.points V i) s i ∧ ¬ localCubic (D.points V i) b i
  have cover : D.live U m s ⊆ (D.live V n b ∪ (D.excess D.pool V n ∪ D.excess U V l)) ∪
      (R ∪ S) := by
    intro i hi
    obtain ⟨a,_,f⟩ := mem_filter.mp hi
    have q := active_mono v a
    by_cases w : n < (D.zone D.pool V i).card
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨in_table q,w⟩)))
    by_cases z : l < (D.zone U V i).card
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_filter.mpr ⟨in_table q,z⟩)))
    by_cases h : D.localEvents U i ⊆ D.localEvents V i
    · have c := (p.zone_bound (v.trans us) q).trans (le_of_not_gt w)
      by_cases good : localCubic (D.points V i) b i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨q,c,good⟩))
      exact mem_union_right _ (mem_union_right _
        (mem_filter.mpr ⟨q,c,monotone_cubic (marks_mono h) f,good⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,le_of_not_gt z,h⟩))
  apply (card_le_card cover).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · exact (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · exact split_cost p us v (filter_subset ..) (fun _ q => (mem_filter.mp q).2.2)
      (fun _ q => (mem_filter.mp q).2.1)
  exact weak_cost p (v.trans us) (filter_subset ..) scale (fun _ q => (mem_filter.mp q).2.1)
    (fun _ q => (mem_filter.mp q).2.2.1) (fun _ q => (mem_filter.mp q).2.2.2)

lemma top_count (p : D.Realized A L) (scale : 18*A.card ≤ s^2)
    (big : ∀ F, trueCubic F → (zerosIn A F).card ≤ b) (U : Finset α) (m : ℕ) :
    (D.live U m s).card ≤ 2*A.card*b := by
  have sub : D.live U m s ⊆ D.events := (filter_subset ..).trans (filter_subset ..)
  apply charge_traces p.sub (fun _ h => p.sup _ (sub h)) sub scale
  intro i hi
  obtain ⟨F,u,t,h⟩ := monotone_cubic (p.local_small U i) (mem_filter.mp hi).2.2
  exact ⟨F,u,t,h,big _ u⟩


end Layout

end GreenGrowth
end

/- # Uniform averaging over a subset of a uniform sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

variable {α β : Type} {A : Finset α} {s t : ℕ} {a b : ℕ}

/-- Integer formulation of an upper bound on the uniform mean. -/
def Below (A : Finset α) (f : α → ℕ) (b : ℕ) :=
  ∑ x ∈ A, f x ≤ b*A.card

lemma Below.mono {f g : α → ℕ} (u : Below A g b)
    (w : ∀ x ∈ A, f x ≤ g x) : Below A f b := (sum_le_sum w).trans u

lemma Below.add {f g : α → ℕ} (u : Below A f a) (v : Below A g b) :
    Below A (fun x => f x + g x) (a+b) := by
  unfold Below
  rw [sum_add_distrib,add_mul]
  exact Nat.add_le_add u v

lemma Below.fixed {f : α → ℕ} (p : ∀ x ∈ A, f x ≤ b) : Below A f b := by
  unfold Below
  rw [mul_comm]
  exact sum_le_card_nsmul _ _ _ p

lemma Below.reduce {f : α → ℕ} (u : Below A f a) (q : a ≤ b) : Below A f b :=
  le_trans u (Nat.mul_le_mul_right _ q)

lemma sub_averages (A : Finset α) (h : t ≤ s) (f : Finset α → ℕ) :
    (∑ U ∈ powersetCard s A, ∑ V ∈ powersetCard t U, f V) =
      (A.card-t).choose (s-t) * ∑ V ∈ powersetCard t A, f V := by
  have eq (U : Finset α) (hu : U ∈ powersetCard s A) :
      powersetCard t U=(powersetCard t A).filter fun V => V ⊆ U := by
    ext V
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun p => ⟨⟨p.1.trans (mem_powersetCard.mp hu).1,p.2⟩,p.1⟩,
      fun p => ⟨p.2,p.1.2⟩⟩
  have move (U : Finset α) (hu : U ∈ powersetCard s A) :
      (∑ V ∈ powersetCard t U, f V) = ∑ V ∈ powersetCard t A, if V ⊆ U then f V else 0 := by
    rw [eq U hu,sum_filter]
  rw [sum_congr rfl move,sum_comm,mul_sum]
  apply sum_congr rfl
  intro V hv
  obtain ⟨st,c⟩ := mem_powersetCard.mp hv
  rw [← sum_filter,sum_const,smul_eq_mul,card_filter_powersetCard_subset V A s st (c.trans_le h),c]

lemma Below.nested {f : Finset α → ℕ} (p : Below (powersetCard t A) f b) (h : t ≤ s) :
    Below (powersetCard s A) (fun U => ∑ V ∈ powersetCard t U, f V) (b*s.choose t) := by
  unfold Below
  rw [sub_averages A h f]
  apply (Nat.mul_le_mul_left _ p).trans
  have eq := sub_averages A h (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  have l (U) (hu : U ∈ powersetCard s A) : (powersetCard t U).card=s.choose t :=
    (card_powersetCard ..).trans (congrArg (fun x => Nat.choose x t) (mem_powersetCard.mp hu).2)
  rw [sum_congr rfl l,sum_const,smul_eq_mul] at eq
  rw [mul_left_comm,← eq]
  exact le_of_eq (by ring)

end GreenGrowth
end

/- # Moving a bound from an inner sample to the outer one -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

variable {α β : Type} {A : Finset α} {s t : ℕ} {a b : ℕ}

lemma Below.exchange {f g : Finset α → ℕ} {j : Finset α → Finset α → ℕ}
    (h : t ≤ s)
    (u : Below (powersetCard t A) g a)
    (v : ∀ U ∈ powersetCard s A, Below (powersetCard t U) (j U) b)
    (step : ∀ U ∈ powersetCard s A, ∀ V ∈ powersetCard t U, f U ≤ g V + j U V) :
    Below (powersetCard s A) f (a+b) := by
  have n (U) (w : U ∈ powersetCard s A) : (powersetCard t U).card=s.choose t :=
    (card_powersetCard ..).trans (congrArg (fun x => Nat.choose x t) (mem_powersetCard.mp w).2)
  have cond : Below (powersetCard s A) (fun U => ∑ V ∈ powersetCard t U, j U V) (b*s.choose t) :=
    Below.fixed fun U w => by rw [← n _ w];exact v _ w
  have total : Below (powersetCard s A) (fun U => f U * s.choose t)
      (a*s.choose t+b*s.choose t) := by
    apply ((u.nested h).add cond).mono
    intro U w
    rw [← sum_add_distrib,← n _ w,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum (step U w)
  unfold Below at total ⊢
  rw [← sum_mul,← add_mul,mul_right_comm (a+b)] at total
  exact Nat.le_of_mul_le_mul_right total (Nat.choose_pos h)

lemma Below.taper {f : α → ℕ} (u : Below A (fun x => s*f x) (s*a+b))
    (p : 0 < s) (h : t ≤ s) : Below A (fun x => t*f x) (t*a+b) := by
  unfold Below at *
  rw [← mul_sum] at u ⊢
  apply Nat.le_of_mul_le_mul_left _ p
  nlinarith only [Nat.mul_le_mul_left t u,Nat.mul_le_mul_right (b*A.card) h]

lemma Below.scale {f : α → ℕ} (u : Below A f a) (b : ℕ) :
    Below A (fun x => b*f x) (b*a) := by
  unfold Below
  rw [← mul_sum,mul_assoc]
  exact Nat.mul_le_mul_left b u

lemma Below.split {f : α → ℕ} (u : Below A (fun x => (2*s)*f x) ((2*s)*a+2*b)) :
    Below A (fun x => s*f x) (s*a+b) := by
  unfold Below at *
  rw [← mul_sum] at u ⊢
  nlinarith only [u]

lemma Below.reverse {f : α → ℕ} (u : Below A (fun x => s*f x) (s*a+b))
    (ne : A.Nonempty) (hf : ∀ x ∈ A, t ≤ f x) : s*t ≤ s*a+b := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  apply le_trans _ u
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ w => Nat.mul_le_mul_left _ (hf _ w)

end GreenGrowth
end

/- # Counting the events whose conflict lists are unusually long -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

omit [Nonempty α] in
lemma tail_event (D : Layout Triple α β) (i : Triple) (hp : 0 < m)
    (bound : U.card ≤ (s+1)*m) (r : ℕ) :
    r*((powersetCard s U).filter fun V => r*m < (D.zone U V i).card).card ≤
    4*(powersetCard s U).card := by
  let Q := powersetCard s U
  let w (V) := (D.zone U V i).card
  let H := Q.filter fun V => r*m < w V
  have g : H.card*(r*m) ≤ ∑ V ∈ Q, w V := calc
    _ = ∑ _ ∈ H, r*m := by simp
    _ ≤ ∑ V ∈ H, w V := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have f : (s+1)*(H.card*(r*m)) ≤ 4*(U.card*Q.card) :=
    (Nat.mul_le_mul_left _ g).trans (expected D.sweep U D.ends (D.time i) (D.level i) s)
  change r*H.card ≤ 4*Q.card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (s+1)*m by positivity)
  nlinarith only [f,Nat.mul_le_mul_right Q.card bound]

lemma excess_mean (p : D.Realized A L) (hp : 0 < m) (bound : U.card ≤ (s+1)*m) (r : ℕ) :
    Below (powersetCard s U) (fun V => r*(D.excess U V (r*m)).card) (4*A.card^2) := by
  let Q := powersetCard s U
  have eq : (∑ V ∈ Q, (D.excess U V (r*m)).card) =
      ∑ i ∈ D.events, (Q.filter fun V => r*m < (D.zone U V i).card).card := by
    simp only [excess,card_filter]
    exact sum_comm
  unfold Below
  rw [← mul_sum,eq,mul_sum]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => tail_event D i hp bound r)).trans
  apply (Nat.mul_le_mul_right _ p.count).trans
  exact le_of_eq (by ring)

lemma excess_weaker (p : D.Realized A L) (hp : 0 < m) (bound : U.card ≤ (s+1)*m) (h : k ≤ r) :
    Below (powersetCard s U) (fun V => k*(D.excess U V (r*m)).card) (4*A.card^2) :=
  (excess_mean p hp bound r).mono fun _ _ => Nat.mul_le_mul_right _ h

end Layout

end GreenGrowth
end

/- # A summable loss at successive scales -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

variable {n r t c : ℕ}

/-- We move from m=r¹² to M=(r floor(√r))¹². Allowing width r*m
and requiring at least r¹⁰ marks leaves room for both kinds of losses. -/
def sizeAt (r : ℕ) := r^12
def window (r : ℕ) := r*sizeAt r
def threshold (r : ℕ) := r^10
def ratio (t : ℕ) := t^12

lemma size_mul (r t : ℕ) : sizeAt (r*t)=sizeAt r*ratio t := mul_pow ..

lemma rate (r : ℕ) (g : 400 ≤ r) :
    20 ≤ r.sqrt ∧ 2*r ≤ r*r.sqrt ∧
    18*window (r*r.sqrt) ≤ (threshold r)^2 ∧ r^4 ≤ r.sqrt^11 := by
  let t := r.sqrt
  have large : 20 ≤ t := Nat.le_sqrt.mpr g
  have climb : 2*r ≤ r*t := by rw [mul_comm];exact Nat.mul_le_mul_left _ (by omega)
  have st : t^2 ≤ r := Nat.sqrt_le' _
  have low : 18*t ≤ r := (Nat.mul_le_mul_right _ (show 18 ≤ t by omega)).trans (by rwa [← sq])
  have hi : r ≤ 2*t^2 := by
    have e : r < (t+1)^2 := Nat.lt_succ_sqrt' r
    nlinarith
  refine ⟨large,climb,?_,?_⟩
  · change 18*(r*t*(r*t)^12) ≤ (r^10)^2
    calc
      _ = r^13*((18*t)*(t^2)^6) := by ring
      _ ≤ r^13*(r*r^6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul low (Nat.pow_le_pow_left st _))
      _ = _ := by ring
  change r^4 ≤ t^11
  calc
    _ ≤ (2*t^2)^4 := Nat.pow_le_pow_left hi _
    _ = 16*t^8 := by ring
    _ ≤ t^3*t^8 := Nat.mul_le_mul_right _ ((show 16 ≤ 20^3 by decide).trans (Nat.pow_le_pow_left large _))
    _ = _ := by ring

lemma next_cost (rp : 0 < r) (tp : 2 ≤ t) (f : r^4 ≤ t^11) :
    2*r*(2*(r*t*ratio t+1))*(window r)^2 ≤ 8*(sizeAt (r*t))^2 := by
  have pos : 0 < t := by omega
  have le : 1 ≤ r*t*ratio t := Nat.mul_pos (Nat.mul_pos rp pos) (pow_pos pos _)
  calc
    _ ≤ 2*r*(2*(r*t*ratio t+r*t*ratio t))*(window r)^2 := by gcongr
    _ = 8*(r^4)*(t*ratio t)*(sizeAt r)^2 := by unfold window;ring
    _ ≤ 8*(t^11)*(t*ratio t)*(sizeAt r)^2 := by gcongr
    _ = _ := by rw [size_mul];unfold ratio;ring

lemma trace_cost (le : r ≤ t) :
    2*r*(2*window t*threshold t) ≤ 4*(sizeAt t)^2 := by
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans
    (le_of_eq (by unfold window threshold sizeAt;ring))

lemma error_cost (g : 400 ≤ r) (e : sizeAt (r*r.sqrt)^2*c ≤ 24*n^2) :
    2*r*(c*(2*(r*r.sqrt*ratio r.sqrt+1))*(window r)^2+
      c*(2*window (r*r.sqrt)*threshold (r*r.sqrt))) ≤ 288*n^2 := by
  obtain ⟨l,u,_,f⟩ := rate _ g
  have h := next_cost (r:=r) (by omega) (by omega) f
  have i := trace_cost (t:=r*r.sqrt) (show r ≤ r*r.sqrt by omega)
  nlinarith only [Nat.mul_le_mul_left c h,Nat.mul_le_mul_left c i,e]

end GreenGrowth
end

/- # Deterministic transfer at the selected sample sizes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

def countAt (n r : ℕ) := n / sizeAt r

lemma count_bound {r n : ℕ} (p : 0 < r) : n ≤ (countAt n r+1)*sizeAt r := by
  have h := Nat.mod_lt n (show 0 < sizeAt r from pow_pos p _)
  have f := Nat.div_add_mod n (sizeAt r)
  unfold countAt
  rw [add_mul,one_mul,mul_comm (n/_)]
  omega

lemma nesting {r n : ℕ} (g : 400 ≤ r) :
    countAt n (r*r.sqrt) ≤ countAt n r ∧
    countAt n r ≤ (countAt n (r*r.sqrt)+1)*ratio r.sqrt := by
  obtain ⟨l,u,_⟩ := rate _ g
  have p : 0 < r := by omega
  have q : 0 < r*r.sqrt := by omega
  have h : countAt n (r*r.sqrt)=countAt n r / ratio r.sqrt := by
    unfold countAt
    rw [size_mul,Nat.div_div_eq_div_mul]
  refine ⟨h.trans_le (Nat.div_le_self ..),?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < sizeAt r from pow_pos p _)
  apply (Nat.mul_div_le n (sizeAt r)).trans
  apply (count_bound q).trans
  rw [size_mul]
  exact le_of_eq (by ring)

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

def liveCount (D : Layout Triple α β) (r : ℕ) (U : Finset α) :=
  (D.live U (window r) (threshold r)).card

def firstLoss (D : Layout Triple α β) (r : ℕ) (V : Finset α) :=
  (D.excess D.pool V (window (r*r.sqrt))).card

def secondLoss (D : Layout Triple α β) (r : ℕ) (U V : Finset α) :=
  (D.excess U V (r*r.sqrt*ratio r.sqrt)).card

lemma scaled_transfer (p : D.Realized A L) (g : 400 ≤ r)
    (ma : sizeAt (r*r.sqrt) ≤ A.card)
    (us : U ⊆ D.pool) (v : V ⊆ U) (num : V.card=countAt A.card (r*r.sqrt)) :
    2*r*D.liveCount r U ≤
      (2*r*D.liveCount (r*r.sqrt) V+2*r*D.firstLoss r V) +
      (2*r*D.secondLoss r U V + 288*A.card^2) := by
  have cap : sizeAt (r*r.sqrt)^2*(codes (V ∪ D.ends)).card ≤ 24*A.card^2 := by
    rw [← p.size] at num ma ⊢
    exact codes_bound D.height (by rw [num];exact Nat.mul_div_le ..) ma
  have cost := error_cost g cap
  obtain ⟨_,_,top,_⟩ := rate _ g
  have bound := transition p us v top (window r) (r*r.sqrt*ratio r.sqrt) (threshold (r*r.sqrt))
  unfold liveCount firstLoss secondLoss
  rw [← add_assoc]
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [mul_add]
  exact Nat.add_le_add (by ring_nf;exact le_rfl) cost

end Layout

end GreenGrowth
end

/- # An inverse theorem for the average over nested sampling scales -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

/-- Largest-scale bound plus the accumulated exceptional records. -/
def estimate (D : Layout Triple α β) (n b r : ℕ) :=
  Below (powersetCard (countAt n r) D.pool) (fun U => r*D.liveCount r U)
    (r*(2*n*b)+296*n^2)

lemma start_estimate (p : D.Realized A L) (g : 400 ≤ r)
    (last : A.card < sizeAt (r*r.sqrt)) (big : ∀ F, trueCubic F → (zerosIn A F).card ≤ b) :
    D.estimate A.card b r := by
  obtain ⟨_,u,f,_⟩ := rate _ g
  have large : A.card ≤ window (r*r.sqrt) :=
    last.le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have top := top_count p ((Nat.mul_le_mul_left 18 large).trans f) big
  apply Below.fixed
  intro U _
  exact (Nat.mul_le_mul_left _ (top U (window r))).trans (Nat.le_add_right ..)

lemma lift_estimate (p : D.Realized A L) (g : 400 ≤ r)
    (ma : sizeAt (r*r.sqrt) ≤ A.card)
    (coarse : D.estimate A.card b (r*r.sqrt)) : D.estimate A.card b r := by
  obtain ⟨l,u,_⟩ := rate _ g
  obtain ⟨v,h⟩ := nesting (n:=A.card) g
  have q : 0 < r*r.sqrt := by omega
  have a : D.pool.card ≤ (countAt A.card (r*r.sqrt)+1)*sizeAt (r*r.sqrt) :=
    p.size.trans_le (count_bound q)
  have f : Below (powersetCard (countAt A.card (r*r.sqrt)) D.pool)
      (fun V => 2*r*D.firstLoss r V) (4*A.card^2) := excess_weaker p (pow_pos q 12) a u
  have c (U) (w : U ∈ powersetCard (countAt A.card r) D.pool) :
      Below (powersetCard (countAt A.card (r*r.sqrt)) U)
        (fun V => 2*r*D.secondLoss r U V + 288*A.card^2) (4*A.card^2+288*A.card^2) := by
    apply Below.add _ (Below.fixed fun _ _ => le_rfl)
    have z : U.card ≤ (countAt A.card (r*r.sqrt)+1)*ratio r.sqrt :=
      (mem_powersetCard.mp w).2.trans_le h
    exact excess_weaker p (show 0 < ratio r.sqrt from pow_pos (by omega) _) z u
  unfold estimate at coarse ⊢
  apply Below.split
  have e := (coarse.taper q u).add f
  apply Below.reduce (Below.exchange (f:=fun U => 2*r*D.liveCount r U) v e c ?_)
  · exact le_of_eq (by ring)
  intro U hu V hV
  obtain ⟨vs,k⟩ := mem_powersetCard.mp hV
  exact scaled_transfer p g ma (mem_powersetCard.mp hu).1 vs k

/-- Average over samples of size floor(n/r¹²). For any r ≥ 400,
there are at most 2nb + 296 n²/r live records on average, if no
irreducible cubic contains more than b marks of the whole sample. -/
theorem mean_bound (p : D.Realized A L)
    (big : ∀ F, trueCubic F → (zerosIn A F).card ≤ b)
    (r : ℕ) (g : 400 ≤ r) : D.estimate A.card b r := by
  by_cases e : sizeAt (r*r.sqrt) ≤ A.card
  · have climb := (rate r g).2.1
    exact lift_estimate p g e (mean_bound p big (r*r.sqrt) (by omega))
  exact start_estimate p g (lt_of_not_ge e) big
termination_by A.card-r
decreasing_by
  have h : r*r.sqrt ≤ sizeAt (r*r.sqrt) :=
    Nat.le_self_pow (by decide : 12 ≠ 0) _
  omega


end Layout

end GreenGrowth
end

/- # Application to the ordered sweep of an arbitrary plane table -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

lemma cover_zone (s : U ⊆ D.pool) (p : i ∈ D.active U)
    (a : j ∈ D.localEvents U i) :
    (D.site j).carrier ⊆ D.zone D.pool U i := by
  obtain ⟨q,e⟩ := mem_filter.mp a
  exact common_carrier (anchor_clear s p) (anchor_clear s q)
    (D.prepared j (in_table q)).sub e.symm

lemma realized (L : Latin) (sub : D.events ⊆ L.T)
    (sup : supported D.events A) (n : D.pool.card=A.card)
    (f : P → α) (inj : Function.Injective f)
    (take : ∀ i ∈ D.events, f i.1 ∈ (D.site i).carrier ∧ f i.2.1 ∈ (D.site i).carrier ∧
      f i.2.2 ∈ (D.site i).carrier) : D.Realized A L := by
  refine ⟨n,sub,sup,?_⟩
  intro U i us hi
  let W := A.filter fun x => f x ∈ D.zone D.pool U i
  have contains : supported (D.localEvents U i) W := by
    intro j hj
    have e := local_sub D U i hj
    obtain ⟨x,y,z⟩ := sup _ e
    obtain ⟨a,b,c⟩ := take _ e
    have r := cover_zone us hi hj
    exact ⟨mem_filter.mpr ⟨x,r a⟩,mem_filter.mpr ⟨y,r b⟩,mem_filter.mpr ⟨z,r c⟩⟩
  exact (card_le_card (marks_le contains)).trans
    (card_le_card_of_injOn f (fun _ hw => (mem_filter.mp hw).2) inj.injOn)

end Layout

abbrev PlaneLayout := Layout Triple (Ext P) (Ext (ℝ ×ₗ (ℝ ×ₗ ℝ)))

variable {A : Finset P} {k : ℕ} {L : Latin} {T : Finset Triple} {θ : ℝ}

def plane (o : Planar A k L) (sub : T ⊆ L.T) (θ : ℝ) : PlaneLayout where
  sweep := (dualSweep θ).bottom.top
  pool := A.image marked
  ends := ends P
  height := ends_size _
  events := T
  site := eventAt A θ
  bound := 4*k
  prepared := by
    intro i hi
    have q := ties.prepared (A:=A) (filter_subset ..) (Nat.mul_le_mul_left 4
      (row_small o θ (meetAt θ i) i.1)) (row_ties θ (meetAt θ i) (valid_all o (sub hi)).1)
    convert! q using 3

theorem plane_realized (o : Planar A k L) (sub : T ⊆ L.T)
    (inj : Set.InjOn (horiz θ) (↑A : Set P)) : (plane o sub θ).Realized A L := by
  refine Layout.realized L sub (triples.of_table o sub).support
    (card_image_of_injective A marked_inj) marked marked_inj ?_
  intro i hi
  obtain ⟨x,y,z⟩ := in_row o inj (sub hi)
  have f (p) (hp : p ∈ pointRow A θ i) : marked p ∈ ((plane o sub θ).site i).carrier := by
    have a := mem_image_of_mem marked hp
    change marked p ∈ (eventAt A θ i).carrier
    unfold eventAt encounter
    convert! a using 4
  exact ⟨f _ x,f _ y,f _ z⟩


end GreenGrowth
end

/- # A square-root test in the first pair of scales -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks

variable {n r t c : ℕ}

/-- Only the first refinement needs to start from a square-root
threshold. It uses a fixed ratio of scales depending on the error. -/
def cutoff (r t : ℕ) := r^8*t^6

lemma cutoff_bound (r t : ℕ) (g : 400 ≤ r) :
    18*(r*sizeAt (r*t)) ≤ (cutoff r t)^2 := by
  calc
    _ = 18*(r^13*t^12) := by unfold sizeAt;ring
    _ ≤ r^3*(r^13*t^12) := Nat.mul_le_mul_right _
      ((show 18 ≤ 400^3 by decide).trans (Nat.pow_le_pow_left g _))
    _ = _ := by unfold cutoff;ring

lemma cutoff_split (g : 400 ≤ r) (t : ℕ) :
    r*(2*(r*ratio r+1))*(16*sizeAt t)^2 ≤ (sizeAt (r*t))^2 := by
  have p : 0 < r := by omega
  have a : 1 ≤ r*ratio r := Nat.mul_pos p (pow_pos p _)
  have f : 1024 ≤ r^10 := (show 1024 ≤ 400^10 by decide).trans (Nat.pow_le_pow_left g _)
  calc
    _ ≤ r*(2*(r*ratio r+r*ratio r))*(16*sizeAt t)^2 := by gcongr
    _ = 1024*(r^14*t^24) := by unfold ratio sizeAt;ring
    _ ≤ r^10*(r^14*t^24) := Nat.mul_le_mul_right _ f
    _ = _ := by unfold sizeAt;ring

lemma cutoff_cost (g : 400 ≤ r) (w : 0 < t)
    (e : sizeAt (r*t)^2*c ≤ 24*n^2) :
    r*(c*(2*(r*ratio r+1))*(16*sizeAt t)^2+
      c*(2*(r*sizeAt (r*t))*threshold (r*t))) ≤ 72*n^2 := by
  have h := cutoff_split g t
  have i : r*(2*(r*sizeAt (r*t))*threshold (r*t)) ≤ 2*(sizeAt (r*t))^2 := by
    calc
      _ = 2*r^2*(sizeAt (r*t)*threshold (r*t)) := by ring
      _ ≤ 2*(r*t)^2*(sizeAt (r*t)*threshold (r*t)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ w) _))
      _ = _ := by unfold threshold sizeAt;ring
  nlinarith only [Nat.mul_le_mul_left c h,Nat.mul_le_mul_left c i,e]

lemma cutoff_counts (r t n : ℕ) (g : 0 < r) (w : 0 < t) :
    countAt n (r*t) ≤ countAt n t ∧ countAt n t ≤ (countAt n (r*t)+1)*ratio r := by
  rw [mul_comm r]
  have h : countAt n (t*r)=countAt n t / ratio r := by
    unfold countAt
    rw [size_mul,Nat.div_div_eq_div_mul]
  refine ⟨h.trans_le (Nat.div_le_self ..),?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < sizeAt t from pow_pos w _)
  apply (Nat.mul_div_le n (sizeAt t)).trans
  apply (count_bound (Nat.mul_pos w g)).trans
  rw [size_mul]
  exact le_of_eq (by ring)

end GreenGrowth
end

/- # An averaged inverse theorem at the square-root threshold -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

variable {t C : ℕ}

def localRich (D : Layout Triple α β) (r t : ℕ) (U : Finset α) :=
  D.live U (16*sizeAt t) (cutoff r t)

lemma first_transfer (p : D.Realized A L) (g : 400 ≤ r) (w : 0 < t)
    (ma : sizeAt (r*t) ≤ A.card)
    (us : U ⊆ D.pool) (v : V ⊆ U) (num : V.card=countAt A.card (r*t)) :
    r*(D.localRich r t U).card ≤
      (r*D.liveCount (r*t) V+r*(D.excess D.pool V (r*sizeAt (r*t))).card) +
      (r*(D.excess U V (r*ratio r)).card + 72*A.card^2) := by
  have cap : sizeAt (r*t)^2*(codes (V ∪ D.ends)).card ≤ 24*A.card^2 := by
    rw [← p.size] at num ma ⊢
    exact codes_bound D.height (by rw [num];exact Nat.mul_div_le ..) ma
  have cost := cutoff_cost g w cap
  have next := transition p us v (cutoff_bound r t g) (16*sizeAt t) (r*ratio r) (threshold (r*t))
  have sub : D.live V (r*sizeAt (r*t)) (threshold (r*t)) ⊆ D.live V (window (r*t)) (threshold (r*t)) := by
    intro i hi
    obtain ⟨e,b,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨e,b.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ w)),c⟩
  apply (Nat.mul_le_mul_left r next).trans
  rw [← add_assoc _ _ (72*A.card^2),mul_add]
  apply Nat.add_le_add _ cost
  rw [mul_add,mul_add,← add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card sub)) _) _

theorem square_mean (p : D.Realized A L)
    (big : ∀ F, trueCubic F → (zerosIn A F).card ≤ b)
    (g : 400 ≤ r) (w : 0 < t) :
    Below (powersetCard (countAt A.card t) D.pool) (fun U => r*(D.localRich r t U).card)
      (r*(2*A.card*b)+376*A.card^2) := by
  have rp : 0 < r := by omega
  by_cases ma : sizeAt (r*t) ≤ A.card
  · obtain ⟨v,h⟩ := cutoff_counts r t A.card rp w
    have q := Nat.mul_pos rp w
    have coarse := mean_bound p big (r*t) (g.trans (Nat.le_mul_of_pos_right _ w))
    unfold estimate at coarse
    have a : D.pool.card ≤ (countAt A.card (r*t)+1)*sizeAt (r*t) :=
      p.size.trans_le (count_bound q)
    have f := excess_mean p (show 0 < sizeAt (r*t) from pow_pos q _) a r
    let j U V := r*(D.excess U V (r*ratio r)).card + 72*A.card^2
    have c (U) (e : U ∈ powersetCard (countAt A.card t) D.pool) :
        Below (powersetCard (countAt A.card (r*t)) U) (j U) (4*A.card^2+72*A.card^2) := by
      apply Below.add _ (Below.fixed fun _ _ => le_rfl)
      have z := (mem_powersetCard.mp e).2.trans_le h
      exact excess_mean p (show 0 < ratio r from pow_pos rp _) z r
    have y := (coarse.taper q (Nat.le_mul_of_pos_right _ w)).add f
    apply Below.reduce (Below.exchange (f:=fun U => r*(D.localRich r t U).card) v y c ?_)
    · exact le_of_eq (by ring)
    intro U hu V hV
    obtain ⟨vs,k⟩ := mem_powersetCard.mp hV
    exact first_transfer p g w ma (mem_powersetCard.mp hu).1 vs k
  have large := (lt_of_not_ge ma).le.trans (Nat.le_mul_of_pos_left _ rp)
  have top := top_count p ((Nat.mul_le_mul_left 18 large).trans (cutoff_bound r t g)) big
  exact Below.fixed fun _ _ => (Nat.mul_le_mul_left _ (top _ _)).trans (Nat.le_add_right ..)


end Layout

end GreenGrowth
end

/- # Most records in narrow cells survive deleting all large local cubics -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

variable {t C : ℕ}

def small (D : Layout Triple α β) (t : ℕ) (U : Finset α) :=
  (D.active U).filter fun i => (D.points U i).card ≤ 16*sizeAt t

def remaining (D : Layout Triple α β) (r t : ℕ) (U : Finset α) :=
  D.small t U \ D.localRich r t U

lemma half_small (p : D.Realized A L) (tp : 0 < t)
    (low : D.bound ≤ sizeAt t) (high : sizeAt t ≤ A.card) :
    let Q := powersetCard (countAt A.card t) D.pool
    Q.card*D.events.card ≤ 2*∑ U ∈ Q, (D.small t U).card := by
  let Q := powersetCard (countAt A.card t) D.pool
  let selected (U : Finset α) (i : Triple) := safe D.sweep D.pool D.ends (sizeAt t) (D.site i) U
  have f (i) (hi : i ∈ D.events) : Q.card ≤ 2*(Q.filter fun U => selected U i).card := by
    have d := D.prepared i hi
    have pos : 0 < sizeAt t := pow_pos tp _
    exact half D.sweep D.ends _ _ d.forbidden (d.few.trans low) pos
      (high.trans_eq p.size.symm) (p.size.trans_le (count_bound tp))
      ((Nat.mul_div_le ..).trans_eq p.size.symm)
  have sw : (∑ i ∈ D.events, (Q.filter fun U => selected U i).card) =
      ∑ U ∈ Q, (D.events.filter (selected U)).card := by simp only [card_filter];exact sum_comm
  have g (U) (w : U ∈ Q) : (D.events.filter (selected U)).card ≤ (D.small t U).card := by
    apply card_le_card
    intro i hi
    obtain ⟨a,z,h⟩ := mem_filter.mp hi
    have m : i ∈ D.active U := mem_filter.mpr ⟨a,z⟩
    exact mem_filter.mpr ⟨m,(p.zone_bound (mem_powersetCard.mp w).1 m).trans h⟩
  have a := sum_le_sum f
  rw [sum_const,smul_eq_mul,← mul_sum,sw,mul_comm _ Q.card] at a
  exact a.trans (Nat.mul_le_mul_left _ (sum_le_sum g))

def parameter (C : ℕ) := 4096*C

lemma scaled_upper (p : D.Realized A L) (tp : 0 < t) (cp : 0 < C)
    (big : ∀ F, trueCubic F → 16*C*(zerosIn A F).card ≤ A.card) :
    Below (powersetCard (countAt A.card t) D.pool)
      (fun U => parameter C*(D.localRich (parameter C) t U).card) (1024*A.card^2) := by
  have h (F) (u : trueCubic F) : (zerosIn A F).card ≤ A.card/(16*C) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact big F u)
  have q : 400 ≤ parameter C := by unfold parameter;omega
  apply (square_mean p h q tp).reduce
  have d := Nat.mul_div_le A.card (16*C)
  unfold parameter
  nlinarith only [Nat.mul_le_mul_left A.card d,Nat.zero_le (A.card^2)]

end Layout

end GreenGrowth
end

/- # Extract a dense cell after erasing all rich cubic triples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

variable {t C : ℕ}

lemma rich_in_small (D : Layout Triple α β) (U : Finset α) (r t : ℕ) :
    D.localRich r t U ⊆ D.small t U := by
  intro i hi
  obtain ⟨p,q,_⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨p,q⟩

lemma rem_split (D : Layout Triple α β) (U : Finset α) (r t : ℕ) :
    (D.remaining r t U).card+(D.localRich r t U).card=(D.small t U).card :=
  card_sdiff_add_card_eq_card (rich_in_small ..)

theorem large_remainder (p : D.Realized A L) (tp : 0 < t) (cp : 0 < C)
    (low : D.bound ≤ sizeAt t) (high : sizeAt t ≤ A.card)
    (dense : A.card^2 ≤ C*D.events.card)
    (big : ∀ F, trueCubic F → 16*C*(zerosIn A F).card ≤ A.card) :
    ∃ U ⊆ D.pool, U.card=countAt A.card t ∧
      A.card^2 ≤ 4*C*(D.remaining (parameter C) t U).card := by
  let Q := powersetCard (countAt A.card t) D.pool
  let r := parameter C
  have ne : Q.Nonempty := powersetCard_nonempty.mpr ((Nat.div_le_self ..).trans_eq p.size.symm)
  obtain ⟨U,hu,largest⟩ := Q.exists_max_image (fun V => (D.remaining r t V).card) ne
  obtain ⟨us,card⟩ := mem_powersetCard.mp hu
  refine ⟨U,us,card,?_⟩
  have top := sum_le_card_nsmul Q _ _ largest
  have eq := sum_congr (s₁:=Q) rfl (fun V _ => rem_split D V r t)
  rw [sum_add_distrib] at eq
  have cost : (∑ V ∈ Q, r*(D.localRich r t V).card) ≤ 1024*A.card^2*Q.card :=
    scaled_upper p tp cp big
  rw [← mul_sum] at cost
  have half : Q.card*D.events.card ≤ 2*∑ V ∈ Q, (D.small t V).card :=
    half_small p tp low high
  rw [← eq] at half
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  change Q.card*A.card^2 ≤ Q.card*(4*C*(D.remaining r t U).card)
  have ce : 4096*C*(∑ V ∈ Q, (D.localRich r t V).card) ≤ 1024*A.card^2*Q.card := cost
  rw [smul_eq_mul] at top
  nlinarith only [Nat.mul_le_mul_left C half,Nat.mul_le_mul_left Q.card dense,
    Nat.mul_le_mul_left C top,ce]

lemma large_label (p : D.Realized A L) (tp : 0 < t)
    (high : sizeAt t ≤ A.card) (us : U ⊆ D.pool) (n : U.card=countAt A.card t)
    (sub : T ⊆ D.active U) (num : A.card^2 ≤ 4*C*T.card) :
    ∃ i ∈ T, (sizeAt t)^2 ≤ 96*C*(part T (D.label U) (D.label U i)).card := by
  have cap : sizeAt t^2*(codes (U ∪ D.ends)).card ≤ 24*A.card^2 := by
    rw [← p.size] at n high ⊢
    exact codes_bound D.height (by rw [n];exact Nat.mul_div_le ..) high
  have pos : 0 < A.card := (show 0 < sizeAt t from pow_pos tp _).trans_le high
  obtain ⟨i,hi,top⟩ := T.exists_max_image
    (fun i => (part T (D.label U) (D.label U i)).card) (dense_nonempty pos num)
  refine ⟨i,hi,?_⟩
  have v := part_le_image (f:=D.label U) top
  have s : (T.image (D.label U)).card ≤ (codes (U ∪ D.ends)).card := card_le_card (image_subset_iff.mpr (fun x hx => label_mem us (sub hx)))
  have cost := v.trans (Nat.mul_le_mul_right _ s)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 2)
  calc
    _ ≤ 4*C*((codes (U ∪ D.ends)).card*(part T (D.label U) (D.label U i)).card)*sizeAt t^2 :=
      Nat.mul_le_mul_right _ (num.trans (Nat.mul_le_mul_left _ cost))
    _ = (sizeAt t^2*(codes (U ∪ D.ends)).card)*(4*C*(part T (D.label U) (D.label U i)).card) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ cap).trans (le_of_eq (by ring))

end Layout

end GreenGrowth
end

/- # A dense core cut free of records on all large local cubics -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect

/-- No record of T lies on an irreducible cubic using at least s marks of W. -/
def avoidsLocal (W : Finset P) (T : Finset Triple) (s : ℕ) :=
  ∀ i ∈ T, ¬ localCubic W s i

namespace Layout

variable {α β : Type} [LinearOrder β] [Nonempty α]
    {D : Layout Triple α β} {U V : Finset α} {i j h : Triple}
    {A W X : Finset P} {s k n m r b l a : ℕ} {L : Latin} {T G : Finset Triple}

variable {t C : ℕ}

lemma remain_active (D : Layout Triple α β) (U : Finset α) (r t : ℕ) :
    D.remaining r t U ⊆ D.active U := sdiff_subset.trans (filter_subset ..)

lemma remain_avoids (hi : i ∈ D.remaining r t U) :
    ¬ localCubic (D.points U i) (cutoff r t) i := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  obtain ⟨p,q⟩ := mem_filter.mp a
  exact fun h => b (mem_filter.mpr ⟨p,q,h⟩)

theorem sparse_chart (p : D.Realized A L) (tp : 0 < t) (cp : 0 < C)
    (low : D.bound ≤ sizeAt t) (high : sizeAt t ≤ A.card)
    (dense : A.card^2 ≤ C*D.events.card)
    (big : ∀ F, trueCubic F → 16*C*(zerosIn A F).card ≤ A.card) :
    ∃ W G, Chart A D.events (sizeAt t) C W G ∧ avoidsLocal W G (cutoff (parameter C) t) := by
  obtain ⟨U,us,n,num⟩ := large_remainder p tp cp low high dense big
  let R := D.remaining (parameter C) t U
  have act : R ⊆ D.active U := remain_active ..
  obtain ⟨i,hi,cost⟩ := large_label p tp high us n act num
  let S := part R (D.label U) (D.label U i)
  have ss : S ⊆ R := filter_subset ..
  have localS : S ⊆ D.localEvents U i := filter_subset_filter _ act
  have sup : supported S (D.points U i) := fun j h => support_self _ j (localS h)
  have size := (mem_filter.mp (mem_sdiff.mp hi).1).2
  obtain ⟨W,ws,b,h⟩ := pruned_cell sup size cost
  let G := internalRecords S W
  have gs : G ⊆ S := filter_subset ..
  have ch : Chart A D.events (sizeAt t) C W G := by
    refine ⟨ws.trans (p.local_small U i),gs.trans (localS.trans (local_sub _ _ _)),
      (card_le_card ws).trans size,fun _ e => (mem_filter.mp e).2,?_,?_⟩
    · exact cost.trans ((Nat.mul_le_mul_left _ b).trans (le_of_eq (by unfold G;ring)))
    rw [show 3072*C=32*(96*C) by ring]
    exact h
  refine ⟨W,G,ch,?_⟩
  intro j hj h
  have m := gs hj
  apply remain_avoids (ss m)
  rw [points_eq (mem_filter.mp m).2]
  exact monotone_cubic ws h

end Layout

end GreenGrowth
end

/- # Extraction with a square-root exclusion on every remaining triple -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect
open Layout

variable {A W X Y : Finset P} {s k n m r b : ℕ} {L : Latin} {T G : Finset Triple}
    {F H : Curve}

variable {t C D : ℕ}

def densityCost (C : ℕ) := 49152*C
def rootCost (C : ℕ) := (parameter C)^16*(3072*C)

/-- There is a record on a cubic using at least √(D · |W|) marks. -/
def rootWitness (W : Finset P) (G : Finset Triple) (D : ℕ) :=
  ∃ F, trueCubic F ∧ D*W.card ≤ (zerosIn W F).card^2 ∧ ∃ i ∈ G, carried i F

lemma smaller_table (o : Planar A k L) (ws : W ⊆ A) (s : G ⊆ L.T)
    (u : supported G W) :
    ∃ B : Latin, Planar W k B ∧ B.T=G := by
  let R := restrictLatin L G s
  refine ⟨trimTable R W,trim_planar (restrict_planar o s) ws,?_⟩
  exact filter_true_of_mem u

lemma chart_estimates (s : T ⊆ L.T) (p : Chart A T m C W G) (pos : 0 < m) :
    m ≤ 3072*C*W.card ∧ W.card^2 ≤ densityCost C*G.card ∧ core W G (densityCost C) := by
  refine ⟨?_,?_,?_⟩
  · have l := sup_count (p.sub.trans s) p.sup
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← sq]
    apply (p.dense.trans (Nat.mul_le_mul_left _ l)).trans
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p.small)).trans (le_of_eq (by ring))
  · exact (Nat.pow_le_pow_left p.small 2).trans (by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ p.dense).trans (le_of_eq (by unfold densityCost;ring)))
  intro X hx
  apply (Nat.mul_le_mul_right X.card p.small).trans
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (p.minimum X hx)).trans (le_of_eq (by unfold densityCost;ring))

lemma sparse_no_witness (u : avoidsLocal W G (cutoff (parameter C) t))
    (l : sizeAt t ≤ 3072*C*W.card) : ¬rootWitness W G (rootCost C) := by
  rintro ⟨F,v,c,i,hi,h⟩
  apply u i hi
  refine ⟨F,v,h,?_⟩
  have bound : (cutoff (parameter C) t)^2 ≤ (zerosIn W F).card^2 := by
    apply le_trans _ c
    calc
      _ = (parameter C)^16 * sizeAt t := by unfold cutoff sizeAt;ring
      _ ≤ _ := (Nat.mul_le_mul_left _ l).trans (le_of_eq (by unfold rootCost;ring))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp bound

theorem localize (o : Planar A k L) (s : T ⊆ L.T) (dense : A.card^2 ≤ C*T.card)
    (cp : 0 < C) (tp : 0 < t) (low : 4*k ≤ sizeAt t) (high : sizeAt t ≤ A.card)
    (big : ∀ F, trueCubic F → 16*C*(zerosIn A F).card ≤ A.card) :
    ∃ W ⊆ A, ∃ M : Latin, Planar W k M ∧ M.T ⊆ T ∧
      sizeAt t ≤ 3072*C*W.card ∧ W.card ≤ 16*sizeAt t ∧
      W.card^2 ≤ densityCost C*M.T.card ∧ core W M.T (densityCost C) ∧
      ¬ rootWitness W M.T (rootCost C) := by
  obtain ⟨θ,v⟩ := general_view A
  obtain ⟨W,G,p,a⟩ := sparse_chart (plane_realized o s v) tp cp low high dense big
  change Chart A T (sizeAt t) C W G at p
  obtain ⟨l,d,c⟩ := chart_estimates s p (pow_pos tp _)
  obtain ⟨M,q,e⟩ := smaller_table o p.marks (p.sub.trans s) p.sup
  refine ⟨W,p.marks,M,q,?_⟩
  rw [e]
  exact ⟨p.sub,l,p.small,d,c,sparse_no_witness a l⟩


end GreenGrowth
end

/- # A local record on a square-root size cubic would suffice -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect
open Layout

variable {A W X Y : Finset P} {s k n m r b : ℕ} {L : Latin} {T G : Finset Triple}
    {F H : Curve}

variable {t C D : ℕ}

/-- Only one record is required. The points on its cubic need not
participate in any additional triples on that cubic. -/
def squareCase : Prop :=
  ∀ k C D : ℕ, 0 < k → 0 < C → ∃ N : ℕ, ∀ (A : Finset P) (L : Latin),
    N ≤ A.card → Planar A k L → separateLines L → A.card^2 ≤ C*L.T.card →
    core A L.T C → rootWitness A L.T D

/-- A finite interval of sizes for each cap and inverse density suffices. -/
def intervalCase : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ t : ℕ, 0 < t ∧ 4*k ≤ sizeAt t ∧
    ∀ (W : Finset P) (M : Latin), sizeAt t ≤ 3072*C*W.card → W.card ≤ 16*sizeAt t →
      Planar W k M → separateLines M → W.card^2 ≤ densityCost C*M.T.card →
      core W M.T (densityCost C) → rootWitness W M.T (rootCost C)

theorem interval_of_square (h : squareCase) : intervalCase := by
  intro k C hk hc
  obtain ⟨N,g⟩ := h k (densityCost C) (rootCost C) hk (by unfold densityCost;positivity)
  let t := 3072*C*N+4*k+1
  have tp : 0 < t := Nat.succ_pos _
  have l : t ≤ sizeAt t := Nat.le_self_pow (by decide : 12 ≠ 0) _
  refine ⟨t,tp,(show 4*k ≤ t by unfold t;omega).trans l,?_⟩
  intro W M low _ o sep d c
  have lb : 3072*C*N ≤ 3072*C*W.card := le_trans
    (show 3072*C*N ≤ t by unfold t;omega) (l.trans low)
  exact g W M (Nat.le_of_mul_le_mul_left lb (by positivity)) o sep d c

theorem crossing_of_interval (h : intervalCase) : crossingCase := by
  intro k C hk hc
  obtain ⟨t,tp,l,test⟩ := h k C hk hc
  let D := sizeAt t+16*C+curveBound k 3+1
  refine ⟨D,?_⟩
  intro A L o sep d _ _
  by_cases large : sizeAt t ≤ A.card
  · have existsF : ∃ F, trueCubic F ∧ A.card < 16*C*(zerosIn A F).card := by
      by_contra! no
      obtain ⟨W,_,M,p,s,u,v,m,c,a⟩ := localize o Subset.rfl d hc tp l large no
      exact a (test W M u v p (fun _ x _ y e => sep (s x) (s y) e) m c)
    obtain ⟨F,u,a⟩ := existsF
    have z : zerosIn A F ⊆ A := filter_subset ..
    have bc := curve_partitions (capped_of_green o.cap) z u.1.ne_zero u.2.le
      (fun _ hy => (mem_filter.mp hy).2)
    exact ⟨_,z,a.le.trans (Nat.mul_le_mul_right _ (by unfold D;omega)),
      bc.mono Subset.rfl (by unfold D;omega)⟩
  exact ⟨A,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    bounded_small _ (by unfold D;omega)⟩

theorem green_of_interval (h : intervalCase) : type_of% @Green69.green_69 :=
  crossing_equivalent.mp (crossing_of_interval h)

end GreenGrowth
end

/- # Green 69 as a test for a single record on a square-root size cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrowth

open GreenSweep GreenBlocks
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenRecords GreenFreeze GreenRect
open Layout

variable {A W X Y : Finset P} {s k n m r b : ℕ} {L : Latin} {T G : Finset Triple}
    {F H : Curve}

variable {t C D : ℕ}

/-- An alternative test asks for an arbitrarily large linear number
of recorded triples on a cubic, without requiring irreducibility. -/
def linearCase : Prop :=
  ∀ k C D : ℕ, 0 < k → 0 < C → ∃ N : ℕ, ∀ (A : Finset P) (L : Latin),
    N ≤ A.card → Planar A k L → separateLines L → A.card^2 ≤ C*L.T.card →
    core A L.T C → ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
      D*A.card < (GreenRecords.hits L.T F).card

theorem linear_of_green (g : type_of% @Green69.green_69) : linearCase := by
  intro k C D hk _
  obtain ⟨H,N,hp,h⟩ := full_from_green g k C hk
  refine ⟨N+H*D+1,?_⟩
  intro A L big o _ d _
  obtain ⟨F,u,s⟩ := h (by omega) o.cap (triples.of_table o Subset.rfl) d
  refine ⟨F,u.1.ne_zero,u.2.le,?_⟩
  apply lt_of_mul_lt_mul_left (a:=H) _ hp.le
  rw [← mul_assoc]
  exact lt_of_lt_of_le ((Nat.mul_lt_mul_of_pos_right (show H*D < A.card by omega)
    (show 0 < A.card by omega)).trans_eq (sq A.card).symm) s

lemma witness_of_count (o : Planar A k L) {F : Curve} (nf : F ≠ 0) (df : F.totalDegree ≤ 3)
    (many : (D+9*k)*A.card < (GreenRecords.hits L.T F).card) : rootWitness A L.T D := by
  have ir := true_of_rich o Subset.rfl nf df (by nlinarith only [many,Nat.zero_le (D*A.card)])
  have sub : GreenRecords.hits L.T F ⊆ L.T := filter_subset ..
  have sup : supported (GreenRecords.hits L.T F) (zerosIn A F) := by
    intro i hi
    obtain ⟨p,x,y,z⟩ := mem_filter.mp hi
    obtain ⟨a,b,c⟩ := valid_all o p
    exact ⟨mem_filter.mpr ⟨a,x⟩,mem_filter.mpr ⟨b,y⟩,mem_filter.mpr ⟨c,z⟩⟩
  obtain ⟨t,ht⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  exact ⟨F,ir,(Nat.mul_le_mul_right _ (Nat.le_add_right D (9*k))).trans
    (many.le.trans (sup_count sub sup)),t,sub ht,(mem_filter.mp ht).2⟩

theorem square_of_linear (g : linearCase) : squareCase := by
  intro k C D hk hc
  obtain ⟨N,h⟩ := g k C (D+9*k) hk hc
  refine ⟨N,?_⟩
  intro A L big o sep d c
  obtain ⟨F,nf,df,many⟩ := h A L big o sep d c
  exact witness_of_count o nf df many

theorem interval_equivalent : intervalCase ↔ (type_of% @Green69.green_69) :=
  ⟨green_of_interval,fun g => interval_of_square (square_of_linear (linear_of_green g))⟩

theorem square_equivalent : squareCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => green_of_interval (interval_of_square h),fun g => square_of_linear (linear_of_green g)⟩

theorem linear_equivalent : linearCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => square_equivalent.mp (square_of_linear h),linear_of_green⟩


end GreenGrowth
end
