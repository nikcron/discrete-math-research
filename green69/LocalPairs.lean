import FourCycles

/-! # Local pairs in the inverse orchard problem

An ordered sweep with simultaneous ties gives a packing by bounded
trapezoids. See GreenSweep.dual_cut, pack and pack_with_walls.
The fourth moments Pack.moment and Pack.many_cycles convert shared
supports to four-cycles with a common bounded palette of pivot values.
Two reformulations appear at the end of the file. The proposed
combinatorial assertions clusterCase and pairCase remain open.

Use after Layers.lean, Returns.lean, OnePivot.lean, FourCycles.lean.
The earlier proofs include all required work of CongressionalInsights
and other contributors, with source comments and credits there.
-/

/- # Comparisons in an ordered sweep with at most one change per pair -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep


structure Sweep (α β : Type) [LinearOrder β] where
  pos : ℝ → α → β
  one : ∀ t, Function.Injective (pos t)
  between : ∀ {t u v : ℝ} {a b : α}, t ≤ u → u ≤ v →
    pos t a < pos t b → pos v a < pos v b → pos u a < pos u b

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

def same (F : Sweep α β) (S : Finset α) (a : α) (t u : ℝ) :=
  ∀ x ∈ S, F.pos t a < F.pos t x ↔ F.pos u a < F.pos u x

lemma same.flip (s : same F S a t u) : same F S a u t := fun _ h => (s _ h).symm

lemma same.above (s : same F S a t u) (h : x ∈ S) :
    F.pos t x ≤ F.pos t a ↔ F.pos u x ≤ F.pos u a := by
  rw [← not_lt,← not_lt,s x h]

lemma same.below (s : same F S a t u) (h : x ∈ S) :
    F.pos t a ≤ F.pos t x ↔ F.pos u a ≤ F.pos u x := by
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq,s x h,(F.one t).eq_iff,(F.one u).eq_iff]

lemma same.convex (s : same F S a t v) (lo : t ≤ u) (hi : u ≤ v) : same F S a t u := by
  intro x hx
  refine ⟨fun h => F.between lo hi h ((s _ hx).mp h),?_⟩
  intro e
  have n : x ≠ a := fun g => e.ne (congrArg (F.pos u) g.symm)
  by_contra! h
  have r := (s.above hx).mp h
  exact e.not_ge (F.between lo hi (lt_of_le_of_ne h ((F.one t).ne n))
    (lt_of_le_of_ne r ((F.one v).ne n))).le

def changed (F : Sweep α β) (S : Finset α) (a : α) (t : ℝ) :=
  S.filter fun x => ∃ v ≤ t, ¬ (F.pos v a < F.pos v x ↔ F.pos t a < F.pos t x)

lemma once (l : v ≤ t) (h : t ≤ u)
    (e : ¬ (F.pos v a < F.pos v x ↔ F.pos t a < F.pos t x)) :
    ¬ (F.pos v a < F.pos v x ↔ F.pos u a < F.pos u x) := by
  intro q
  have c : same F {x} a v u := by simpa [same] using q
  exact e ((c.convex l h) _ (mem_singleton_self _))

lemma changed_mono (h : t ≤ u) : changed F S a t ⊆ changed F S a u := by
  intro x hx
  obtain ⟨s,v,l,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨s,v,l.trans h,once l h e⟩

lemma profile_of_serial_aux (h : t ≤ u)
    (e : (changed F S a t).card=(changed F S a u).card) : same F S a t u := by
  have eq := eq_of_subset_of_card_le (changed_mono h) e.ge
  intro x hx
  by_contra ne
  have m : x ∈ changed F S a u := mem_filter.mpr ⟨hx,t,h,ne⟩
  obtain ⟨_,v,l,p⟩ := mem_filter.mp (eq.symm ▸ m : x ∈ changed F S a t)
  exact once l h p (by tauto)

lemma same_of_serial (e : (changed F S a t).card=(changed F S a u).card) :
    same F S a t u := by
  rcases le_total t u with h|h
  · exact profile_of_serial_aux h e
  exact (profile_of_serial_aux h e.symm).flip

def owns (F : Sweep α β) (S : Finset α) (a b : α) (t : ℝ) :=
  ∀ u ≤ t, same F S a t u → same F S b t u

lemma either_owns (F : Sweep α β) (S : Finset α) (a b : α) (t : ℝ) :
    owns F S a b t ∨ owns F S b a t := by
  by_contra h
  obtain ⟨g,f⟩ := not_or.mp h
  unfold owns at g f
  push Not at g f
  obtain ⟨u,ut,x,y⟩ := g
  obtain ⟨v,vt,w,z⟩ := f
  rcases le_total u v with e|e
  · exact z (fun i hi => (x i hi).trans (x.flip.convex e vt i hi))
  exact y (fun i hi => (w i hi).trans (w.flip.convex e ut i hi))


end GreenSweep
end

/- # Two consecutive sampled marks and a label for their common interval -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep


variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

structure Gap (F : Sweep α β) (S : Finset α) (t : ℝ) (a b : α) : Prop where
  left : a ∈ S
  right : b ∈ S
  lt : F.pos t a < F.pos t b
  away : ∀ x ∈ S, F.pos t x ≤ F.pos t a ∨ F.pos t b ≤ F.pos t x

structure betweenGap (F : Sweep α β) (S : Finset α) (t : ℝ) (y : β) (a b : α) : Prop where
  loc : Gap F S t a b
  lo : F.pos t a < y
  hi : y < F.pos t b

lemma Gap.transport (h : Gap F S t a b) (p : same F S a t u) (q : same F S b t u) :
    Gap F S u a b :=
  ⟨h.left,h.right,(p _ h.right).mp h.lt,fun x hx =>
    (h.away x hx).imp (p.above hx).mp (q.below hx).mp⟩

lemma Gap.right_eq (h : Gap F S t a b) (g : Gap F S t a d) : b=d := by
  apply F.one t
  exact le_antisymm ((h.away d g.right).resolve_left g.lt.not_ge)
    ((g.away b h.right).resolve_left h.lt.not_ge)

lemma Gap.left_eq (h : Gap F S t a b) (g : Gap F S t c b) : a=c := by
  apply F.one t
  exact le_antisymm ((g.away a h.left).resolve_right h.lt.not_ge)
    ((h.away c g.left).resolve_right g.lt.not_ge)

lemma betweenGap.unique (h : betweenGap F S t y a b) (g : betweenGap F S t y c d) :
    a=c ∧ b=d := by
  have eq : a=c := F.one t (le_antisymm
    ((g.loc.away a h.loc.left).resolve_right (h.lo.trans g.hi).not_ge)
    ((h.loc.away c g.loc.left).resolve_right (g.lo.trans h.hi).not_ge))
  exact ⟨eq,h.loc.right_eq (eq.symm ▸ g.loc)⟩

abbrev Code (α : Type) := Bool × α × ℕ

def encode (F : Sweep α β) (S : Finset α) (t : ℝ) (a b : α) : Code α :=
  if owns F S a b t then (true,a,(changed F S a t).card)
  else (false,b,(changed F S b t).card)

def codes (S : Finset α) : Finset (Code α) := univ ×ˢ (S ×ˢ range (S.card+1))

lemma encode_mem (h : Gap F S t a b) : encode F S t a b ∈ codes S := by
  have s (p : α) : (changed F S p t).card ∈ range (S.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_filter_le ..))
  unfold encode
  split
  · exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨h.left,s _⟩⟩
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨h.right,s _⟩⟩

lemma code_count (S : Finset α) : (codes S).card=2*(S.card*(S.card+1)) := by
  simp [codes]


lemma read_before (h : Gap F S t a b) (g : Gap F S u c d) (le : t ≤ u)
    (e : encode F S t a b=encode F S u c d) :
    a=c ∧ b=d ∧ same F S a t u ∧ same F S b t u := by
  by_cases p : owns F S a b t <;> by_cases q : owns F S c d u <;>
    simp only [encode,p,q,if_true,if_false,Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,true_and,false_and] at e
  · obtain ⟨rfl,z⟩ := e
    have s := same_of_serial z
    have i := q t le s.flip
    have w := h.right_eq (g.transport s.flip i)
    exact ⟨rfl,w,s,w.symm ▸ i.flip⟩
  obtain ⟨rfl,z⟩ := e
  have s := same_of_serial z
  have i := (either_owns F S c b u).resolve_left q t le s.flip
  have w := h.left_eq (g.transport i s.flip)
  exact ⟨w,rfl,w.symm ▸ i.flip,s⟩

lemma read_code (h : Gap F S t a b) (g : Gap F S u c d)
    (e : encode F S t a b=encode F S u c d) :
    a=c ∧ b=d ∧ same F S a t u ∧ same F S b t u := by
  rcases le_total t u with le|le
  · exact read_before h g le e
  obtain ⟨rfl,rfl,x,y⟩ := read_before g h le e.symm
  exact ⟨rfl,rfl,x.flip,y.flip⟩


end GreenSweep
end

/- # What a single deleted mark can change -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep


variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

def insideAt (F : Sweep α β) (u : ℝ) (a b x : α) :=
  F.pos u a < F.pos u x ∧ F.pos u x < F.pos u b

def stays (F : Sweep α β) (S : Finset α) (t u : ℝ) (a b : α) :=
  same F S a t u ∧ same F S b t u

lemma stays.symmetry (s : stays F S t u a b) : stays F S u t a b := ⟨s.1.flip,s.2.flip⟩

lemma stays.interior (s : stays F S t u a b) (h : x ∈ S) (p : insideAt F u a b x) :
    insideAt F t a b x :=
  ⟨(s.1 x h).mpr p.1,lt_of_not_ge (fun e => p.2.not_ge ((s.2.below h).mp e))⟩

lemma stays.later (s : stays F S t v a b) (h : x ∈ S) (p : insideAt F u a b x)
    (lo : t ≤ u) (hi : u ≤ v) : insideAt F t a b x :=
  stays.interior ⟨s.1.convex lo hi,s.2.convex lo hi⟩ h p

lemma stays.earlier (s : stays F S t v a b) (h : x ∈ S) (p : insideAt F u a b x)
    (lo : v ≤ u) (hi : u ≤ t) : insideAt F t a b x :=
  s.interior h (s.symmetry.later h p lo hi)

def conflicts (F : Sweep α β) (S : Finset α) (t : ℝ) (y : β) (x : α) :=
  ∃ a b u, betweenGap F S t y a b ∧ stays F S t u a b ∧ insideAt F u a b x

lemma Gap.outside (g : Gap F S t a b) (hx : x ∈ S) (p : insideAt F t a b x) : False :=
  (g.away x hx).elim p.1.not_ge p.2.not_ge

lemma conflicts.fresh (p : conflicts F S t y x) : x ∉ S := by
  intro h
  obtain ⟨a,b,u,g,s,i⟩ := p
  exact g.loc.outside h (s.interior h i)

lemma restore (g : betweenGap F (V.erase x) t y a b)
    (out : ¬ insideAt F t a b x) : betweenGap F V t y a b := by
  refine ⟨⟨(mem_erase.mp g.loc.left).2,(mem_erase.mp g.loc.right).2,g.loc.lt,?_⟩,g.lo,g.hi⟩
  intro i hi
  by_cases e : i=x
  · subst i
    by_contra! h
    exact out h
  exact g.loc.away _ (mem_erase.mpr ⟨e,hi⟩)

lemma below_nearest (g : betweenGap F (V.erase x) t y a b)
    (i : insideAt F t a b x) (hw : w ∈ V) (q : F.pos t w ≤ y) :
    F.pos t w ≤ F.pos t x := by
  by_cases z : w=x
  · exact (congrArg (F.pos t) z).le
  exact ((g.loc.away w (mem_erase.mpr ⟨z,hw⟩)).resolve_right
    (q.trans_lt g.hi).not_ge).trans i.1.le

lemma above_nearest (g : betweenGap F (V.erase x) t y a b)
    (i : insideAt F t a b x) (hw : w ∈ V) (q : y < F.pos t w) :
    F.pos t x ≤ F.pos t w := by
  by_cases z : w=x
  · exact (congrArg (F.pos t) z).ge
  exact i.2.le.trans ((g.loc.away w (mem_erase.mpr ⟨z,hw⟩)).resolve_left
    (g.lo.trans q).not_ge)

lemma farther (h : x ∈ V) (g : betweenGap F (V.erase x) t y a b)
    (f : betweenGap F (V.erase w) t y c d)
    (p : ¬ insideAt F t a b x) (q : ¬ insideAt F t c d w)
    (i : insideAt F u a b x) (s : stays F (V.erase w) t v c d)
    (ord : t ≤ u ∧ u ≤ v ∨ v ≤ u ∧ u ≤ t) : x=w := by
  by_contra e
  obtain ⟨rfl,rfl⟩ := (restore g p).unique (restore f q)
  have m := mem_erase.mpr ⟨e,h⟩
  rcases ord with r|r
  · exact p (s.later m i r.1 r.2)
  exact p (s.earlier m i r.1 r.2)


end GreenSweep
end

/- # At most four deletions enlarge a given gap -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep


variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

def sideCode (F : Sweep α β) (t : ℝ) (y : β) (x a b : α) (u : ℝ) : Bool × Bool :=
  if insideAt F t a b x then (true,decide (F.pos t x ≤ y)) else (false,decide (t ≤ u))

lemma sideCode_inj (hx : x ∈ V) (hw : w ∈ V)
    (g : betweenGap F (V.erase x) t y a b) (f : betweenGap F (V.erase w) t y c d)
    (p : stays F (V.erase x) t u a b) (q : stays F (V.erase w) t v c d)
    (i : insideAt F u a b x) (j : insideAt F v c d w)
    (e : sideCode F t y x a b u=sideCode F t y w c d v) : x=w := by
  by_cases ix : insideAt F t a b x <;> by_cases iw : insideAt F t c d w <;>
    simp only [sideCode,ix,iw,if_true,if_false,Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,true_and,false_and,decide_eq_decide] at e
  · apply F.one t
    by_cases h : F.pos t x ≤ y
    · exact le_antisymm (below_nearest f iw hx h) (below_nearest g ix hw (e.mp h))
    exact le_antisymm (above_nearest g ix hw (lt_of_not_ge (mt e.mpr h)))
      (above_nearest f iw hx (lt_of_not_ge h))
  rcases le_total u v with uv|uv
  · by_cases lo : t ≤ u
    · exact farther hx g f ix iw i q (.inl ⟨lo,uv⟩)
    exact (farther hw f g iw ix j p (.inr ⟨uv,(lt_of_not_ge (mt e.mpr lo)).le⟩)).symm
  by_cases lo : t ≤ v
  · exact (farther hw f g iw ix j p (.inl ⟨lo,uv⟩)).symm
  exact farther hx g f ix iw i q (.inr ⟨uv,(lt_of_not_ge (mt e.mp lo)).le⟩)

def removable (F : Sweep α β) (V : Finset α) (t : ℝ) (y : β) :=
  V.filter fun x => conflicts F (V.erase x) t y x

lemma four_deletions (F : Sweep α β) (V : Finset α) (t : ℝ) (y : β) :
    (removable F V t y).card ≤ 4 := by
  by_cases n : Nonempty α
  · have h (x : α) (hx : x ∈ removable F V t y) :
        ∃ a b u, betweenGap F (V.erase x) t y a b ∧
          stays F (V.erase x) t u a b ∧ insideAt F u a b x := (mem_filter.mp hx).2
    choose! l r u g p i using h
    let f (x : α) := sideCode F t y x (l x) (r x) (u x)
    apply le_trans _ (show (univ : Finset (Bool × Bool)).card ≤ 4 by decide)
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro x hx w hw eq
    exact sideCode_inj (mem_filter.mp hx).1 (mem_filter.mp hw).1 (g _ hx) (g _ hw)
      (p _ hx) (p _ hw) (i _ hx) (i _ hw) eq
  have e : removable F V t y=∅ := eq_empty_of_forall_notMem fun x _ => n ⟨x⟩
  simp [e]



end GreenSweep
end

/- # Backward analysis for uniform sampling of a fixed size -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

lemma hit_one (A : Finset α) (r : ℕ) {x : α} (hx : x ∈ A) :
    A.card*((powersetCard r A).filter fun U => x ∈ U).card ≤ r*(powersetCard r A).card := by
  cases r with
  | zero => simp
  | succ r =>
    let T := (powersetCard (r+1) A).filter fun U => x ∈ U
    have le : T.card ≤ (powersetCard r (A.erase x)).card := by
      apply card_le_card_of_injOn (fun U : Finset α => U.erase x)
      · intro U hU
        obtain ⟨v,u⟩ := mem_filter.mp hU
        obtain ⟨s,e⟩ := mem_powersetCard.mp v
        exact mem_powersetCard.mpr ⟨erase_subset_erase x s,by rw [card_erase_of_mem u,e];rfl⟩
      intro U u V v e
      exact (insert_erase (mem_filter.mp u).2).symm.trans
        ((congrArg (insert x) e).trans (insert_erase (mem_filter.mp v).2))
    apply (Nat.mul_le_mul_left _ le).trans
    rw [card_powersetCard,card_powersetCard,card_erase_of_mem hx]
    have e := Nat.add_one_mul_choose_eq (A.card-1) r
    rw [Nat.sub_add_cancel (card_pos.mpr ⟨_,hx⟩)] at e
    exact le_of_eq (e.trans (mul_comm ..))

def trouble (A Z : Finset α) (r : ℕ) :=
  (powersetCard r A).filter fun U => ¬ Disjoint U Z

lemma trouble_bound {A Z : Finset α} (s : Z ⊆ A) (r : ℕ) :
    A.card * (trouble A Z r).card ≤ Z.card*(r*(powersetCard r A).card) := by
  let f (z : α) := (powersetCard r A).filter fun U => z ∈ U
  have cov : trouble A Z r ⊆ Z.biUnion f := by
    intro U h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨z,u,hz⟩ := not_disjoint_iff.mp b
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨a,u⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card cov).trans card_biUnion_le)).trans
  rw [mul_sum]
  exact sum_le_card_nsmul _ _ _ (fun _ hx => hit_one A r (s hx))

lemma choose_est (A : Finset α) (r : ℕ) :
    (r+1)*(powersetCard (r+1) A).card ≤ A.card*(powersetCard r A).card := by
  rw [card_powersetCard,card_powersetCard]
  cases A.card with
  | zero => simp
  | succ n =>
    rw [mul_comm (r+1),← Nat.add_one_mul_choose_eq]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.le_succ _))

lemma increment_sum {A : Finset α} {f : Finset α → Finset α} {d : ℕ}
    (sa : ∀ U, f U ⊆ A) (fresh : ∀ U x, x ∈ f U → x ∉ U)
    (bound : ∀ V : Finset α, (V.filter fun x => x ∈ f (V.erase x)).card ≤ d) (r : ℕ) :
    (r+1)*(∑ U ∈ powersetCard r A, (f U).card) ≤
      d*(A.card*(powersetCard r A).card) := by
  let g (V : Finset α) := V.filter fun x => x ∈ f (V.erase x)
  have size : (bundle (powersetCard r A) f).card ≤ (bundle (powersetCard (r+1) A) g).card := by
    apply card_le_card_of_injOn (fun p : Finset α × α => (insert p.2 p.1,p.2))
    · rintro ⟨U,x⟩ h
      obtain ⟨u,hx⟩ := mem_bundle.mp h
      obtain ⟨s,e⟩ := mem_powersetCard.mp u
      have n : x ∉ U := fresh _ _ hx
      refine mem_bundle.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (sa _ hx) s,
        (card_insert_of_notMem n).trans (congrArg Nat.succ e)⟩,?_⟩
      exact mem_filter.mpr ⟨mem_insert_self ..,by simpa only [erase_insert n] using hx⟩
    rintro ⟨U,x⟩ h ⟨V,y⟩ b e
    change (insert x U,x)=(insert y V,y) at e
    obtain ⟨i,rfl⟩ := Prod.mk.inj e
    have q := congrArg (fun S : Finset α => S.erase x) i
    have n : x ∉ U := fresh _ _ (mem_bundle.mp h).2
    have m : x ∉ V := fresh _ _ (mem_bundle.mp b).2
    simpa only [erase_insert n,erase_insert m,Prod.mk.injEq,and_true] using q
  rw [bundle_size,bundle_size] at size
  have up : (∑ V ∈ powersetCard (r+1) A, (g V).card) ≤ (powersetCard (r+1) A).card*d :=
    sum_le_card_nsmul _ _ _ (fun V _ => bound V)
  apply (Nat.mul_le_mul_left _ (size.trans up)).trans
  rw [← mul_assoc,mul_comm _ d]
  exact Nat.mul_le_mul_left _ (choose_est A r)


end GreenSweep
end

/- # Most samples have short conflict lists and avoid the event -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

variable {A R Z : Finset α} {r k m : ℕ}

def hits (F : Sweep α β) (A R : Finset α) (t : ℝ) (y : β) (U : Finset α) :=
  A.filter fun x => conflicts F (U ∪ R) t y x

lemma expected (F : Sweep α β) (A R : Finset α) (t : ℝ) (y : β) (r : ℕ) :
    (r+1)*(∑ U ∈ powersetCard r A, (hits F A R t y U).card) ≤
      4*(A.card*(powersetCard r A).card) := by
  apply increment_sum (fun _ => filter_subset ..)
  · exact fun _ _ h n => (mem_filter.mp h).2.fresh (mem_union_left _ n)
  intro V
  apply le_trans _ (four_deletions F (V ∪ R) t y)
  apply card_le_card
  intro x hx
  obtain ⟨m,s⟩ := mem_filter.mp hx
  have p := (mem_filter.mp s).2
  have h : x ∉ R := fun n => p.fresh (mem_union_right _ n)
  have e : (V ∪ R).erase x=V.erase x ∪ R := by
    ext z
    by_cases q : z=x
    · simp [q,h]
    simp [q]
  exact mem_filter.mpr ⟨mem_union_left _ m,by rw [e];exact p⟩

lemma overflow (F : Sweep α β) (A R : Finset α) (t : ℝ) (y : β)
    (mp : 0 < m) (q : A.card ≤ (r+1)*m) :
    4*((powersetCard r A).filter fun U => 16*m < (hits F A R t y U).card).card ≤
      (powersetCard r A).card := by
  let S := powersetCard r A
  let g (U : Finset α) := (hits F A R t y U).card
  let W := S.filter fun U => 16*m < g U
  have lo : W.card*(16*m) ≤ ∑ U ∈ S, g U := calc
    _ = ∑ _ ∈ W, 16*m := by simp
    _ ≤ ∑ U ∈ W, g U := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have h := (Nat.mul_le_mul_left (r+1) lo).trans (expected F A R t y r)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*((r+1)*m) by positivity)
  change 4*((r+1)*m)*(4*W.card) ≤ 4*((r+1)*m)*S.card
  change (r+1)*(W.card*(16*m)) ≤ 4*(A.card*S.card) at h
  linarith only [h,Nat.mul_le_mul_right S.card q]

lemma avoid (s : Z ⊆ A) (small : 4*Z.card ≤ m) (p : 0 < A.card) (le : m*r ≤ A.card) :
    4*(trouble A Z r).card ≤ (powersetCard r A).card := by
  have cost := (Nat.mul_le_mul_right r small).trans le
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [trouble_bound s r,Nat.mul_le_mul_right (powersetCard r A).card cost]

def good (F : Sweep α β) (A R Z : Finset α) (t : ℝ) (y : β) (m : ℕ) (U : Finset α) :=
  Disjoint U Z ∧ (hits F A R t y U).card ≤ 16*m

lemma half (F : Sweep α β) (R : Finset α) (t : ℝ) (y : β) (s : Z ⊆ A)
    (small : 4*Z.card ≤ m) (mp : 0 < m) (ma : m ≤ A.card)
    (q : A.card ≤ (r+1)*m) (le : m*r ≤ A.card) :
    (powersetCard r A).card ≤ 2*((powersetCard r A).filter (good F A R Z t y m)).card := by
  let S := powersetCard r A
  let H := S.filter (good F A R Z t y m)
  let W := S.filter fun U => 16*m < (hits F A R t y U).card
  have cover : S ⊆ H ∪ (W ∪ trouble A Z r) := by
    intro U hU
    simp only [H,W,good,trouble,mem_union,mem_filter]
    rcases le_or_gt (hits F A R t y U).card (16*m) with z|z
    · by_cases d : Disjoint U Z
      · exact .inl ⟨hU,d,z⟩
      exact .inr (.inr ⟨hU,d⟩)
    exact .inr (.inl ⟨hU,z⟩)
  have e : S.card ≤ H.card+(W.card+(trouble A Z r).card) :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have a : 4*(trouble A Z r).card ≤ S.card := avoid s small (mp.trans_le ma) le
  have z : 4*W.card ≤ S.card := overflow F A R t y mp q
  change S.card ≤ 2*H.card
  omega


end GreenSweep
end

/- # Finding a common sample that covers at least half the events -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

variable {ι : Type} {A R : Finset α} {m : ℕ}

lemma average (T : Finset ι) (D : Finset (Finset α)) (ne : D.Nonempty)
    (p : ι → Finset α → Prop) (h : ∀ i ∈ T, D.card ≤ 2*(D.filter (p i)).card) :
    ∃ U ∈ D, T.card ≤ 2*(T.filter (fun i => p i U)).card := by
  let f (U : Finset α) := (T.filter fun i => p i U).card
  obtain ⟨U,u,z⟩ := D.exists_max_image f ne
  have eq : (∑ i ∈ T, (D.filter (p i)).card) = ∑ W ∈ D, f W := by
    simp only [f,card_filter]
    exact sum_comm
  have lo : T.card*D.card ≤ 2*(∑ i ∈ T, (D.filter (p i)).card) := by
    rw [← smul_eq_mul,← sum_const,mul_sum]
    exact sum_le_sum h
  have hi : (∑ W ∈ D, f W) ≤ D.card*f U := sum_le_card_nsmul _ _ _ z
  rw [eq] at lo
  refine ⟨U,u,Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr ne)⟩
  apply (lo.trans (Nat.mul_le_mul_left _ hi)).trans
  unfold f
  exact le_of_eq (by ring)

structure Event (α β : Type) where
  time : ℝ
  level : β
  carrier : Finset α
  forbidden : Finset α

def clear (F : Sweep α β) (S : Finset α) (e : Event α β) (a b : α) :=
  betweenGap F S e.time e.level a b ∧ ∀ x ∈ e.carrier, insideAt F e.time a b x

structure Ready (F : Sweep α β) (A R : Finset α) (m : ℕ) (e : Event α β) : Prop where
  sub : e.carrier ⊆ A
  few : 4*e.forbidden.card ≤ m
  forbidden : e.forbidden ⊆ A
  gaps : ∀ U ⊆ A, Disjoint U e.forbidden → ∃ a b, clear F (U ∪ R) e a b

def safe (F : Sweep α β) (A R : Finset α) (m : ℕ) (e : Event α β) :=
  good F A R e.forbidden e.time e.level m

lemma retain (T : Finset ι) (e : ι → Event α β) (mp : 0 < m) (ma : m ≤ A.card)
    (r : ∀ i ∈ T, Ready F A R m (e i)) :
    ∃ U ⊆ A, U.card = A.card/m ∧ T.card ≤ 2*(T.filter fun i => safe F A R m (e i) U).card := by
  have x : (powersetCard (A.card/m) A).Nonempty :=
    powersetCard_nonempty.mpr (Nat.div_le_self ..)
  have f : A.card ≤ (A.card/m+1)*m := by
    rw [add_mul,one_mul,mul_comm (A.card/m)]
    have a := Nat.mod_lt A.card mp
    have d := Nat.div_add_mod A.card m
    omega
  obtain ⟨U,u,h⟩ := average T _ x (fun i => safe F A R m (e i)) (fun i hi =>
    half F R (e i).time (e i).level (r i hi).forbidden (r i hi).few mp ma f (Nat.mul_div_le ..))
  exact ⟨U,(mem_powersetCard.mp u).1,(mem_powersetCard.mp u).2,h⟩

lemma common_carrier {e f : Event α β} {U : Finset α}
    (p : clear F (U ∪ R) e a b) (q : clear F (U ∪ R) f c d)
    (s : f.carrier ⊆ A)
    (v : encode F (U ∪ R) e.time a b = encode F (U ∪ R) f.time c d) :
    f.carrier ⊆ hits F A R e.time e.level U := by
  obtain ⟨rfl,rfl,x,y⟩ := read_code p.1.loc q.1.loc v
  intro i hi
  exact mem_filter.mpr ⟨s hi,a,b,f.time,p.1,⟨x,y⟩,q.2 _ hi⟩


end GreenSweep
end

/- # Cutting an abstract sweep into a quadratic number of cells -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

variable {ι : Type} {A R U : Finset α} {m : ℕ}

lemma codes_bound (size : R.card ≤ 2) (small : m*U.card ≤ A.card) (ma : m ≤ A.card) :
    m^2*(codes (U ∪ R)).card ≤ 24*A.card^2 := by
  have bound : m*(U ∪ R).card ≤ 3*A.card := by
    have le := Nat.mul_le_mul_left m ((card_union_le U R).trans (Nat.add_le_add_left size _))
    linarith only [small,ma,le]
  have next : m*((U ∪ R).card+1) ≤ 4*A.card := by rw [Nat.mul_add,mul_one];omega
  rw [code_count]
  calc
    _ = 2*((m*(U ∪ R).card)*(m*((U ∪ R).card+1))) := by ring
    _ ≤ 2*((3*A.card)*(4*A.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul bound next)
    _ = _ := by ring

/-- At every admissible scale m, at least half the events lie in a
family of O((n/m)^2) cells each involving at most 16m ordinary marks. -/
theorem cutting (T : Finset ι) (e : ι → Event α β) (size : R.card ≤ 2)
    (mp : 0 < m) (ma : m ≤ A.card) (r : ∀ i ∈ T, Ready F A R m (e i)) :
    ∃ G ⊆ T, T.card ≤ 2*G.card ∧ ∃ f : ι → Code α,
      m^2*(G.image f).card ≤ 24*A.card^2 ∧
      ∀ c ∈ G.image f, ∃ W ⊆ A, W.card ≤ 16*m ∧
        ∀ i ∈ G, f i=c → (e i).carrier ⊆ W := by
  obtain ⟨U,us,n,h⟩ := retain T e mp ma r
  let G := T.filter fun i => safe F A R m (e i) U
  have : Nonempty α := by obtain ⟨x,_⟩ := card_pos.mp (mp.trans_le ma); exact ⟨x⟩
  have p (i : ι) (hi : i ∈ G) : ∃ a b, clear F (U ∪ R) (e i) a b :=
    (r i (mem_filter.mp hi).1).gaps U us (mem_filter.mp hi).2.1
  choose! a b g using p
  let f (i : ι) := encode F (U ∪ R) (e i).time (a i) (b i)
  have sub : G.image f ⊆ codes (U ∪ R) := image_subset_iff.mpr fun i hi => encode_mem (g _ hi).1.loc
  have bound := codes_bound size (A:=A) (U:=U) (by rw [n]; exact Nat.mul_div_le ..) ma
  refine ⟨G,filter_subset ..,h,f,(Nat.mul_le_mul_left _ (card_le_card sub)).trans bound,?_⟩
  intro c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  refine ⟨hits F A R (e i).time (e i).level U,filter_subset ..,(mem_filter.mp hi).2.2,?_⟩
  intro j hj eq
  exact common_carrier (g _ hi) (g _ hj) (r j (mem_filter.mp hj).1).sub eq.symm



end GreenSweep
end

/- # Fixed extremes of a sweep and an enclosing gap -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep


variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

def Sweep.bottom (F : Sweep α β) : Sweep (WithBot α) (WithBot β) where
  pos t := WithBot.map (F.pos t)
  one t := WithBot.map_injective (F.one t)
  between := by
    intro t u v a b lo hi
    induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;> simp
    exact F.between lo hi

def Sweep.top (F : Sweep α β) : Sweep (WithTop α) (WithTop β) where
  pos t := WithTop.map (F.pos t)
  one t := WithTop.map_injective (F.one t)
  between := by
    intro t u v a b lo hi
    induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;> simp
    exact F.between lo hi

abbrev Ext (α : Type) := WithTop (WithBot α)
def marked {α : Type} (x : α) : Ext α := ((x : WithBot α) : WithTop (WithBot α))

lemma marked_inj {α : Type} : Function.Injective (marked (α:=α)) :=
  fun _ _ e => WithBot.coe_injective (WithTop.coe_injective e)

lemma marked_lt {u v : β} : marked u < marked v ↔ u<v := by simp [marked]

def ends (α : Type) : Finset (Ext α) := {(↑(⊥ : WithBot α) : Ext α), ⊤}

lemma ends_size (α : Type) : (ends α).card ≤ 2 := (card_insert_le ..).trans (by simp)

lemma marked_pos (F : Sweep α β) (t : ℝ) (x : α) :
    F.bottom.top.pos t (marked x)=marked (F.pos t x) := rfl

lemma outer (F : Sweep α β) (t : ℝ) (y : β) :
    (∃ x ∈ ends α, F.bottom.top.pos t x < marked y) ∧
    (∃ x ∈ ends α, marked y < F.bottom.top.pos t x) := by
  constructor
  · exact ⟨(↑(⊥ : WithBot α) : Ext α),mem_insert_self ..,WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe y)⟩
  exact ⟨⊤,by simp [ends],by simp [Sweep.top,marked]⟩

lemma surround (l : ∃ a ∈ S, F.pos t a < y) (r : ∃ b ∈ S, y < F.pos t b)
    (miss : ∀ x ∈ S, F.pos t x ≠ y) : ∃ a b, betweenGap F S t y a b := by
  obtain ⟨x,hx,z⟩ := l
  obtain ⟨w,hw,q⟩ := r
  let L := S.filter fun a => F.pos t a < y
  let R := S.filter fun b => y < F.pos t b
  obtain ⟨a,ha,lo⟩ := L.exists_max_image (F.pos t) ⟨x,mem_filter.mpr ⟨hx,z⟩⟩
  obtain ⟨b,hb,hi⟩ := R.exists_min_image (F.pos t) ⟨w,mem_filter.mpr ⟨hw,q⟩⟩
  obtain ⟨p,h⟩ := mem_filter.mp ha
  obtain ⟨e,g⟩ := mem_filter.mp hb
  refine ⟨a,b,⟨p,e,h.trans g,?_⟩,h,g⟩
  intro u hu
  rcases lt_or_gt_of_ne (miss _ hu) with f|f
  · exact .inl (lo u (mem_filter.mpr ⟨hu,f⟩))
  exact .inr (hi u (mem_filter.mpr ⟨hu,f⟩))

lemma around_ext {U : Finset (Ext α)}
    (miss : ∀ x ∈ U, F.bottom.top.pos t x ≠ marked y) :
    ∃ a b, betweenGap F.bottom.top (U ∪ ends α) t (marked y) a b := by
  obtain ⟨⟨x,hx,f⟩,⟨z,hz,g⟩⟩ := outer F t y
  apply surround ⟨x,mem_union_right _ hx,f⟩ ⟨z,mem_union_right _ hz,g⟩
  intro w hw
  rcases mem_union.mp hw with a|a
  · exact miss _ a
  simp only [ends,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl
  · exact (show F.bottom.top.pos t (↑(⊥ : WithBot α) : Ext α) < marked y from
      WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe y)).ne
  exact WithTop.coe_ne_top.symm


end GreenSweep
end

/- # Cutting simultaneous encounters along a sweep -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks

variable {α β : Type} [LinearOrder β] {F : Sweep α β} {S V : Finset α}
    {a b c d x w : α} {t u v : ℝ} {y : β}

variable {A M : Finset α} {m : ℕ}

def ties (F : Sweep α β) (A M : Finset α) (t : ℝ) (x : α) : Prop :=
  x ∈ M ∧ ∀ z ∈ M, ∀ v ∈ A, v ∉ M →
    (F.pos t v < F.pos t x → F.pos t v < F.pos t z) ∧
    (F.pos t x < F.pos t v → F.pos t z < F.pos t v)

def encounter (F : Sweep α β) (M : Finset α) (t : ℝ) (x : α) : Event (Ext α) (Ext β) :=
  ⟨t,marked (F.pos t x),M.image marked,M.image marked⟩

lemma ties.prepared (sub : M ⊆ A) (small : 4*M.card ≤ m) (g : ties F A M t x) :
    Ready F.bottom.top (A.image marked) (ends α) m (encounter F M t x) := by
  refine ⟨image_mono _ sub,(Nat.mul_le_mul_left 4 card_image_le).trans small,
    image_mono _ sub,?_⟩
  intro U s dis
  have n : marked x ∉ U := fun h => disjoint_left.mp dis h (mem_image_of_mem marked g.1)
  have miss (p : Ext α) (hp : p ∈ U) : F.bottom.top.pos t p ≠ marked (F.pos t x) := by
    intro e
    have q : p=marked x := F.bottom.top.one t e
    exact n (q ▸ hp)
  obtain ⟨a,b,c⟩ := around_ext miss
  refine ⟨a,b,?_,?_⟩
  · convert! c using 4
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  have eq (w : Ext α) (hw : w ∈ U ∪ ends α) :
      (F.bottom.top.pos t w < marked (F.pos t x) → F.bottom.top.pos t w < marked (F.pos t z)) ∧
      (marked (F.pos t x) < F.bottom.top.pos t w → marked (F.pos t z) < F.bottom.top.pos t w) := by
    rcases mem_union.mp hw with e|e
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp (s e)
      have nv : v ∉ M := fun q => disjoint_left.mp dis e (mem_image_of_mem marked q)
      simp only [marked_pos,marked_lt]
      exact g.2 z hz v hv nv
    simp only [ends,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · have h (u : α) : F.bottom.top.pos t (↑(⊥ : WithBot α) : Ext α) < marked (F.pos t u) :=
        WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)
      exact ⟨fun _ => h z,fun r => False.elim ((h x).not_ge r.le)⟩
    have h (u : α) : marked (F.pos t u) < F.bottom.top.pos t ⊤ := WithTop.coe_lt_top _
    exact ⟨fun r => False.elim ((h x).not_ge r.le),fun _ => h z⟩
  exact ⟨(eq _ c.loc.left).1 c.lo,(eq _ c.loc.right).2 c.hi⟩

lemma pull_set {V : Finset (Ext α)} (s : V ⊆ A.image marked) :
    ∃ B ⊆ A, B.card ≤ V.card ∧ ∀ x, marked x ∈ V → x ∈ B := by
  let B := A.filter fun x => marked x ∈ V
  refine ⟨B,filter_subset ..,?_,?_⟩
  · exact card_le_card_of_injOn marked (fun _ hx => (mem_filter.mp hx).2) marked_inj.injOn
  intro x hx
  obtain ⟨p,hp,e⟩ := mem_image.mp (s hx)
  exact mem_filter.mpr ⟨marked_inj e ▸ hp,hx⟩

theorem cutting_ties {ι : Type} (T : Finset ι) (M : ι → Finset α) (t : ι → ℝ)
    (x : ι → α) (mp : 0 < m) (ma : m ≤ A.card)
    (s : ∀ i ∈ T, M i ⊆ A) (sz : ∀ i ∈ T, 4*(M i).card ≤ m)
    (p : ∀ i ∈ T, ties F A (M i) (t i) (x i)) :
    ∃ G ⊆ T, T.card ≤ 2*G.card ∧ ∃ f : ι → Code (Ext α),
      m^2*(G.image f).card ≤ 24*A.card^2 ∧
      ∀ c ∈ G.image f, ∃ W ⊆ A, W.card ≤ 16*m ∧ ∀ i ∈ G, f i=c → M i ⊆ W := by
  let e (i : ι) := encounter F (M i) (t i) (x i)
  have n := card_image_of_injective A marked_inj
  obtain ⟨G,sub,num,f,few,z⟩ := cutting (A:=A.image marked) T e (ends_size α) mp
    (by rwa [n]) (fun i hi => ties.prepared (s i hi) (sz i hi) (p i hi))
  rw [n] at few
  refine ⟨G,sub,num,f,?_,?_⟩
  · convert! few using 5
  intro c hc
  obtain ⟨V,vs,le,g⟩ := z c (by convert! hc using 3)
  obtain ⟨W,ws,l,q⟩ := pull_set vs
  exact ⟨W,ws,l.trans le,fun i hi eq _ h => q _ (g _ hi eq (mem_image_of_mem _ h))⟩



end GreenSweep
end

/- # An ordered sweep for a real point configuration -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

variable {A : Finset P} {k : ℕ} {L : Latin} {x y z : P} {t u v θ : ℝ}

def horiz (θ : ℝ) (x : P) := x.1+θ*x.2
def alt (θ t : ℝ) (x : P) := x.2-t*horiz θ x

lemma general_view (A : Finset P) :
    ∃ θ : ℝ, Set.InjOn (horiz θ) (↑A : Set P) := by
  let bad (p : P × P) := (p.2.1-p.1.1)/(p.1.2-p.2.2)
  obtain ⟨θ,h⟩ := ((A ×ˢ A).image bad).exists_notMem
  refine ⟨θ,?_⟩
  intro x hx y hy e
  unfold horiz at e
  by_cases q : x.2=y.2
  · rw [q] at e
    exact Prod.ext (add_right_cancel e) q
  exact False.elim (h (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
    (div_eq_iff (sub_ne_zero.mpr q)).mpr (by linarith only [e])⟩))

lemma comparison (lo : t < u) (hi : u < v) (a : alt θ t x ≤ alt θ t y)
    (b : alt θ v x ≤ alt θ v y) :
    alt θ u x ≤ alt θ u y ∧ (alt θ u x=alt θ u y → alt θ t x=alt θ t y) := by
  have q : (v-t)*(alt θ u y - alt θ u x) =
      (v-u)*(alt θ t y-alt θ t x)+(u-t)*(alt θ v y-alt θ v x) := by unfold alt; ring
  have c := mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr a)
  have d := mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr b)
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((add_nonneg c d).trans q.ge) (sub_pos.mpr (lo.trans hi))),?_⟩
  intro e
  apply le_antisymm a
  by_contra! h
  have r := mul_pos (sub_pos.mpr hi) (sub_pos.mpr h)
  rw [e,sub_self,mul_zero] at q
  exact (add_pos_of_pos_of_nonneg r d).ne q

def sweepPos (θ t : ℝ) (x : P) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (alt θ t x,toLex x)

def dualSweep (θ : ℝ) : Sweep P (ℝ ×ₗ (ℝ ×ₗ ℝ)) where
  pos := sweepPos θ
  one _ := fun x y e => toLex.injective (Prod.mk.inj (toLex.injective e)).2
  between := by
    intro t u v a b lo hi g h
    rcases lo.eq_or_lt with rfl|e
    · exact g
    rcases hi.eq_or_lt with rfl|f
    · exact h
    simp only [sweepPos,Prod.Lex.lt_iff',ofLex_toLex] at g h ⊢
    obtain ⟨q,w⟩ := comparison e f g.1 h.1
    exact ⟨q,fun r => g.2 (w r)⟩

def row (A : Finset P) (θ t : ℝ) (x : P) :=
  A.filter fun z => alt θ t z=alt θ t x

lemma row_ties (θ t : ℝ) (h : x ∈ A) :
    ties (dualSweep θ) A (row A θ t x) t x := by
  refine ⟨mem_filter.mpr ⟨h,rfl⟩,?_⟩
  intro z hz w hw n
  have e : alt θ t z=alt θ t x := (mem_filter.mp hz).2
  have q : alt θ t w ≠ alt θ t x := fun p => n (mem_filter.mpr ⟨hw,p⟩)
  simp only [dualSweep,sweepPos,Prod.Lex.lt_iff,ofLex_toLex,e,q,q.symm,false_and,or_false]
  exact ⟨id,id⟩


end GreenSweep
end

/- # Dense triples cluster into small configurations at every scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

lemma row_small (o : Planar A k L) (θ t : ℝ) (x : P) :
    (row A θ t x).card ≤ k := by
  let c : Cut := ⟨-t,1-t*θ,-alt θ t x,by
    by_cases h : t=0
    · exact .inr (by simp [h])
    exact .inl (neg_ne_zero.mpr h)⟩
  apply le_trans _ (cut_zero (capped_of_green o.cap) (Subset.rfl (s:=A)) c)
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨a,?_⟩
  unfold side c
  rw [← b]
  unfold alt horiz
  ring

def meetAt (θ : ℝ) (e : Triple) :=
  (e.2.1.2-e.1.2)/(horiz θ e.2.1-horiz θ e.1)

lemma in_row (o : Planar A k L) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    {e : Triple} (h : e ∈ L.T) :
    let S := row A θ (meetAt θ e) e.1
    e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S := by
  obtain ⟨x,y,z⟩ := valid_all o h
  have n : horiz θ e.2.1-horiz θ e.1 ≠ 0 :=
    sub_ne_zero.mpr (fun f => ((o.valid _ h).1.ne (show (1:Fin 3) ≠ 0 by decide)) (inj y x f))
  let t := meetAt θ e
  have v : alt θ t e.2.1=alt θ t e.1 := by
    have e1 : t*(horiz θ e.2.1-horiz θ e.1)=e.2.1.2-e.1.2 := div_mul_cancel₀ _ n
    unfold alt
    linarith only [e1]
  have w : alt θ t e.2.2=alt θ t e.1 := by
    obtain ⟨s,a⟩ := of_line (x:=e.1) (z:=e.2.2) (b:=e.2.1) (o.col _ h)
    have z' : alt θ t e.2.2=alt θ t e.2.1+s*(alt θ t e.1-alt θ t e.2.1) := by
      conv_lhs => rw [a]
      simp [alt,horiz,GreenBlocks.ray]
      ring
    rw [z',v,sub_self,mul_zero,add_zero]
  exact ⟨mem_filter.mpr ⟨x,rfl⟩,mem_filter.mpr ⟨y,v⟩,mem_filter.mpr ⟨z,w⟩⟩

abbrev CellKey := Code (Ext P)

def cellCover (A : Finset P) (G : Finset Triple) (m : ℕ) (f : Triple → CellKey) :=
  m^2*(G.image f).card ≤ 24*A.card^2 ∧
  ∀ c ∈ G.image f, ∃ W ⊆ A, W.card ≤ 16*m ∧ GreenFreeze.supported (part G f c) W

theorem dual_cut (o : Planar A k L) (s : T ⊆ L.T)
    (mp : 0 < m) (large : 4*k ≤ m) (ma : m ≤ A.card) :
    ∃ G ⊆ T, T.card ≤ 2*G.card ∧ ∃ f : Triple → CellKey, cellCover A G m f := by
  obtain ⟨θ,v⟩ := general_view A
  let M (t : Triple) := row A θ (meetAt θ t) t.1
  obtain ⟨G,sub,num,f,few,q⟩ := cutting_ties (A:=A) (F:=dualSweep θ) T M (meetAt θ)
    Prod.fst mp ma (fun _ _ => filter_subset ..)
    (fun _ _ => (Nat.mul_le_mul_left 4 (row_small o _ _ _)).trans large)
    (fun t ht => row_ties _ _ (valid_all o (s ht)).1)
  refine ⟨G,sub,num,f,?_,?_⟩
  · convert! few using 5
  intro c hc
  obtain ⟨W,ws,n,h⟩ := q c (by convert! hc using 3)
  refine ⟨W,ws,n,?_⟩
  intro t ht
  obtain ⟨a,b⟩ := mem_filter.mp ht
  have g : M t ⊆ W := h _ a b
  obtain ⟨x,y,z⟩ := in_row o v (s (sub a))
  exact ⟨g x,g y,g z⟩



end GreenSweep
end

/- # Retaining dense cells and trimming their weak marks -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {f : Triple → CellKey} {B : ℕ}

def heavyCells (G : Finset Triple) (f : Triple → CellKey) (m B : ℕ) :=
  (G.image f).filter fun c => m^2 ≤ B*(part G f c).card

lemma many_cells (o : cellCover A G m f) (mass : T.card ≤ 2*G.card)
    (cp : 0 < C) (d : A.card^2 ≤ C*T.card) :
    T.card ≤ 4*∑ c ∈ heavyCells G f m (96*C), (part G f c).card := by
  let I := G.image f
  let h (c : CellKey) := (part G f c).card
  let S := heavyCells G f m (96*C)
  have ss : S ⊆ I := filter_subset ..
  have e : G.card=∑ c ∈ I, h c :=
    card_eq_sum_card_fiberwise (s:=G) (t:=I) (f:=f) (fun _ z => mem_image_of_mem _ z)
  have small : (96*C)*(∑ c ∈ I \ S, h c) ≤ 24*A.card^2 := by
    rw [mul_sum]
    have y (c : CellKey) (hc : c ∈ I \ S) : (96*C)*h c ≤ m^2 := by
      obtain ⟨i,u⟩ := mem_sdiff.mp hc
      exact (lt_of_not_ge (fun g => u (mem_filter.mpr ⟨i,g⟩))).le
    apply le_trans (show (∑ c ∈ I \ S, 96*C*h c) ≤ (I \ S).card*m^2 from
      sum_le_card_nsmul _ _ _ y)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)).trans o.1
  have sum : (∑ c ∈ I \ S, h c)+(∑ c ∈ S, h c)=G.card :=
    (sum_sdiff ss).trans e.symm
  change T.card ≤ 4*∑ c ∈ S, h c
  apply Nat.le_of_mul_le_mul_left _ cp
  linarith only [small,d,Nat.mul_le_mul_left C mass,congrArg (C*·) sum]

/-- Every subset carries a proportional share at the *chosen* scale m. -/
def strong (A : Finset P) (T : Finset Triple) (m D : ℕ) :=
  ∀ X ⊆ A, m*X.card ≤ D*(incident T X).card

lemma pruned_cell (sup : supported T A) (small : A.card ≤ 16*m) (d : m^2 ≤ B*T.card) :
    ∃ W ⊆ A, T.card ≤ 2*(internalRecords T W).card ∧
      strong W (internalRecords T W) m (32*B) := by
  let score (W : Finset P) := (↑((32*B)*(internalRecords T W).card):ℤ)-↑(m*W.card)
  obtain ⟨W,hw,mx⟩ := A.powerset.exists_max_image score
    ⟨A,mem_powerset.mpr Subset.rfl⟩
  have ws := mem_powerset.mp hw
  have opt (Y : Finset P) (s : Y ⊆ A) :
      (32*B)*(internalRecords T Y).card+m*W.card ≤
      (32*B)*(internalRecords T W).card+m*Y.card := by
    have e := mx Y (mem_powerset.mpr s)
    unfold score at e
    omega
  by_cases bp : 0 < B
  · refine ⟨W,ws,?_,?_⟩
    · have f := opt A Subset.rfl
      have all : internalRecords T A=T := filter_true_of_mem sup
      rw [all] at f
      apply Nat.le_of_mul_le_mul_left _ bp
      linarith only [f,d,Nat.zero_le (m*W.card),Nat.mul_le_mul_left m small]
    intro X xs
    have p := opt (W \ X) (sdiff_subset.trans ws)
    have cost := Nat.mul_le_mul_left (32*B) (internalRecords_drop T W X)
    have sz : (W \ X).card+X.card=W.card := card_sdiff_add_card_eq_card xs
    linarith only [p,cost,congrArg (m*·) sz]
  have z : m=0 := by rw [Nat.eq_zero_of_not_pos bp,zero_mul] at d; nlinarith
  refine ⟨A,Subset.rfl,?_,fun X _ => by rw [z,zero_mul]; exact Nat.zero_le _⟩
  rw [show internalRecords T A=T from filter_true_of_mem sup]
  omega


end GreenSweep
end

/- # Packing dense partial Latin tables at a prescribed scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {f : Triple → CellKey} {B : ℕ}

structure Chart (A : Finset P) (T : Finset Triple) (m C : ℕ)
    (W : Finset P) (V : Finset Triple) : Prop where
  marks : W ⊆ A
  sub : V ⊆ T
  small : W.card ≤ 16*m
  sup : supported V W
  dense : m^2 ≤ 192*C*V.card
  minimum : strong W V m (3072*C)

lemma take_chart {W : Finset P} (sub : G ⊆ T) (small : W.card ≤ 16*m)
    (ws : W ⊆ A) (sup : supported G W) (d : m^2 ≤ (96*C)*G.card) :
    ∃ B V, Chart A T m C B V ∧ V ⊆ G ∧ G.card ≤ 2*V.card := by
  obtain ⟨B,bs,size,h⟩ := pruned_cell sup small d
  let V := internalRecords G B
  have v : V ⊆ G := filter_subset ..
  refine ⟨B,V,⟨bs.trans ws,v.trans sub,(card_le_card bs).trans small,
    fun _ e => (mem_filter.mp e).2,?_,?_⟩,v,size⟩
  · exact d.trans ((Nat.mul_le_mul_left _ size).trans (le_of_eq (by unfold V;ring)))
  rw [show 3072*C=32*(96*C) by ring]
  exact h

def Pack (A : Finset P) (T : Finset Triple) (m C : ℕ)
    (I : Finset CellKey) (W : CellKey → Finset P) (V : CellKey → Finset Triple) :=
  (∀ i ∈ I, Chart A T m C (W i) (V i)) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j)) ∧
    m^2*I.card ≤ 24*A.card^2 ∧ T.card ≤ 8*∑ i ∈ I, (V i).card

/-- At every scale m, at least an eighth of an arbitrary dense table
splits into dense disjoint record sets with linear minimum degree. -/
theorem pack (o : Planar A k L) (s : T ⊆ L.T)
    (cp : 0 < C) (d : A.card^2 ≤ C*T.card)
    (mp : 0 < m) (large : 4*k ≤ m) (ma : m ≤ A.card) :
    ∃ I W V, Pack A T m C I W V := by
  obtain ⟨G,sub,num,f,u⟩ := dual_cut o s mp large ma
  let I := heavyCells G f m (96*C)
  have pick (i : CellKey) (hi : i ∈ I) :
      ∃ B V, Chart A T m C B V ∧ V ⊆ part G f i ∧ (part G f i).card ≤ 2*V.card := by
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨R,rs,sz,e⟩ := u.2 i a
    exact take_chart ((filter_subset ..).trans sub) sz rs e b
  choose! W V chart cells mass using pick
  refine ⟨I,W,V,chart,?_,?_,?_⟩
  · intro i hi j hj ne
    exact disjoint_left.mpr fun _ a b => ne
      ((mem_filter.mp (cells i hi a)).2.symm.trans (mem_filter.mp (cells j hj b)).2)
  · exact (Nat.mul_le_mul_left _ (card_filter_le ..)).trans u.1
  apply (many_cells u num cp d).trans
  apply (Nat.mul_le_mul_left _ (sum_le_sum mass)).trans
  rw [← mul_sum,← mul_assoc]
  exact le_rfl



end GreenSweep
end

/- # Number of dense cells and the number through any one mark -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

lemma sup_count (s : G ⊆ L.T) (sup : supported G X) :
    G.card ≤ X.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn tipsOf _ (tips_inj s)
  exact fun _ h => mem_product.mpr ⟨(sup _ h).1,(sup _ h).2.2⟩

lemma Pack.lower (s : T ⊆ L.T) (d : A.card^2 ≤ C*T.card) (z : Pack A T m C I W V) :
    A.card^2 ≤ 2048*C*(m^2*I.card) := by
  have up : (∑ i ∈ I, (V i).card) ≤ I.card*(16*m)^2 := by
    apply sum_le_card_nsmul
    intro i hi
    have q := z.1 i hi
    exact (sup_count (q.sub.trans s) q.sup).trans (Nat.pow_le_pow_left q.small 2)
  exact d.trans ((Nat.mul_le_mul_left C (z.2.2.2.trans (Nat.mul_le_mul_left _ up))).trans
    (le_of_eq (by ring)))

lemma incident_count (o : Planar A k L) (s : T ⊆ L.T) (X : Finset P) :
    (incident T X).card ≤ 3*A.card*X.card := by
  have a {M : Latin} {G : Finset Triple} (p : Planar A k M) (g : G ⊆ M.T) :
      (palette G X).card ≤ A.card*X.card :=
    size_le p ((filter_subset ..).trans g) (fun _ h => (mem_filter.mp h).2)
  apply (covered T X).trans
  apply (Nat.add_le_add (Nat.add_le_add (a o s) (a (next_planar o) (spin_sub s)))
    (a (next_planar (next_planar o)) (spin_sub (spin_sub s)))).trans
  exact le_of_eq (by ring)

lemma pack_pay {ι τ : Type} [DecidableEq ι] [DecidableEq τ] {J : Finset ι}
    {B : Finset τ} {Q : ι → Finset τ} (s : ∀ i ∈ J, Q i ⊆ B)
    (sep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Q i) (Q j)) :
    (∑ i ∈ J, (Q i).card) ≤ B.card := by
  rw [← bundle_size]
  apply card_le_card_of_injOn Prod.snd
  · intro p h
    obtain ⟨a,b⟩ := mem_bundle.mp h
    exact s _ a b
  intro p hp q hq e
  obtain ⟨a,b⟩ := mem_bundle.mp hp
  obtain ⟨c,d⟩ := mem_bundle.mp hq
  refine Prod.ext (by_contra ?_) e
  intro h
  exact disjoint_left.mp (sep _ a _ c h) b (e.symm ▸ d)

lemma Pack.frequency (o : Planar A k L) (s : T ⊆ L.T) (z : Pack A T m C I W V)
    (X : Finset P) :
    m*(∑ i ∈ I, ((W i) ∩ X).card) ≤ 9216*C*A.card*X.card := by
  let Q (i : CellKey) := incident (V i) (W i ∩ X)
  have st (i : CellKey) (hi : i ∈ I) : Q i ⊆ incident T X := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(z.1 i hi).sub a,b.imp (fun h => (mem_inter.mp h).2)
      (Or.imp (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2))⟩
  have sep (i) (hi : i ∈ I) (j) (hj : j ∈ I) (h : i ≠ j) : Disjoint (Q i) (Q j) :=
    Disjoint.mono (filter_subset ..) (filter_subset ..) (z.2.1 i hi j hj h)
  have up : (∑ i ∈ I, (Q i).card) ≤ 3*A.card*X.card :=
    (pack_pay st sep).trans (incident_count o s X)
  rw [mul_sum]
  apply (sum_le_sum (s:=I) fun i hi => (z.1 i hi).minimum _ (inter_subset_left (s₂:=X))).trans
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left _ up).trans (le_of_eq (by ring))


end GreenSweep
end

/- # The overlap of disjoint charts is controlled by labelled four-cycles -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

lemma sup_spin (h : supported G X) : supported (spin G) X := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨a,b,c⟩ := h _ hu
  exact ⟨b,c,a⟩

def cycleSum (T : Finset Triple) (X : Finset P) :=
    (rectangles (palette T X)).card+(rectangles (palette (spin T) X)).card+
      (rectangles (palette (spin (spin T)) X)).card

lemma fourth_three {x y z a b c D : ℕ} (p : x^4 ≤ D*a) (q : y^4 ≤ D*b) (r : z^4 ≤ D*c) :
    (x+y+z)^4 ≤ 3^4*D*(a+b+c) := by
  let m := max (max x y) z
  have g : m^4 ≤ D*(a+b+c) := by
    unfold m
    simp only [mul_add]
    rcases max_choice (max x y) z with s|s <;> rw [s]
    · rcases max_choice x y with t|t <;> rw [t] <;> omega
    omega
  apply (Nat.pow_le_pow_left (show x+y+z ≤ 3*m by unfold m;omega) 4).trans
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ g

lemma incident_fourth (s : G ⊆ L.T) (sup : supported G Y) (X : Finset P) :
    (incident G X).card^4 ≤ 3^4*Y.card^4*cycleSum G X := by
  have h {M : Latin} {U : Finset Triple} (su : U ⊆ M.T) (v : supported U Y) :
      (palette U X).card^4 ≤ Y.card^4*(rectangles (palette U X)).card :=
    local_lower ((filter_subset ..).trans su) (fun _ z => v _ (mem_filter.mp z).1)
  apply (Nat.pow_le_pow_left (covered G X) _).trans
  exact fourth_three (h s sup) (h (M:=nextTable L) (spin_sub s) (sup_spin sup))
    (h (M:=nextTable (nextTable L)) (spin_sub (spin_sub s)) (sup_spin (sup_spin sup)))

def coefficient (C : ℕ) := (3072*C)^4*3^4*16^4

lemma Chart.moment (s : T ⊆ L.T) (p : Chart A T m C Y G) (mp : 0 < m) (X : Finset P) :
    (Y ∩ X).card^4 ≤ coefficient C*cycleSum G X := by
  have g : incident G (Y ∩ X) ⊆ incident G X := by
    intro t ht
    obtain ⟨u,v⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨u,v.imp (fun h => (mem_inter.mp h).2)
      (Or.imp (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2))⟩
  have h := (p.minimum (Y ∩ X) inter_subset_left).trans
    (Nat.mul_le_mul_left _ (card_le_card g))
  have b := (incident_fourth (p.sub.trans s) p.sup X).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.small 4)))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos mp 4)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left h 4).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ b).trans (le_of_eq (by unfold coefficient; ring))


end GreenSweep
end

/- # A fourth moment estimate for arbitrary mark sets -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

def separated (I : Finset CellKey) (T : Finset Triple) (V : CellKey → Finset Triple) :=
  (∀ i ∈ I, V i ⊆ T) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j))

lemma separated.rotate (h : separated I T V) : separated I (spin T) (spin ∘ V) := by
  refine ⟨fun i hi => spin_sub (h.1 i hi),?_⟩
  intro i hi j hj e
  apply disjoint_left.mpr
  intro t a b
  obtain ⟨u,hu,rfl⟩ := mem_image.mp a
  obtain ⟨v,hv,g⟩ := mem_image.mp b
  have eq : v=u := congrArg (fun w => turn (turn w)) g
  exact disjoint_left.mp (h.2 i hi j hj e) hu (eq ▸ hv)

lemma separated.pay (h : separated I T V) (X : Finset P) :
    (∑ i ∈ I, (rectangles (palette (V i) X)).card) ≤ (rectangles (palette T X)).card := by
  apply pack_pay (fun i hi => rect_sub (filter_subset_filter _ (h.1 i hi)))
  intro i hi j hj ne
  exact disjoint_left.mpr fun _ a b => disjoint_left.mp (h.2 i hi j hj ne)
    (mem_filter.mp (mem_bundle.mp a).1).1 (mem_filter.mp (mem_bundle.mp b).1).1

lemma separated.total (h : separated I T V) (X : Finset P) :
    (∑ i ∈ I, cycleSum (V i) X) ≤ cycleSum T X := by
  simp only [cycleSum,sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (h.pay X) (h.rotate.pay X)) (h.rotate.rotate.pay X)

def loadAt (I : Finset CellKey) (W : CellKey → Finset P) (X : Finset P) :=
  ∑ i ∈ I, (W i ∩ X).card^4

theorem Pack.moment (s : T ⊆ L.T) (z : Pack A T m C I W V) (mp : 0 < m) (X : Finset P) :
    loadAt I W X ≤ coefficient C*cycleSum T X := by
  have e : separated I T V := ⟨fun i hi => (z.1 i hi).sub,z.2.1⟩
  apply (sum_le_sum (s:=I) fun i hi => (z.1 i hi).moment s mp X).trans
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (e.total X)

lemma cycle_role (xs : X ⊆ A) (sz : X.card ≤ m)
    (many : A.card*m^3 ≤ D*cycleSum T X) : anyRole T A m (3*D) := by
  by_contra e
  have a : (3*D)*(rectangles (palette T X)).card < A.card*m^3 :=
    lt_of_not_ge (fun g => e (.inl ⟨X,xs,sz,g⟩))
  have b : (3*D)*(rectangles (palette (spin T) X)).card < A.card*m^3 :=
    lt_of_not_ge (fun g => e (.inr (.inl ⟨X,xs,sz,g⟩)))
  have c : (3*D)*(rectangles (palette (spin (spin T)) X)).card < A.card*m^3 :=
    lt_of_not_ge (fun g => e (.inr (.inr ⟨X,xs,sz,g⟩)))
  unfold cycleSum at many
  linarith only [a,b,c,many]

theorem Pack.many_cycles (s : T ⊆ L.T) (z : Pack A T m C I W V)
    (mp : 0 < m) (xs : X ⊆ A) (sz : X.card ≤ 16*m)
    (many : A.card*m^3 ≤ D*loadAt I W X) :
    anyRole T A (16*m) (3*(16^3*D*coefficient C)) := by
  apply cycle_role xs sz
  have p := many.trans (Nat.mul_le_mul_left D (z.moment s mp X))
  exact le_trans (le_of_eq (by ring : A.card*(16*m)^3=16^3*(A.card*m^3)))
    ((Nat.mul_le_mul_left _ p).trans (le_of_eq (by ring)))



end GreenSweep
end

/- # Numerical and lexicographic sides of a gap -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A M X Y : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple}
  {t u v θ : ℝ} {a b : Ext P} {x y z p q : P} {S U : Finset (Ext P)}

abbrev Rank := ℝ ×ₗ (ℝ ×ₗ ℝ)
abbrev Lift (θ : ℝ) : Sweep (Ext P) (Ext Rank) := (dualSweep θ).bottom.top

def lvl (θ t : ℝ) (x : P) := marked (sweepPos θ t x)

lemma at_mark (θ t : ℝ) (x : P) : (Lift θ).pos t (marked x)=lvl θ t x := rfl

lemma lvl_le (h : lvl θ t x ≤ lvl θ t y) : alt θ t x ≤ alt θ t y :=
  Prod.Lex.monotone_fst _ _ (WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp h))

lemma lvl_lt (h : alt θ t x < alt θ t y) : lvl θ t x < lvl θ t y :=
  marked_lt.mpr (Prod.Lex.lt_iff.mpr (.inl h))

lemma regular_anchor (h : lvl θ t x ≤ (Lift θ).pos t a)
    (g : (Lift θ).pos t a ≤ lvl θ t y) : ∃ p : P, a=marked p := by
  induction a using WithTop.recTopCoe with
  | top => exact False.elim ((WithTop.coe_lt_top _).not_ge g)
  | coe a =>
    induction a using WithBot.recBotCoe with
    | bot => exact False.elim ((show (Lift θ).pos t (↑(⊥ : WithBot P) : Ext P) < lvl θ t x from
        WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)).not_ge h)
    | coe p => exact ⟨p,rfl⟩

lemma between_weak (lo : t ≤ u) (hi : u ≤ v) (l : alt θ t x ≤ alt θ t y)
    (r : alt θ v x ≤ alt θ v y) : alt θ u x ≤ alt θ u y := by
  rcases lo.eq_or_lt with rfl|e
  · exact l
  rcases hi.eq_or_lt with rfl|f
  · exact r
  exact (comparison e f l r).1

lemma between_strict (lo : t ≤ u) (hi : u ≤ v) (l : alt θ t x < alt θ t y)
    (r : alt θ v x < alt θ v y) : alt θ u x < alt θ u y := by
  rcases lo.eq_or_lt with rfl|e
  · exact l
  rcases hi.eq_or_lt with rfl|f
  · exact r
  have g := comparison e f l.le r.le
  exact lt_of_le_of_ne g.1 (fun h => l.ne (g.2 h))

def strictGap (θ t : ℝ) (a b : Ext P) (x : P) :=
  insideAt (Lift θ) t a b (marked x) ∧
  (∀ p : P, a=marked p → alt θ t p < alt θ t x) ∧
  (∀ q : P, b=marked q → alt θ t x < alt θ t q)

lemma strictGap.width (h : strictGap θ t (marked p) (marked q) x) :
    alt θ t p < alt θ t q := (h.2.1 _ rfl).trans (h.2.2 _ rfl)

lemma strict_of_gap (h : betweenGap (Lift θ) (U ∪ ends P) t (lvl θ t x) a b)
    (d : ∀ p : P, marked p ∈ U → alt θ t p ≠ alt θ t x) : strictGap θ t a b x := by
  have ordinary {w : P} (g : marked w ∈ U ∪ ends P) : marked w ∈ U := by
    rcases mem_union.mp g with f|f
    · exact f
    simp [ends,marked] at f
  refine ⟨⟨h.lo,h.hi⟩,?_,?_⟩
  · rintro p rfl
    exact lt_of_le_of_ne (lvl_le h.lo.le) (d p (ordinary h.loc.left))
  rintro q rfl
  exact lt_of_le_of_ne (lvl_le h.hi.le) (d q (ordinary h.loc.right)).symm

lemma strictGap.eq_height (h : strictGap θ t a b x) (eq : alt θ t x=alt θ t y)
    (v : insideAt (Lift θ) t a b (marked y)) : strictGap θ t a b y :=
  ⟨v,fun p g => (h.2.1 p g).trans_eq eq,fun q g => eq.symm.trans_lt (h.2.2 q g)⟩


end GreenSweep
end

/- # A nonconflicting mark stays on the same side of the gap -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A M X Y : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple}
  {t u v θ : ℝ} {a b : Ext P} {x y z p q : P} {S U : Finset (Ext P)}

lemma crosses_middle (h : t ≤ v) (s : alt θ t p < alt θ t q) (e : alt θ v p < alt θ v q)
    (side : (alt θ t z ≤ alt θ t p ∧ alt θ v q ≤ alt θ v z) ∨
      (alt θ t q ≤ alt θ t z ∧ alt θ v z ≤ alt θ v p)) :
    ∃ u ∈ Set.Icc t v, insideAt (Lift θ) u (marked p) (marked q) (marked z) := by
  let f (r : ℝ) := 2*alt θ r z-alt θ r p-alt θ r q
  have cont : ContinuousOn f (Set.Icc t v) := by unfold f alt;fun_prop
  have r : 0 ∈ f '' Set.Icc t v := by
    rcases side with ⟨l,m⟩|⟨l,m⟩
    · exact intermediate_value_Icc h cont (show (0:ℝ) ∈ Set.Icc (f t) (f v) from
        ⟨by unfold f;linarith only [l,s],by unfold f;linarith only [m,e]⟩)
    exact intermediate_value_Icc' h cont (show (0:ℝ) ∈ Set.Icc (f v) (f t) from
      ⟨by unfold f;linarith only [m,e],by unfold f;linarith only [l,s]⟩)
  obtain ⟨u,i,g⟩ := r
  have w := between_strict i.1 i.2 s e
  unfold f at g
  exact ⟨u,i,lvl_lt (by linarith only [w,g] : alt θ u p < alt θ u z),
    lvl_lt (by linarith only [w,g] : alt θ u z < alt θ u q)⟩

def sameOutside (θ t v : ℝ) (a b : Ext P) (z : P) :=
  (∃ p : P, a=marked p ∧ alt θ t z ≤ alt θ t p ∧ alt θ v z ≤ alt θ v p) ∨
  (∃ q : P, b=marked q ∧ alt θ t q ≤ alt θ t z ∧ alt θ v q ≤ alt θ v z)

lemma one_side (g : strictGap θ t a b x) (no : ¬ insideAt (Lift θ) t a b (marked z)) :
    (∃ p : P, a=marked p ∧ alt θ t z ≤ alt θ t p) ∨
    (∃ q : P, b=marked q ∧ alt θ t q ≤ alt θ t z) := by
  rcases le_or_gt (lvl θ t z) ((Lift θ).pos t a) with e|e
  · obtain ⟨p,rfl⟩ := regular_anchor e g.1.1.le
    exact .inl ⟨p,rfl,lvl_le e⟩
  have w : (Lift θ).pos t b ≤ lvl θ t z := le_of_not_gt (fun h => no ⟨e,h⟩)
  obtain ⟨q,rfl⟩ := regular_anchor g.1.2.le w
  exact .inr ⟨q,rfl,lvl_le w⟩

lemma no_switch (h : t ≤ v) (s : strictGap θ t a b x) (e : strictGap θ v a b y)
    (g : betweenGap (Lift θ) S t (lvl θ t x) a b) (p : stays (Lift θ) S t v a b)
    (no : ¬ conflicts (Lift θ) S t (lvl θ t x) (marked z)) : sameOutside θ t v a b z := by
  have nr (u : ℝ) (i : u ∈ Set.Icc t v) : ¬ insideAt (Lift θ) u a b (marked z) :=
    fun r => no ⟨a,b,u,g,⟨p.1.convex i.1 i.2,p.2.convex i.1 i.2⟩,r⟩
  rcases one_side s (nr t ⟨le_rfl,h⟩) with ⟨a',rfl,f⟩|⟨b',rfl,f⟩ <;>
    rcases one_side e (nr v ⟨h,le_rfl⟩) with ⟨a'',eq,r⟩|⟨b'',eq,r⟩
  · obtain rfl := marked_inj eq
    exact .inl ⟨a',rfl,f,r⟩
  · subst b
    obtain ⟨u,i,w⟩ := crosses_middle h s.width e.width (.inl ⟨f,r⟩)
    exact False.elim (nr u i w)
  · subst a
    obtain ⟨u,i,w⟩ := crosses_middle h s.width e.width (.inr ⟨f,r⟩)
    exact False.elim (nr u i w)
  obtain rfl := marked_inj eq
  exact .inr ⟨b',rfl,f,r⟩


end GreenSweep
end

/- # Four affine cuts separate the cell from the rest of the sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A M X Y : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple}
  {t u v θ : ℝ} {a b : Ext P} {x y z p q : P} {S U : Finset (Ext P)}

def separates (u : Cut) (x z : P) :=
  (side u x ≤ 0 ∧ 0 ≤ side u z) ∨ (side u z ≤ 0 ∧ 0 ≤ side u x)

def Collar (A X : Finset P) (m : ℕ) :=
  ∃ H ⊆ A, H.card ≤ 16*m ∧ ∃ Q : Finset Cut, Q.card ≤ 4 ∧
    ∀ x ∈ X, ∀ z ∈ A, z ∉ H → ∃ q ∈ Q, separates q x z

lemma Collar.mono (h : Collar A Y m) (s : X ⊆ Y) : Collar A X m := by
  obtain ⟨H,f,g,Q,q,e⟩ := h
  exact ⟨H,f,g,Q,q,fun x hx => e x (s hx)⟩

def boundary (θ t : ℝ) (x : P) : Cut := ⟨-t,1-t*θ,-alt θ t x,by
  by_cases h : t=0
  · exact .inr (by simp [h])
  exact .inl (neg_ne_zero.mpr h)⟩

lemma side_boundary (θ t : ℝ) (x z : P) :
    side (boundary θ t x) z=alt θ t z-alt θ t x := by
  simp only [side,boundary,alt,horiz]
  ring

def walls (θ t v : ℝ) (a b : Ext P) : Finset Cut :=
  let p := Function.invFun marked a
  let q := Function.invFun marked b
  {boundary θ t p,boundary θ v p,boundary θ t q,boundary θ v q}

lemma walls_card (θ t v : ℝ) (a b : Ext P) : (walls θ t v a b).card ≤ 4 := by
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  exact (card_insert_le ..).trans (by simp)

lemma split_by_walls (lo : t ≤ u) (hi : u ≤ v) (g : strictGap θ u a b x)
    (out : sameOutside θ t v a b z) : ∃ c ∈ walls θ t v a b, separates c x z := by
  have mark (w : P) : Function.invFun marked (marked w)=w := Function.leftInverse_invFun marked_inj w
  rcases out with ⟨p,rfl,e,f⟩|⟨q,rfl,e,f⟩
  · have a := g.2.1 p rfl
    by_cases h : alt θ t p ≤ alt θ t x
    · refine ⟨boundary θ t p,by simp [walls,mark],.inr ?_⟩
      rw [side_boundary,side_boundary]
      exact ⟨sub_nonpos.mpr e,sub_nonneg.mpr h⟩
    have r : alt θ v p ≤ alt θ v x := le_of_not_gt (fun b =>
      a.not_ge (between_weak lo hi (lt_of_not_ge h).le b.le))
    refine ⟨boundary θ v p,by simp [walls,mark],.inr ?_⟩
    rw [side_boundary,side_boundary]
    exact ⟨sub_nonpos.mpr f,sub_nonneg.mpr r⟩
  have b := g.2.2 q rfl
  by_cases h : alt θ t x ≤ alt θ t q
  · refine ⟨boundary θ t q,by simp [walls,mark],.inl ?_⟩
    rw [side_boundary,side_boundary]
    exact ⟨sub_nonpos.mpr h,sub_nonneg.mpr e⟩
  have r : alt θ v x ≤ alt θ v q := le_of_not_gt (fun a =>
    b.not_ge (between_weak lo hi (lt_of_not_ge h).le a.le))
  refine ⟨boundary θ v q,by simp [walls,mark],.inl ?_⟩
  rw [side_boundary,side_boundary]
  exact ⟨sub_nonpos.mpr r,sub_nonneg.mpr f⟩


end GreenSweep
end

/- # Strict numerical gaps for the selected records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A M X Y : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple}
  {t u v θ : ℝ} {a b : Ext P} {x y z p q : P} {S U : Finset (Ext P)}

def wallset (U : Finset (Ext P)) := U ∪ ends P
def pointRow (A : Finset P) (θ : ℝ) (e : Triple) := row A θ (meetAt θ e) e.1
def eventAt (A : Finset P) (θ : ℝ) (e : Triple) :=
  encounter (dualSweep θ) (pointRow A θ e) (meetAt θ e) e.1
def shadow (A : Finset P) (θ : ℝ) (U : Finset (Ext P)) (e : Triple) :=
  A.filter fun x => conflicts (Lift θ) (wallset U) (meetAt θ e) (lvl θ (meetAt θ e) e.1)
    (marked x)

structure Guard (A : Finset P) (θ : ℝ) (U : Finset (Ext P)) (m : ℕ) (e : Triple)
    (a b : Ext P) : Prop where
  gap : betweenGap (Lift θ) (wallset U) (meetAt θ e) (lvl θ (meetAt θ e) e.1) a b
  width : (shadow A θ U e).card ≤ 16*m
  first : strictGap θ (meetAt θ e) a b e.1
  data : ∀ x ∈ pointRow A θ e, strictGap θ (meetAt θ e) a b x

variable {e h : Triple} {c d : Ext P}

lemma have_guard (us : U ⊆ A.image marked)
    (r : Ready (Lift θ) (A.image marked) (ends P) m (eventAt A θ e))
    (p : safe (Lift θ) (A.image marked) (ends P) m (eventAt A θ e) U) :
    ∃ a b, Guard A θ U m e a b := by
  obtain ⟨a,b,g,y⟩ := r.gaps U us p.1
  have g' : betweenGap (Lift θ) (wallset U) (meetAt θ e) (lvl θ (meetAt θ e) e.1) a b := by
    unfold wallset
    convert! g using 4
  have ink {x : P} (hx : x ∈ pointRow A θ e) : marked x ∈ (eventAt A θ e).carrier := by
    have ok := mem_image_of_mem marked hx
    unfold eventAt encounter
    convert! ok using 4
  have miss (x : P) (hx : marked x ∈ U) : alt θ (meetAt θ e) x ≠ alt θ (meetAt θ e) e.1 := by
    intro eq
    have mem : x ∈ A := by
      obtain ⟨w,hw,k⟩ := mem_image.mp (us hx)
      exact marked_inj k ▸ hw
    have v : x ∈ pointRow A θ e := mem_filter.mpr ⟨mem,eq⟩
    exact disjoint_left.mp p.1 hx (ink v)
  have w := strict_of_gap g' miss
  refine ⟨a,b,g',?_,w,?_⟩
  · apply le_trans _ p.2
    apply card_le_card_of_injOn marked _ marked_inj.injOn
    intro x hx
    obtain ⟨s,t⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem _ s,?_⟩
    unfold wallset at t
    convert! t using 5
  intro x hx
  exact w.eq_height (mem_filter.mp hx).2.symm (y _ (ink hx))

def gateKey (θ : ℝ) (U : Finset (Ext P)) (e : Triple) (a b : Ext P) :=
  encode (Lift θ) (wallset U) (meetAt θ e) a b

lemma Guard.identify (g : Guard A θ U m e a b) (k : Guard A θ U m h c d)
    (p : gateKey θ U e a b=gateKey θ U h c d) :
    a=c ∧ b=d ∧ stays (Lift θ) (wallset U) (meetAt θ e) (meetAt θ h) a b := by
  obtain ⟨r,s,f,t⟩ := read_code g.gap.loc k.gap.loc p
  exact ⟨r,s,f,t⟩

lemma Guard.support (g : Guard A θ U m e a b) (k : Guard A θ U m h c d)
    (p : gateKey θ U e a b=gateKey θ U h c d) : pointRow A θ h ⊆ shadow A θ U e := by
  obtain ⟨rfl,rfl,s⟩ := g.identify k p
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,a,b,_,g.gap,s,(k.data x hx).1⟩


end GreenSweep
end

/- # The envelope of a group of selected events -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A M X Y : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple}
  {t u v θ : ℝ} {a b : Ext P} {x y z p q : P} {S U : Finset (Ext P)}

variable {f : Triple → CellKey}

lemma guard_cell (o : Planar A k L) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    (sub : G ⊆ L.T) (a b : Triple → Ext P)
    (g : ∀ i ∈ G, Guard A θ U m i (a i) (b i))
    (key : ∀ i ∈ G, ∀ j ∈ G, gateKey θ U i (a i) (b i)=gateKey θ U j (a j) (b j))
    (n : G.Nonempty) :
    ∃ W ⊆ A, W.card ≤ 16*m ∧ supported G W ∧ Collar A W m := by
  let W := G.biUnion (pointRow A θ)
  obtain ⟨e,he,lo⟩ := G.exists_min_image (meetAt θ) n
  obtain ⟨f,hf,hi⟩ := G.exists_max_image (meetAt θ) n
  let V := shadow A θ U e
  have vs : V ⊆ A := filter_subset ..
  have w : W ⊆ V := biUnion_subset.mpr fun i h => (g e he).support (g i h) (key e he i h)
  have vn : V.card ≤ 16*m := (g e he).width
  refine ⟨W,w.trans vs,(card_le_card w).trans vn,?_,V,vs,vn,
    walls θ (meetAt θ e) (meetAt θ f) (a e) (b e),walls_card ..,?_⟩
  · intro j hj
    have le : pointRow A θ j ⊆ W := subset_biUnion_of_mem (pointRow A θ) hj
    obtain ⟨x,y,z⟩ := in_row o inj (sub hj)
    exact ⟨le x,le y,le z⟩
  intro x hx z hz nz
  have no : ¬ conflicts (Lift θ) (wallset U) (meetAt θ e)
      (lvl θ (meetAt θ e) e.1) (marked z) := fun r => nz (mem_filter.mpr ⟨hz,r⟩)
  obtain ⟨p,q,s⟩ := (g e he).identify (g f hf) (key e he f hf)
  have later : strictGap θ (meetAt θ f) (a e) (b e) f.1 := by rw [p,q];exact (g f hf).first
  have h := no_switch (lo f hf) (g e he).first later (g e he).gap s no
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  obtain ⟨d,r,_⟩ := (g e he).identify (g j hj) (key e he j hj)
  apply split_by_walls (lo j hj) (hi j hj) _ h
  rw [d,r]
  exact (g j hj).data _ hx

def surrounded (A : Finset P) (G : Finset Triple) (m : ℕ) (f : Triple → CellKey) :=
  m^2*(G.image f).card ≤ 24*A.card^2 ∧
  ∀ c ∈ G.image f, ∃ W ⊆ A, W.card ≤ 16*m ∧ supported (part G f c) W ∧ Collar A W m

lemma surrounded.cover (h : surrounded A G m f) : cellCover A G m f := by
  refine ⟨h.1,?_⟩
  intro j hj
  obtain ⟨W,ws,n,g,_⟩ := h.2 j hj
  exact ⟨W,ws,n,g⟩

theorem surround_cells (o : Planar A k L) (s : T ⊆ L.T)
    (mp : 0 < m) (large : 4*k ≤ m) (ma : m ≤ A.card) :
    ∃ G ⊆ T, T.card ≤ 2*G.card ∧ ∃ f : Triple → CellKey, surrounded A G m f := by
  obtain ⟨θ,v⟩ := general_view A
  let R := A.image marked
  let E := eventAt A θ
  let F := Lift θ
  have r (i : Triple) (hi : i ∈ T) : Ready F R (ends P) m (E i) := by
    have q := ties.prepared (A:=A) (filter_subset ..) ((Nat.mul_le_mul_left 4
      (row_small o θ (meetAt θ i) i.1)).trans large)
      (row_ties θ (meetAt θ i) (valid_all o (s hi)).1)
    unfold R
    convert! q using 3
  have n : R.card=A.card := card_image_of_injective A marked_inj
  obtain ⟨U,us,len,num⟩ := retain T E mp (A:=R) (by rwa [n]) r
  let G := T.filter fun i => safe F R (ends P) m (E i) U
  have sub : G ⊆ T := filter_subset ..
  have pick (i : Triple) (hi : i ∈ G) : ∃ a b, Guard A θ U m i a b :=
    have_guard us (r _ (sub hi)) (mem_filter.mp hi).2
  choose! a b g using pick
  let f (i : Triple) := gateKey θ U i (a i) (b i)
  have hit : G.image f ⊆ codes (wallset U) := image_subset_iff.mpr fun i hi => (by
    have u := encode_mem (g _ hi).gap.loc
    convert! u using 3)
  have cost : m^2*(codes (wallset U)).card ≤ 24*A.card^2 := by
    have k := codes_bound (ends_size P) (A:=R) (U:=U)
      (by rw [len];exact Nat.mul_div_le ..) (by rwa [n])
    rw [n] at k
    unfold wallset
    convert! k using 6
  refine ⟨G,sub,num,f,(Nat.mul_le_mul_left _ (card_le_card hit)).trans cost,?_⟩
  intro c hc
  obtain ⟨i,hi,eq⟩ := mem_image.mp hc
  exact guard_cell o v ((filter_subset ..).trans (sub.trans s)) a b (U:=U)
    (fun _ h => g _ (mem_filter.mp h).1)
    (fun _ h _ j => (mem_filter.mp h).2.trans (mem_filter.mp j).2.symm)
    ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩



end GreenSweep
end

/- # Packing with four affine tests for each cell -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

def geometricPack (A : Finset P) (T : Finset Triple) (m C : ℕ)
    (I : Finset CellKey) (W : CellKey → Finset P) (V : CellKey → Finset Triple) :=
  Pack A T m C I W V ∧ ∀ i ∈ I, Collar A (W i) m

theorem pack_with_walls (o : Planar A k L) (s : T ⊆ L.T)
    (cp : 0 < C) (d : A.card^2 ≤ C*T.card)
    (mp : 0 < m) (large : 4*k ≤ m) (ma : m ≤ A.card) :
    ∃ I W V, geometricPack A T m C I W V := by
  obtain ⟨G,sub,num,f,u⟩ := surround_cells o s mp large ma
  let I := heavyCells G f m (96*C)
  have pick (i : CellKey) (hi : i ∈ I) :
      ∃ B V, Chart A T m C B V ∧ V ⊆ part G f i ∧ (part G f i).card ≤ 2*V.card ∧ Collar A B m := by
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨R,rs,sz,e,h⟩ := u.2 i a
    obtain ⟨P,ps,n,r⟩ := pruned_cell e sz b
    let B := internalRecords (part G f i) P
    have v : B ⊆ part G f i := filter_subset ..
    refine ⟨P,B,⟨ps.trans rs,v.trans ((filter_subset ..).trans sub),(card_le_card ps).trans sz,
      fun _ w => (mem_filter.mp w).2,?_,?_⟩,v,n,h.mono ps⟩
    · exact b.trans ((Nat.mul_le_mul_left _ n).trans (le_of_eq (by unfold B;ring)))
    rw [show 3072*C=32*(96*C) by ring]
    exact r
  choose! W V chart cells mass wall using pick
  refine ⟨I,W,V,⟨chart,?_,?_,?_⟩,wall⟩
  · intro i hi j hj ne
    exact disjoint_left.mpr fun _ a b => ne
      ((mem_filter.mp (cells i hi a)).2.symm.trans (mem_filter.mp (cells j hj b)).2)
  · exact (Nat.mul_le_mul_left _ (card_filter_le ..)).trans u.1
  apply (many_cells u.cover num cp d).trans
  apply (Nat.mul_le_mul_left _ (sum_le_sum mass)).trans
  rw [← mul_sum,← mul_assoc]
  exact le_rfl



end GreenSweep
end

/- # A small envelope meets only a few large blocks -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {J R : ℕ} {U : Partition X m}

lemma witnesses_cross {q : Cut} {x z : P} (xz : U.group x=U.group z)
    (hx : x ∈ X) (hz : z ∈ X) (e : separates q x z) :
    U.group x ∈ crosses X U q := by
  rcases e with ⟨l,r⟩|⟨l,r⟩
  · exact cross_of X U q hx hz xz.symm l r
  rw [xz]
  exact cross_of X U q hz hx xz l r

lemma count_walls (reg : regularBlocks X U J) {Q : Finset Cut} (sz : Q.card ≤ 4) :
    (Q.biUnion (crosses X U)).card ≤ 4*J := by
  apply card_biUnion_le.trans
  exact le_trans (show (∑ q ∈ Q, (crosses X U q).card) ≤ Q.card*J from
    sum_le_card_nsmul _ _ _ (fun q _ => reg.2 q)) (Nat.mul_le_mul_right _ sz)

def smallZone (U : Partition X m) (R : ℕ) :=
  X.filter fun x => R*(part X U.group (U.group x)).card < m

lemma trash_cost (reg : regularBlocks X U J) (R : ℕ) :
    R*(smallZone U R).card ≤ J*X.card := by
  have sub : smallZone U R ⊆ X := filter_subset ..
  have e : (smallZone U R).card =
      ∑ i ∈ X.image U.group, (part (smallZone U R) U.group i).card :=
    card_eq_sum_card_fiberwise (s:=smallZone U R) (t:=X.image U.group)
      (f:=U.group) (fun _ hx => mem_image_of_mem _ (sub hx))
  rw [e,mul_sum]
  apply le_trans _ reg.1
  rw [mul_comm m]
  apply sum_le_card_nsmul
  intro i _
  by_cases ne : (part (smallZone U R) U.group i).Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have d := (mem_filter.mp a).2
    rw [b] at d
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans d.le
  simp [not_nonempty_iff_eq_empty.mp ne]

lemma contained_parts (U : Partition X m) (R : ℕ) {H : Finset P}
    {B : Finset ℕ} (size : H.card ≤ 16*m) (mp : 0 < m)
    (c : ∀ i ∈ B, part X U.group i ⊆ H ∧ m ≤ R*(part X U.group i).card) :
    B.card ≤ 16*R := by
  have partSub (i) (hi : i ∈ B) :
      part X U.group i ⊆ part H U.group i := by
    intro x hx
    exact mem_filter.mpr ⟨(c i hi).1 hx,(mem_filter.mp hx).2⟩
  let Z := H.filter fun x => U.group x ∈ B
  have eq : Z.card=∑ i ∈ B, (part Z U.group i).card :=
    card_eq_sum_card_fiberwise (s:=Z) (t:=B) (f:=U.group) (fun _ h => (mem_filter.mp h).2)
  have pay : B.card*m ≤ R*Z.card := by
    rw [eq,mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    apply (c i hi).2.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp (partSub i hi hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,b.symm ▸ hi⟩,b⟩
  apply Nat.le_of_mul_le_mul_right _ mp
  exact (pay.trans (Nat.mul_le_mul_left _ ((card_filter_le ..).trans size))).trans
    (le_of_eq (by ring))

def common (U : Partition X m) (R : ℕ) (Y : Finset P) := (Y ∩ X) \ smallZone U R

lemma large_blocks (reg : regularBlocks X U J) (xs : X ⊆ A)
    (h : Collar A Y m) (R : ℕ) (mp : 0 < m) :
    ((common U R Y).image U.group).card ≤ 4*J+16*R := by
  obtain ⟨H,_,size,Q,qc,f⟩ := h
  let D := Q.biUnion (crosses X U)
  let B := (common U R Y).image U.group
  have few : (B \ D).card ≤ 16*R := by
    apply contained_parts U R size mp
    intro j hj
    obtain ⟨a,n⟩ := mem_sdiff.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨e,g⟩ := mem_sdiff.mp hx
    obtain ⟨y,z⟩ := mem_inter.mp e
    refine ⟨?_,le_of_not_gt (fun b => g (mem_filter.mpr ⟨z,b⟩))⟩
    intro w hw
    obtain ⟨v,u⟩ := mem_filter.mp hw
    by_contra b
    obtain ⟨q,hq,p⟩ := f _ y _ (xs v) b
    exact n (mem_biUnion.mpr ⟨q,hq,witnesses_cross u.symm z v p⟩)
  have d : D.card ≤ 4*J := count_walls reg qc
  have z := le_card_sdiff D B
  change B.card ≤ _
  omega


end GreenSweep
end

/- # Choosing small blocks inside one controlled set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {J R : ℕ} {U : Partition X m}

def massFactor (D R : ℕ) := 4*D+16*R+1

structure Grouped (A X : Finset P) (m D R : ℕ)
    (Z : Finset P) (B : Finset (Finset P)) : Prop where
  lost : R*Z.card ≤ D*X.card
  size : m*B.card ≤ D*X.card
  blocks : ∀ b ∈ B, b ⊆ A ∧ b.card ≤ m
  overlap : ∀ Y : Finset P, Collar A Y m →
    ∃ b ∈ B, (Y ∩ X).card ≤ (Y ∩ Z).card+massFactor D R*(Y ∩ b).card

lemma grouped_regular (xs : X ⊆ A) (reg : regularBlocks X U D) (mp : 0 < m)
    (mx : m ≤ X.card) (R : ℕ) :
    ∃ Z B, Grouped A X m D R Z B := by
  let B := (X.image U.group).image (part X U.group)
  refine ⟨smallZone U R,B,trash_cost reg R,(Nat.mul_le_mul_left m card_image_le).trans reg.1,?_,?_⟩
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact ⟨(filter_subset ..).trans xs,U.bound i⟩
  intro Y h
  have ne : B.Nonempty := ((card_pos.mp (mp.trans_le mx)).image _).image _
  obtain ⟨b,hb,big⟩ := B.exists_max_image (fun b => (Y ∩ b).card) ne
  let G := common U R Y
  have split : Y ∩ X ⊆ (Y ∩ smallZone U R) ∪ G := by
    intro w hw
    by_cases q : w ∈ smallZone U R
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hw).1,q⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hw,q⟩)
  have pay : G.card ≤ (G.image U.group).card*(Y ∩ b).card := by
    apply part_le_image (f:=U.group)
    intro x hx
    have d : x ∈ X := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have z : part X U.group (U.group x) ∈ B := mem_image_of_mem _ (mem_image_of_mem _ d)
    apply le_trans _ (big _ z)
    apply card_le_card
    intro w hw
    obtain ⟨a,e⟩ := mem_filter.mp hw
    obtain ⟨p,q⟩ := mem_inter.mp (mem_sdiff.mp a).1
    exact mem_inter.mpr ⟨p,mem_filter.mpr ⟨q,e⟩⟩
  have z : (G.image U.group).card ≤ massFactor D R :=
    (large_blocks reg xs h R mp).trans (Nat.le_succ _)
  exact ⟨b,hb,(card_le_card split).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (pay.trans (Nat.mul_le_mul_right _ z)) _))⟩

lemma choose_groups (xs : X ⊆ A) (bc : bounded_crossings X X D)
    (mp : 0 < m) (large : m ≤ D*X.card) (R : ℕ) :
    ∃ Z B, Grouped A X m D R Z B := by
  by_cases mx : m ≤ X.card
  · obtain ⟨U,reg⟩ := bc m mp mx
    exact grouped_regular xs reg mp mx R
  refine ⟨∅,{X},by simp,by simpa using large,?_,?_⟩
  · intro b hb
    rw [mem_singleton.mp hb]
    exact ⟨xs,(lt_of_not_ge mx).le⟩
  intro Y _
  refine ⟨X,mem_singleton_self _,?_⟩
  apply le_add_left
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

structure Collection (A : Finset P) (m D : ℕ) (Q : Finset (Finset P)) : Prop where
  cost : (∑ X ∈ Q, X.card) ≤ D*A.card
  ok : ∀ X ∈ Q, X ⊆ A ∧ bounded_crossings X X D ∧ m ≤ D*X.card

lemma Collection.select {Q : Finset (Finset P)} (q : Collection A m D Q) (R : ℕ)
    (mp : 0 < m) :
    ∃ (Z : Finset P) (B : Finset (Finset P)), R*Z.card ≤ D^2*A.card ∧ m*B.card ≤ D^2*A.card ∧
      (∀ b ∈ B, b ⊆ A ∧ b.card ≤ m) ∧
      ∀ X ∈ Q, ∀ Y : Finset P, Collar A Y m →
        ∃ b ∈ B, (Y ∩ X).card ≤ (Y ∩ Z).card+massFactor D R*(Y ∩ b).card := by
  have h (X : Finset P) (hx : X ∈ Q) := choose_groups (q.ok _ hx).1
    (q.ok _ hx).2.1 mp (q.ok _ hx).2.2 R
  choose! Z B p using h
  have budget {ι : Type} [DecidableEq ι] (f : Finset P → Finset ι) (a : ℕ)
      (v : ∀ X ∈ Q, a*(f X).card ≤ D*X.card) : a*(Q.biUnion f).card ≤ D^2*A.card := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum v).trans
    rw [← mul_sum,sq,mul_assoc]
    exact Nat.mul_le_mul_left _ q.cost
  refine ⟨Q.biUnion Z,Q.biUnion B,budget _ _ (fun _ hx => (p _ hx).lost),
    budget _ _ (fun _ hx => (p _ hx).size),?_,?_⟩
  · intro b hb
    obtain ⟨X,hx,v⟩ := mem_biUnion.mp hb
    exact (p X hx).blocks b v
  intro X hx Y hy
  obtain ⟨b,hb,v⟩ := (p _ hx).overlap Y hy
  refine ⟨b,mem_biUnion.mpr ⟨X,hx,hb⟩,v.trans (Nat.add_le_add_right (card_le_card ?_) _)⟩
  intro y h
  obtain ⟨a,c⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨X,hx,c⟩⟩


end GreenSweep
end

/- # A large total intersection gives a popular block -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {Q B : Finset (Finset P)} {J : Finset CellKey} {g : CellKey → Finset P}

lemma popular (s : J ⊆ I) (f : ∀ i ∈ J, g i ∈ B)
    (n : 0 < A.card) (few : m^2*I.card ≤ 24*A.card^2)
    (cost : m*B.card ≤ D^2*A.card)
    (d : A.card^2 ≤ E*m*∑ i ∈ J, (W i ∩ g i).card) :
    ∃ b ∈ B, A.card*m^3 ≤ (E^4*24^3*D^2)*loadAt I W b := by
  have ne : J.Nonempty := by
    by_contra v
    rw [not_nonempty_iff_eq_empty.mp v,sum_empty,mul_zero] at d
    exact (pow_pos n _).not_ge d
  obtain ⟨i,hi⟩ := ne
  obtain ⟨b,hb,mx⟩ := B.exists_max_image (loadAt I W) ⟨_,f _ hi⟩
  let a (j : CellKey) := (W j ∩ g j).card
  let L := loadAt I W b
  have paid : (∑ j ∈ J, (a j)^4) ≤ B.card*L := by
    apply le_trans _ (show (∑ y ∈ B, loadAt I W y) ≤ B.card*L from sum_le_card_nsmul _ _ _ mx)
    simp only [loadAt]
    rw [sum_comm]
    apply le_trans _ (sum_le_sum_of_subset s)
    exact sum_le_sum (fun j hj => single_le_sum (f:=fun y => (W j ∩ y).card^4)
      (fun _ _ => Nat.zero_le _) (f j hj))
  have small := (Nat.mul_le_mul_left _ (card_le_card s)).trans few
  have e : (A.card^2)^4 ≤ (E*m)^4*(J.card^3*(B.card*L)) := by
    apply (Nat.pow_le_pow_left d 4).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((sum_four J a).trans (Nat.mul_le_mul_left _ paid))
  refine ⟨b,hb,Nat.le_of_mul_le_mul_left ?_ (pow_pos n 7)⟩
  change A.card^7*(A.card*m^3) ≤ A.card^7*(E^4*24^3*D^2*L)
  calc
    _ = m^3*(A.card^2)^4 := by ring
    _ ≤ m^3*((E*m)^4*(J.card^3*(B.card*L))) := Nat.mul_le_mul_left _ e
    _ = E^4*((m^2*J.card)^3*(m*B.card))*L := by ring
    _ ≤ E^4*((24*A.card^2)^3*(D^2*A.card))*L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left small _) cost))
    _ = _ := by ring

def cutoff (C D : ℕ) := 2*D^2*(9216*C)*D^2+1
def charge (C D : ℕ) := 2*D^2*massFactor D (cutoff C D)

lemma discard_small (o : Planar A k L) (s : T ⊆ L.T)
    (h : Pack A T m C I W V) (sub : J ⊆ I)
    (loss : cutoff C D*X.card ≤ D^2*A.card) :
    2*D^2*m*(∑ i ∈ J, (W i ∩ X).card) ≤ A.card^2 := by
  have p := (Nat.mul_le_mul_left m (sum_le_sum_of_subset sub)).trans (h.frequency o s X)
  rw [mul_assoc (2*D^2) m]
  apply (Nat.mul_le_mul_left (2*D^2) p).trans
  have size := Nat.mul_le_mul_left A.card loss
  unfold cutoff at size
  have lo : 2*D^2*(9216*C*A.card*X.card) ≤ A.card^2 := by
    rcases Nat.eq_zero_or_pos D with dz|dp
    · simp [dz]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos dp 2)
    linarith only [size,Nat.zero_le (A.card*X.card)]
  exact lo


end GreenSweep
end

/- # A family of controlled supports of linear total size -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {Q B : Finset (Finset P)} {J : Finset CellKey} {g : CellKey → Finset P}

/-- A positive fraction of the cells contain a positive fraction of
their marks in one member each of the collection Q. -/
def clustered (A : Finset P) (I : Finset CellKey) (W : CellKey → Finset P)
    (Q : Finset (Finset P)) (m D : ℕ) :=
  ∃ J ⊆ I, A.card^2 ≤ D*m^2*J.card ∧
    ∀ i ∈ J, ∃ X ∈ Q, m ≤ D*(W i ∩ X).card

lemma charge_membership (o : Planar A k L) (s : T ⊆ L.T)
    (h : geometricPack A T m C I W V) (sub : J ⊆ I)
    (loss : cutoff C D*X.card ≤ D^2*A.card)
    (num : A.card^2 ≤ D*m^2*J.card)
    (pay : ∀ i ∈ J, m ≤ D*((W i ∩ X).card + massFactor D (cutoff C D)*(W i ∩ g i).card)) :
    A.card^2 ≤ charge C D*m*∑ i ∈ J, (W i ∩ g i).card := by
  have bound := discard_small o s h.1 sub loss
  have f := sum_le_sum pay
  rw [sum_const,smul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum] at f
  unfold charge
  linarith only [bound,num,Nat.mul_le_mul_left (D*m) f]

def fourthCost (C D : ℕ) := (charge C D)^4*24^3*D^2

theorem clustered.popular_block (o : Planar A k L) (s : T ⊆ L.T)
    (h : geometricPack A T m C I W V) (mp : 0 < m) (np : 0 < A.card)
    (q : Collection A m D Q) (r : clustered A I W Q m D) :
    ∃ b ⊆ A, b.card ≤ m ∧ A.card*m^3 ≤ fourthCost C D*loadAt I W b := by
  obtain ⟨J,sub,num,e⟩ := r
  obtain ⟨Z,B,z,b,p,a⟩ := q.select (cutoff C D) mp
  have choice (i : CellKey) (hi : i ∈ J) :
      ∃ w ∈ B, m ≤ D*((W i ∩ Z).card+massFactor D (cutoff C D)*(W i ∩ w).card) := by
    obtain ⟨X,hx,sz⟩ := e i hi
    obtain ⟨w,hw,l⟩ := a _ hx _ (h.2 _ (sub hi))
    exact ⟨w,hw,sz.trans (Nat.mul_le_mul_left _ l)⟩
  choose! g f covered using choice
  have d := charge_membership o s h sub z num covered
  obtain ⟨Y,hy,y⟩ := popular sub f np h.1.2.2.1 b d
  exact ⟨Y,(p Y hy).1,(p Y hy).2,y⟩

def cycleCost (C D : ℕ) := 3*(16^3*fourthCost C D*coefficient C)

theorem clustered.rectangles (o : Planar A k L) (s : T ⊆ L.T)
    (h : geometricPack A T m C I W V) (mp : 0 < m) (np : 0 < A.card)
    (q : Collection A m D Q) (r : clustered A I W Q m D) :
    anyRole T A (16*m) (cycleCost C D) := by
  obtain ⟨Y,ys,sz,l⟩ := r.popular_block o s h mp np q
  exact h.1.many_cycles s mp ys (by omega) l



end GreenSweep
end

/- # Only boundedly many large robust traces can pass through a fixed mark -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect
open MvPolynomial

variable {K H q d r j : ℕ} {R : Finset Test} {M T : Finset Pair}
  {Q : Finset (Finset P)} {B : Finset P → Finset Pair}

lemma contains_fresh (h : robust M d r) (sz : q+H*r ≤ M.card)
    (n : R.card ≤ H) (deg : ∀ f ∈ R, f.totalDegree ≤ d)
    (sep : ∀ f ∈ R, ∃ y ∈ M, atPair y f ≠ 0) :
    ∃ V ⊆ M, V.card=q ∧ ∀ y ∈ V, ∀ f ∈ R, atPair y f ≠ 0 := by
  let Z (f : Test) := M.filter fun y => atPair y f=0
  have b : (R.biUnion Z).card ≤ H*r := by
    apply card_biUnion_le.trans
    exact (show (∑ f ∈ R, (Z f).card) ≤ R.card*r from sum_le_card_nsmul _ _ _
      (fun f hf => (h _ (deg f hf) (sep f hf)).le)).trans (Nat.mul_le_mul_right _ n)
  have size : q ≤ (M \ R.biUnion Z).card := by
    have le := le_card_sdiff (R.biUnion Z) M
    omega
  obtain ⟨V,vs,e⟩ := exists_subset_card_eq size
  refine ⟨V,vs.trans sdiff_subset,e,?_⟩
  intro y hy f hf u
  obtain ⟨a,b⟩ := mem_sdiff.mp (vs hy)
  exact b (mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨a,u⟩⟩)

def distinguishes (M T : Finset Pair) (d : ℕ) :=
  ∃ f : Test, f.totalDegree ≤ d ∧ (∀ y ∈ M, atPair y f=0) ∧ ∃ y ∈ T, atPair y f ≠ 0

lemma trace_rank (size : Q.card ≤ H)
    (good : ∀ X ∈ Q, robust (B X) d r ∧ q+H*r ≤ (B X).card)
    (sep : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → Y.card ≤ X.card → distinguishes (B X) (B Y) d) :
    ∃ Z ⊆ Q.biUnion B, Z.card=Q.card*q ∧ isolated Z (H*d+q) := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases ne : Q.Nonempty
    · obtain ⟨Y,hy,mn⟩ := Q.exists_min_image card ne
      let S := Q.erase Y
      have sub : S ⊆ Q := erase_subset _ _
      have le : S.card ≤ H := (card_le_card sub).trans size
      obtain ⟨Z,z,cz,iso⟩ := ih S (erase_ssubset hy) le (fun _ hx => good _ (sub hx))
        (fun _ h _ g => sep _ (sub h) _ (sub g))
      have pick (X) (hx : X ∈ S) :=
        sep X (sub hx) Y hy (mem_erase.mp hx).1 (mn X (sub hx))
      unfold distinguishes at pick
      choose! f df zero nz using pick
      let R := S.image f
      have nr : R.card ≤ H := card_image_le.trans le
      have deg (g) (hg : g ∈ R) : g.totalDegree ≤ d := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
        exact df x hx
      have van (y) (h : y ∈ S.biUnion B) : ∃ f ∈ R, atPair y f=0 := by
        obtain ⟨X,hx,hb⟩ := mem_biUnion.mp h
        exact ⟨_,mem_image_of_mem _ hx,zero _ hx y hb⟩
      have pos (g) (hg : g ∈ R) : ∃ y ∈ B Y, atPair y g ≠ 0 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
        exact nz _ hx
      obtain ⟨u,v⟩ := good _ hy
      obtain ⟨W,ws,cw,nw⟩ := contains_fresh u v nr deg pos
      have dis : Disjoint Z W := by
        apply disjoint_left.mpr
        intro y h g
        obtain ⟨f,hf,e⟩ := van _ (z h)
        exact nw _ g f hf e
      refine ⟨Z ∪ W,union_subset (z.trans (biUnion_subset_biUnion_of_subset_left B sub))
        (ws.trans (subset_biUnion_of_mem B hy)),?_,grow_isolated iso z cw nr deg van nw⟩
      rw [card_union_of_disjoint dis,cz,cw]
      have h : Q.card=S.card+1 := (card_erase_add_one hy).symm
      rw [h,add_mul,one_mul]
    exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne],by simp [isolated]⟩

theorem trace_bound (h : linear_growth T K)
    (gap : K*(H*d+q+1) < H*q)
    (good : ∀ X ∈ Q, B X ⊆ T ∧ robust (B X) d r ∧ q+H*r ≤ (B X).card)
    (sep : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → Y.card ≤ X.card → distinguishes (B X) (B Y) d) :
    Q.card < H := by
  by_contra! e
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq e
  obtain ⟨Z,z,c,iso⟩ := trace_rank sz.le (fun _ a => (good _ (sub a)).2)
    (fun _ a _ b => sep _ (sub a) _ (sub b))
  have p := h _ Z (z.trans (biUnion_subset.mpr fun _ a => (good _ (sub a)).1)) iso
  rw [c,sz] at p
  exact gap.not_ge p



end GreenSweep
end

/- # Uniform linear growth for diagonal pairs on a curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect
open MvPolynomial

variable {K H q d r j : ℕ} {R : Finset Test} {M T : Finset Pair}
  {Q : Finset (Finset P)} {B : Finset P → Finset Pair}

variable {A U Y : Finset P} {x y : P} {f g : P → Curve}

def repeatMark (y : P) : Pair := (y,y)
def copies (U : Finset P) := U.image repeatMark

lemma repeat_inj : Function.Injective repeatMark := fun _ _ h => (Prod.mk.inj h).1

lemma copies_card (U : Finset P) : (copies U).card=U.card := card_image_of_injective U repeat_inj

def aboveIndex : Fin 2 → Fin 4 := ![0,1]
def foldIndex : Fin 4 → Fin 2 := ![0,1,0,1]

def doubled (p : Curve) : Test := rename aboveIndex p

lemma doubled_degree {p : Curve} (h : p.totalDegree ≤ d) : (doubled p).totalDegree ≤ d :=
  (totalDegree_rename_le ..).trans h

lemma doubled_value (p : Curve) (z : Pair) : atPair z (doubled p)=value p z.1 := by
  unfold atPair doubled value
  rw [eval_rename]
  have e : point z ∘ aboveIndex=atPt z.1 := by funext i;fin_cases i <;> rfl
  rw [e]

lemma fold_value (p : Test) (z : P) :
    value (rename foldIndex p) z=atPair (repeatMark z) p := by
  unfold value atPair
  rw [eval_rename]
  have e : atPt z ∘ foldIndex=point (repeatMark z) := by funext i;fin_cases i <;> rfl
  rw [e]

def slopeCost (d : ℕ) := d*(2+d+2)

lemma copy_growth {p : Curve} (h : p.totalDegree ≤ d) (n : p ≠ 0)
    (sub : M ⊆ copies A) (zero : ∀ z ∈ M, value p z.1=0) :
    linear_growth M (slopeCost d) := by
  let w (_ : Pair) (_ : Unit) : ℝ := 1
  let u (_ : Pair) : ℝ := 1
  have test (b : ℕ) (f : Test) (df : f.totalDegree ≤ b) :
      expansion M Prod.fst w (1*b) (fun x => (u x)^b*atPair x f) := by
    refine ⟨fun _ => rename foldIndex f,fun _ => ?_,?_⟩
    · rw [one_mul]
      exact (totalDegree_rename_le ..).trans df
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub hx)
    simp only [u,w,one_pow,one_mul,Fintype.sum_unique]
    exact (fold_value _ _).symm
  have g := expansion_growth (z:=Prod.fst) h n zero (u:=u)
    (fun _ _ => one_ne_zero) test
  simpa only [slopeCost,Fintype.card_unit,one_mul,mul_one] using g

def limitPieces (d : ℕ) := 2*slopeCost d+1
def pieceSize (d : ℕ) := limitPieces d*d+1

lemma pieces_gap (d : ℕ) : slopeCost d*(limitPieces d*d+pieceSize d+1) < limitPieces d*pieceSize d := by
  have f : limitPieces d*d+pieceSize d+1=2*pieceSize d := by unfold pieceSize;omega
  rw [f,← mul_assoc,mul_comm (slopeCost d) 2]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)

structure Relation (f g : P → Curve) (d : ℕ) : Prop where
  right : ∀ x, (f x).totalDegree ≤ d
  left : ∀ y, (g y).totalDegree ≤ d
  agree : ∀ x y, value (f x) y=value (g y) x
  nonzero : ∃ x y, value (f x) y ≠ 0


end GreenSweep
end

/- # Global traces of robust subsets of a zero set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect
open MvPolynomial

variable {K H q d r j : ℕ} {R : Finset Test} {M T : Finset Pair}
  {Q : Finset (Finset P)} {B : Finset P → Finset Pair}

variable {A U Y : Finset P} {x y : P} {f g : P → Curve}

def leftClass (A : Finset P) (f : P → Curve) (M : Finset Pair) :=
  A.filter fun x => f x ≠ 0 ∧ ∀ z ∈ M, value (f x) z.1=0

def substantial (A : Finset P) (g : P → Curve) (d r : ℕ) (M : Finset Pair) :=
  M ⊆ copies A ∧ (∀ z ∈ M, g z.1 ≠ 0) ∧ robust M d r ∧
  pieceSize d+limitPieces d*r ≤ M.card

def classes (A : Finset P) (f g : P → Curve) (d r : ℕ) :=
  A.powerset.filter fun Y => ∃ M, substantial A g d r M ∧ leftClass A f M=Y

lemma class_member (s : substantial A g d r M) : leftClass A f M ∈ classes A f g d r :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),M,s,rfl⟩

lemma through_bound (p : Relation f g d) (r : ℕ) (A : Finset P) (x : P) :
    ((classes A f g d r).filter (fun Y => x ∈ Y)).card ≤ limitPieces d := by
  let Q := (classes A f g d r).filter (fun Y => x ∈ Y)
  by_cases ne : Q.Nonempty
  · have pick (Y : Finset P) (hy : Y ∈ Q) :
        ∃ M, substantial A g d r M ∧ leftClass A f M=Y :=
      (mem_filter.mp (mem_filter.mp hy).1).2
    choose! B sub eq using pick
    have occ (Y : Finset P) (hy : Y ∈ Q) :
        f x ≠ 0 ∧ ∀ z ∈ B Y, value (f x) z.1=0 := by
      have z : x ∈ leftClass A f (B Y) := by rw [eq _ hy];exact (mem_filter.mp hy).2
      exact (mem_filter.mp z).2
    obtain ⟨Y,hy⟩ := ne
    let T := (copies A).filter fun z => value (f x) z.1=0
    have growth := copy_growth (p.right x) (occ _ hy).1 (M:=T) (A:=A) (filter_subset ..)
      (fun z hz => (mem_filter.mp hz).2)
    apply le_of_lt
    apply trace_bound (B:=B) growth (pieces_gap d) (r:=r)
    · intro Z hZ
      exact ⟨fun z hz => mem_filter.mpr ⟨(sub _ hZ).1 hz,(occ Z hZ).2 _ hz⟩,(sub _ hZ).2.2⟩
    intro Z hZ W hW n h
    have a : ¬ Z ⊆ W := fun s => n (eq_of_subset_of_card_le s h)
    obtain ⟨v,hv,m⟩ := not_subset.mp a
    rw [← eq _ hZ] at hv
    rw [← eq _ hW] at m
    obtain ⟨vA,nv,z⟩ := mem_filter.mp hv
    refine ⟨doubled (f v),doubled_degree (p.right v),?_,?_⟩
    · exact fun w hw => (doubled_value _ _).trans (z w hw)
    by_contra! h
    exact m (mem_filter.mpr ⟨vA,nv,fun w hw => (doubled_value _ _).symm.trans (h w hw)⟩)
  change Q.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp ne]

lemma class_cost (p : Relation f g d) (r : ℕ) (A : Finset P) :
    (∑ Y ∈ classes A f g d r, Y.card) ≤ limitPieces d*A.card := by
  let Q := classes A f g d r
  have eq : (∑ Y ∈ Q, Y.card) = ∑ x ∈ A, (Q.filter fun Y => x ∈ Y).card := by
    have k (Y : Finset P) (hy : Y ∈ Q) : Y.card=(A.filter fun x => x ∈ Y).card := by
      have s : Y ⊆ A := mem_powerset.mp (mem_filter.mp hy).1
      congr 1
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨s h,h⟩,fun h => (mem_filter.mp h).2⟩
    rw [sum_congr rfl k]
    simp only [card_filter]
    exact sum_comm
  rw [eq,mul_comm]
  exact sum_le_card_nsmul _ _ _ (fun x _ => through_bound p r A x)

lemma class_curve (p : Relation f g d) (h : Y ∈ classes A f g d r) :
    Y ⊆ A ∧ ∃ P : Curve, P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ Y, value P x=0 := by
  obtain ⟨s,M,a,e⟩ := mem_filter.mp h
  have pos : 0 < M.card := (Nat.add_pos_left (show 0 < pieceSize d from Nat.succ_pos _) _).trans_le a.2.2.2
  obtain ⟨z,hz⟩ := card_pos.mp pos
  refine ⟨mem_powerset.mp s,g z.1,a.2.1 z hz,p.left z.1,?_⟩
  intro x hx
  rw [← p.agree]
  rw [← e] at hx
  exact (mem_filter.mp hx).2.2 _ hz



end GreenSweep
end

/- # From many polynomial zeros to one long row with popular columns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect
open MvPolynomial

variable {K H q d r j : ℕ} {R : Finset Test} {M T : Finset Pair}
  {Q : Finset (Finset P)} {B : Finset P → Finset Pair}

variable {A U Y : Finset P} {x y : P} {f g : P → Curve}

variable {m D E : ℕ}

def links (f : P → Curve) (U Y : Finset P) :=
  ∑ x ∈ U, (Y.filter fun y => value (f x) y=0).card

lemma column_sum (f : P → Curve) (U Y : Finset P) :
    links f U Y = ∑ y ∈ Y, (U.filter fun x => value (f x) y=0).card := by
  simp only [links,card_filter]
  exact sum_comm

def vanish (A : Finset P) (f : P → Curve) := A.filter fun x => f x=0
def regularSet (A : Finset P) (f : P → Curve) := A.filter fun x => f x ≠ 0

def wide (U : Finset P) (f g : P → Curve) (m E : ℕ) :=
  (regularSet U g).filter fun y =>
    m ≤ E*((regularSet U f).filter fun x => value (f x) y=0).card

lemma low_columns (U : Finset P) (f g : P → Curve) (m E : ℕ) :
    E*links f (regularSet U f) (regularSet U g) ≤
    E*links f (regularSet U f) (wide U f g m E)+U.card*m := by
  let R := regularSet U g
  let Y := wide U f g m E
  let a (y : P) := ((regularSet U f).filter fun x => value (f x) y=0).card
  have yr : Y ⊆ R := filter_subset ..
  have small : E*(∑ y ∈ R \ Y,a y) ≤ U.card*m := by
    rw [mul_sum]
    apply le_trans _ (Nat.mul_le_mul_right m (card_le_card (show R \ Y ⊆ U from
      sdiff_subset.trans (filter_subset ..))))
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨r,h⟩ := mem_sdiff.mp hy
    exact (lt_of_not_ge (fun e => h (mem_filter.mpr ⟨r,e⟩))).le
  rw [column_sum,column_sum]
  change E*(∑ y ∈ R, a y) ≤ E*(∑ y ∈ Y, a y)+U.card*m
  rw [← sum_sdiff yr, mul_add, add_comm]
  exact Nat.add_le_add_left small _

lemma drop_exceptions (U : Finset P) (f g : P → Curve) :
    links f U U ≤ links f (regularSet U f) (regularSet U g)+
      U.card*(vanish U f).card+U.card*(vanish U g).card := by
  let a (x : P) := (U.filter fun y => value (f x) y=0).card
  have z : links f U U = links f (regularSet U f) U + ∑ x ∈ vanish U f, a x :=
    (sum_filter_add_sum_filter_not U (fun x => f x=0) a).symm.trans (add_comm ..)
  have ex : (∑ x ∈ vanish U f, a x) ≤ U.card*(vanish U f).card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x _ => card_filter_le ..)
  let b (y : P) := ((regularSet U f).filter fun x => value (f x) y=0).card
  have y : links f (regularSet U f) U = links f (regularSet U f) (regularSet U g)+
      ∑ y ∈ vanish U g, b y := by
    rw [column_sum,column_sum]
    exact (sum_filter_add_sum_filter_not U (fun y => g y=0) b).symm.trans (add_comm ..)
  have ey : (∑ y ∈ vanish U g, b y) ≤ U.card*(vanish U g).card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun x _ => (card_filter_le ..).trans (card_filter_le ..))
  omega

def threshold (D : ℕ) := 64*D+1

lemma popularity (mp : 0 < m) (small : U.card ≤ 16*m) (g : P → Curve)
    (many : m^2 ≤ D*links f U U) :
    m ≤ threshold D*(vanish U f).card ∨ m ≤ threshold D*(vanish U g).card ∨
    ∃ x ∈ regularSet U f, m ≤ threshold D*((wide U f g m (threshold D)).filter
      fun y => value (f x) y=0).card := by
  by_contra! h
  let E := threshold D
  let Y := wide U f g m E
  have lo : E*links f (regularSet U f) Y ≤ U.card*m := by
    unfold links
    rw [mul_sum]
    apply le_trans _ (Nat.mul_le_mul_right _ (show (regularSet U f).card ≤ U.card from
      card_filter_le ..))
    exact sum_le_card_nsmul _ _ _ (fun x hx => (h.2.2 x hx).le)
  have w : E*links f U U ≤ 4*(U.card*m) := by
    have line := low_columns U f g m E
    change E*_ ≤ E*links f (regularSet U f) Y+_ at line
    rcases h with ⟨hf,hg,_⟩
    change E*_ < m at hf hg
    linarith only [lo,line,Nat.mul_le_mul_left E (drop_exceptions U f g),
      Nat.mul_le_mul_left U.card hf.le,Nat.mul_le_mul_left U.card hg.le]
  have r : 64*D < E := Nat.lt_succ_self _
  have bad := Nat.mul_lt_mul_of_pos_right r (pow_pos mp 2)
  linarith only [bad,Nat.mul_le_mul_left E many,Nat.mul_le_mul_left D w,
    Nat.mul_le_mul_right (4*m*D) small]


end GreenSweep
end

/- # Many popular columns on a robust piece determine one global class -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect
open MvPolynomial

variable {K H q d r j : ℕ} {R : Finset Test} {M T : Finset Pair}
  {Q : Finset (Finset P)} {B : Finset P → Finset Pair}

variable {A U Y : Finset P} {x y : P} {f g : P → Curve}

variable {m D E : ℕ}

lemma force_class (s : U ⊆ A) (p : Relation f g d)
    (u : robust M d r) {x : P} (hx : x ∈ regularSet U f)
    (h : r ≤ (M.filter fun z => value (f x) z.1=0).card) : x ∈ leftClass A f M := by
  obtain ⟨a,n⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨s a,n,?_⟩
  intro z hz
  have b := u.forces (S:=M.filter fun t => value (f x) t.1=0) (filter_subset ..) h
    (doubled_degree (p.right x)) (fun w hw => (doubled_value _ w).trans (mem_filter.mp hw).2) z hz
  exact (doubled_value _ _).symm.trans b

lemma rich_class (s : U ⊆ A) (p : Relation f g d) (small : U.card ≤ 16*m)
    (u : robust M d r) (pop : ∀ z ∈ M, z.1 ∈ wide U f g m E)
    (pos : 0 < M.card) (large : 32*E*r ≤ M.card) :
    m ≤ 2*E*(U ∩ leftClass A f M).card := by
  let R := regularSet U f
  let X := U ∩ leftClass A f M
  let a (x : P) := (M.filter fun z => value (f x) z.1=0).card
  have eq : (∑ x ∈ R, a x) = ∑ z ∈ M, (R.filter fun x => value (f x) z.1=0).card := by
    simp only [a,card_filter]
    exact sum_comm
  have lo : M.card*m ≤ E*(∑ x ∈ R, a x) := by
    rw [eq,mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun z hz => (mem_filter.mp (pop z hz)).2)
  have hi : (∑ x ∈ R, a x) ≤ U.card*r+X.card*M.card := by
    have pay (x : P) (h : x ∈ R) : a x ≤ r+(if x ∈ X then M.card else 0) := by
      by_cases b : r ≤ a x
      · have vx : x ∈ X := mem_inter.mpr ⟨(mem_filter.mp h).1,force_class s p u h b⟩
        rw [if_pos vx]
        exact le_add_left (card_filter_le ..)
      exact (lt_of_not_ge b).le.trans (Nat.le_add_right ..)
    apply (sum_le_sum pay).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_filter_le ..))
      (Nat.mul_le_mul_right _ (card_le_card fun _ h => (mem_filter.mp h).2))
  apply Nat.le_of_mul_le_mul_left _ pos
  change M.card*m ≤ M.card*(2*E*X.card)
  linarith only [lo,Nat.mul_le_mul_left E hi,Nat.mul_le_mul_left (E*r) small,
    Nat.mul_le_mul_left m large]

def blockNeed (d r E : ℕ) :=
  pieceSize d+limitPieces d*r+32*E*r+1

def classScale (d r D : ℕ) :=
  (threshold D)*(2*limitPieces d)*blockNeed d r (threshold D)

def robustAt (d r : ℕ) :=
  ∀ T, linear_growth T (slopeCost d) →
    ∃ M ⊆ T, T.card ≤ 2*limitPieces d*M.card ∧ robust M d r

lemma long_piece (s : U ⊆ A) (p : Relation f g d)
    (mp : classScale d r D ≤ m) (small : U.card ≤ 16*m) (res : robustAt d r)
    (hx : x ∈ regularSet U f) (n : m ≤ threshold D*((wide U f g m (threshold D)).filter
      fun y => value (f x) y=0).card) :
    ∃ X ∈ classes A f g d r, m ≤ 2*threshold D*(U ∩ X).card := by
  let E := threshold D
  let R := wide U f g m E
  let Y := R.filter fun y => value (f x) y=0
  have ys : Y ⊆ A := (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans s))
  have g' := copy_growth (p.right x) (mem_filter.mp hx).2 (image_mono repeatMark ys) (by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hz).2)
  obtain ⟨M,ms,c,h⟩ := res _ g'
  rw [card_image_of_injective _ repeat_inj] at c
  have big : blockNeed d r E ≤ M.card := by
    have L : 0 < E := Nat.succ_pos _
    have Q : 0 < limitPieces d := Nat.succ_pos _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < E*(2*limitPieces d) by positivity)
    rw [mul_assoc E _ M.card]
    exact (mp.trans n).trans (Nat.mul_le_mul_left _ c)
  have pop (z : Pair) (hz : z ∈ M) : z.1 ∈ R := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (ms hz)
    exact (mem_filter.mp hy).1
  unfold blockNeed E at big
  have a : substantial A g d r M := ⟨ms.trans (image_mono _ ys),
    fun z hz => (mem_filter.mp (mem_filter.mp (pop z hz)).1).2,h,by omega⟩
  exact ⟨_,class_member a,rich_class s p small h pop (by omega) (by omega)⟩



end GreenSweep
end

/- # One collection of curves covering all dense local restrictions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect
open MvPolynomial

variable {K H q d r j : ℕ} {R : Finset Test} {M T : Finset Pair}
  {Q : Finset (Finset P)} {B : Finset P → Finset Pair}

variable {A U Y : Finset P} {x y : P} {f g : P → Curve}

variable {m D E : ℕ}

variable {k : ℕ}

def allClasses (A : Finset P) (f g : P → Curve) (d r : ℕ) :=
  insert (vanish A f) (insert (vanish A g) (classes A f g d r))

lemma classes_cost (p : Relation f g d) (r : ℕ) (A : Finset P) :
    (∑ Y ∈ allClasses A f g d r, Y.card) ≤ (limitPieces d+2)*A.card := by
  have a (v : P → Curve) (R : Finset (Finset P)) :
      (∑ Y ∈ insert (vanish A v) R, Y.card) ≤ A.card+∑ Y ∈ R,Y.card := by
    by_cases h : vanish A v ∈ R
    · rw [insert_eq_of_mem h];exact Nat.le_add_left _ _
    rw [sum_insert h]
    exact Nat.add_le_add_right (card_filter_le ..) _
  exact ((a _ _).trans (Nat.add_le_add_left ((a _ _).trans
    (Nat.add_le_add_left (class_cost p r A) _)) _)).trans (le_of_eq (by ring))

lemma all_controlled (p : Relation f g d) (h : Y ∈ allClasses A f g d r) :
    Y ⊆ A ∧ ∃ P : Curve, P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ Y, value P x=0 := by
  obtain ⟨x,y,z⟩ := p.nonzero
  rcases mem_insert.mp h with rfl|a
  · have ne : g y ≠ 0 := by
      intro e
      rw [p.agree,e] at z
      exact z (map_zero _)
    refine ⟨filter_subset ..,g y,ne,p.left _,?_⟩
    intro w hw
    rw [← p.agree,(mem_filter.mp hw).2]
    exact map_zero _
  rcases mem_insert.mp a with rfl|b
  · have ne : f x ≠ 0 := fun e => z (by rw [e];exact map_zero _)
    refine ⟨filter_subset ..,f x,ne,p.right _,?_⟩
    intro w hw
    rw [p.agree,(mem_filter.mp hw).2]
    exact map_zero _
  exact class_curve p b

def groupCost (k d D : ℕ) :=
  (limitPieces d+2) + curveBound k d + 2*threshold D + D

def selected (A : Finset P) (f g : P → Curve) (k d r D m : ℕ) :=
  (allClasses A f g d r).filter fun X => m ≤ groupCost k d D*X.card

lemma class_collection (p : Relation f g d) (cap : Capped A k) (r D m : ℕ) :
    Collection A m (groupCost k d D) (selected A f g k d r D m) := by
  constructor
  · apply (sum_le_sum_of_subset (filter_subset ..)).trans
    exact (classes_cost p r A).trans (Nat.mul_le_mul_right _ (by unfold groupCost;omega))
  intro Y hy
  obtain ⟨a,b⟩ := mem_filter.mp hy
  obtain ⟨s,F,n,h,j⟩ := all_controlled p a
  have bound : Capped Y k := fun S hs => cap _ (hs.trans s)
  have g := curve_partitions bound Subset.rfl n h j
  exact ⟨s,g.mono Subset.rfl (by unfold groupCost;omega),b⟩

lemma picked_from_list (s : U ⊆ A) (p : Relation f g d)
    (mp : 0 < m) (large : classScale d r D ≤ m) (small : U.card ≤ 16*m) (res : robustAt d r)
    (many : m^2 ≤ D*links f U U) :
    ∃ Y ∈ allClasses A f g d r, m ≤ 2*threshold D*(U ∩ Y).card := by
  have inc (v : P → Curve) : vanish U v ⊆ U ∩ vanish A v := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨a,mem_filter.mpr ⟨s a,b⟩⟩
  rcases popularity mp small g many with a|a|⟨x,hx,a⟩
  · exact ⟨vanish A f,mem_insert_self ..,a.trans (Nat.mul_le_mul
      (by omega) (card_le_card (inc _)))⟩
  · exact ⟨vanish A g,mem_insert_of_mem (mem_insert_self ..),
      a.trans (Nat.mul_le_mul (by omega) (card_le_card (inc _)))⟩
  obtain ⟨Y,hY,z⟩ := long_piece s p large small res hx a
  exact ⟨Y,mem_insert_of_mem (mem_insert_of_mem hY),z⟩

theorem curve_groups (k d D : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ A : Finset P, Capped A k → ∀ f g, Relation f g d →
      ∃ Q : Finset (Finset P), Collection A m (groupCost k d D) Q ∧
        ∀ U ⊆ A, U.card ≤ 16*m → m^2 ≤ D*links f U U →
          ∃ Y ∈ Q, m ≤ groupCost k d D*(U ∩ Y).card := by
  obtain ⟨r,res⟩ := robust_core (slopeCost d) d
  refine ⟨classScale d r D+1,?_⟩
  intro m big A cap f g p
  refine ⟨selected A f g k d r D m,class_collection p cap r D m,?_⟩
  intro U s small many
  obtain ⟨Y,h,a⟩ := picked_from_list s p (by omega) (by omega : classScale d r D ≤ m) small res many
  have q : m ≤ groupCost k d D*(U ∩ Y).card :=
    a.trans (Nat.mul_le_mul_right _ (by unfold groupCost;omega))
  exact ⟨Y,mem_filter.mpr ⟨h,q.trans (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))⟩,q⟩



end GreenSweep
end

/- # From a global polynomial pair count to many pivot rectangles -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {Q B : Finset (Finset P)} {J : Finset CellKey} {g : CellKey → Finset P}

variable {d : ℕ} {a b : P → Curve}

def pairMass (I : Finset CellKey) (W : CellKey → Finset P) (a : P → Curve) :=
  ∑ i ∈ I, links a (W i) (W i)

lemma link_bound (a : P → Curve) (U : Finset P) : links a U U ≤ U.card^2 := by
  rw [sq]
  exact sum_le_card_nsmul _ _ _ (fun _ _ => card_filter_le ..)

def multiplier (D : ℕ) := 512*D+1

lemma Pack.select_pairs (p : Pack A T m C I W V) (_mp : 0 < m)
    (many : A.card^2 ≤ D*pairMass I W a) :
    ∃ J ⊆ I, A.card^2 ≤ multiplier D*m^2*J.card ∧
      ∀ i ∈ J, m^2 ≤ multiplier D*links a (W i) (W i) := by
  let E := multiplier D
  let f (i : CellKey) := links a (W i) (W i)
  let J := I.filter fun i => m^2 ≤ E*f i
  have js : J ⊆ I := filter_subset ..
  have pay : (∑ i ∈ J, f i) ≤ J.card*(16*m)^2 :=
    sum_le_card_nsmul _ _ _ (fun i hi => (link_bound ..).trans
      (Nat.pow_le_pow_left (p.1 i (js hi)).small 2))
  have small : E*(∑ i ∈ I \ J, f i) ≤ 24*A.card^2 := by
    rw [mul_sum]
    apply le_trans _ p.2.2.1
    rw [mul_comm (m^2)]
    apply le_trans _ (Nat.mul_le_mul_right _ (card_le_card (show I \ J ⊆ I from sdiff_subset)))
    apply sum_le_card_nsmul
    intro i hi
    obtain ⟨e,q⟩ := mem_sdiff.mp hi
    exact (lt_of_not_ge (fun r => q (mem_filter.mpr ⟨e,r⟩))).le
  have eq : (∑ i ∈ I \ J, f i)+(∑ i ∈ J, f i)=pairMass I W a := sum_sdiff js
  have u : 48*D ≤ E := by unfold E multiplier;omega
  have v : 512*D ≤ E := Nat.le_succ _
  refine ⟨J,js,?_,fun _ h => (mem_filter.mp h).2⟩
  change A.card^2 ≤ E*m^2*J.card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < E from Nat.succ_pos _)
  linarith only [Nat.mul_le_mul_left (2*E) many,Nat.mul_le_mul_left (2*E*D) pay,
    Nat.mul_le_mul_left (2*D) small,congrArg (2*E*D*·) eq,
    Nat.mul_le_mul_right (A.card^2) u,Nat.mul_le_mul_left (E*m^2*J.card) v]

def pairCost (k C d D : ℕ) := cycleCost C (groupCost k d (multiplier D))

theorem pairs_force (k C d D : ℕ) :
    ∃ N : ℕ, ∀ {A : Finset P} {L : Latin} {T : Finset Triple} {m : ℕ}
      {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
      {a b : P → Curve}, Planar A k L → T ⊆ L.T → geometricPack A T m C I W V →
      N ≤ m → m ≤ A.card → Relation a b d → A.card^2 ≤ D*pairMass I W a →
      anyRole T A (16*m) (pairCost k C d D) := by
  obtain ⟨N,r⟩ := curve_groups k d (multiplier D)
  refine ⟨N+1,?_⟩
  intro A L T m I W V a b o s h big ma p many
  have mp : 0 < m := by omega
  obtain ⟨Q,q,f⟩ := r m (by omega) A (capped_of_green o.cap) a b p
  obtain ⟨J,js,n,g⟩ := h.1.select_pairs mp many
  have cl : clustered A I W Q m (groupCost k d (multiplier D)) := by
    have e : multiplier D ≤ groupCost k d (multiplier D) := by unfold groupCost;omega
    refine ⟨J,js,n.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)),?_⟩
    intro i hi
    have v := h.1.1 i (js hi)
    exact f _ v.marks v.small (g i hi)
  exact cl.rectangles o s h mp (mp.trans_le ma) q



end GreenSweep
end

/- # Projecting incidents of the packed table onto local pairs -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {Q B : Finset (Finset P)} {J : Finset CellKey} {g : CellKey → Finset P}

variable {d : ℕ} {a b : P → Curve}

variable {F : Curve}

def constantRows (F : Curve) (x : P) : Curve := MvPolynomial.C (value F x)

lemma constant_eq (F : Curve) (x y : P) : value (constantRows F x) y=value F x :=
  MvPolynomial.eval_C _

lemma constant_relation {F : Curve} (nf : F ≠ 0) (df : F.totalDegree ≤ d) :
    Relation (constantRows F) (fun _ => F) d := by
  obtain ⟨z,_,e⟩ := horizontal_test (0,0) nf
  refine ⟨fun x => by simp [constantRows],fun _ => df,constant_eq F,z,z,?_⟩
  rwa [constant_eq]

lemma constant_links (F : Curve) (W : Finset P) :
    links (constantRows F) W W = (zerosIn W F).card*W.card := by
  have eq (x : P) :
      (W.filter fun y => value (constantRows F x) y=0).card =
      if value F x=0 then W.card else 0 := by
    by_cases h : value F x=0 <;> simp [constant_eq,h]
  unfold links
  simp only [eq,← sum_filter,sum_const,smul_eq_mul,zerosIn]

lemma local_pair_bound (o : Planar A k L) (s : G ⊆ L.T)
    (w : Y ⊆ A) (sup : supported G Y) (h : ∀ x ∈ X, value F x=0) :
    (incident G X).card ≤ 3*links (constantRows F) Y Y := by
  have sub : incident G X ⊆ incident G (zerosIn Y F) := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨x,y,z⟩ := sup _ a
    refine mem_filter.mpr ⟨a,b.imp (fun q => mem_filter.mpr ⟨x,h _ q⟩) ?_⟩
    exact Or.imp (fun q => mem_filter.mpr ⟨y,h _ q⟩) (fun q => mem_filter.mpr ⟨z,h _ q⟩)
  have gs : G ⊆ (trimTable L Y).T := fun t ht => mem_filter.mpr ⟨s ht,sup _ ht⟩
  rw [constant_links]
  exact ((card_le_card sub).trans (incident_count (trim_planar o w) gs _)).trans (le_of_eq (by ring))

lemma Pack.aggregate (s : T ⊆ L.T) (p : Pack A T m C I W V)
    (d : A.card^2 ≤ C*T.card) :
    I.biUnion V ⊆ L.T ∧ A.card^2 ≤ 8*C*(I.biUnion V).card := by
  have sup : I.biUnion V ⊆ L.T := biUnion_subset.mpr fun i hi => (p.1 i hi).sub.trans s
  have le : (∑ i ∈ I, (V i).card) ≤ (I.biUnion V).card :=
    pack_pay (fun i hi => subset_biUnion_of_mem V hi) p.2.1
  refine ⟨sup,?_⟩
  apply (d.trans (Nat.mul_le_mul_left _ (p.2.2.2.trans (Nat.mul_le_mul_left _ le)))).trans
  exact le_of_eq (by ring)

lemma Pack.end_count (o : Planar A k L) (s : T ⊆ L.T) (p : Pack A T m C I W V)
    (h : ∀ x ∈ X, value F x=0) :
    (incident (I.biUnion V) X).card ≤ 3*pairMass I W (constantRows F) := by
  let R (i : CellKey) := incident (V i) X
  have sub : incident (I.biUnion V) X ⊆ I.biUnion R := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨i,hi,c⟩ := mem_biUnion.mp a
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨c,b⟩⟩
  unfold pairMass
  rw [mul_sum]
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro i hi
  have q := p.1 i hi
  exact local_pair_bound o (q.sub.trans s) q.marks q.sup h


end GreenSweep
end

/- # Green's assertion supplies a large family of incident records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {Q B : Finset (Finset P)} {J : Finset CellKey} {g : CellKey → Finset P}

variable {d : ℕ} {a b : P → Curve}

lemma from_capture (g : type_of% @Green69.green_69) (k E : ℕ) :
    ∃ B : ℕ, ∀ {A : Finset P} {L : Latin}, Planar A k L →
      A.card^2 ≤ E*L.T.card → ∃ X ⊆ A, A.card ≤ B*X.card ∧ Green69.OnCubic X := by
  obtain ⟨c,hc,h⟩ := g k ((E:ℝ)+1)⁻¹ (by positivity)
  obtain ⟨N,hn⟩ := exists_nat_gt c⁻¹
  refine ⟨N,?_⟩
  intro A L o v
  have e : ((E:ℝ)+1)⁻¹*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A := by
    apply (inv_mul_le_iff₀ (by positivity : 0 < (E:ℝ)+1)).mpr
    exact_mod_cast v.trans (Nat.mul_le_mul (Nat.le_succ _) (table_rich o))
  obtain ⟨X,xs,sz,w⟩ := h A o.cap e
  have i : (1:ℝ) ≤ N*c := (div_le_iff₀ hc).mp (by rw [one_div]; exact hn.le)
  have f : (A.card:ℝ) ≤ N*X.card := by
    apply (le_mul_of_one_le_left (by positivity) i).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left sz (by positivity)
  exact ⟨X,xs,by exact_mod_cast f,w⟩

theorem from_green (g : type_of% @Green69.green_69) (k C : ℕ) :
    ∃ D : ℕ, ∀ {A : Finset P} {L : Latin} {T : Finset Triple} {m : ℕ}
      {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple},
      Planar A k L → T ⊆ L.T → A.card^2 ≤ C*T.card → Pack A T m C I W V →
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ A.card^2 ≤ D*pairMass I W (constantRows F) := by
  let E := 2*(8*C)
  obtain ⟨N,h⟩ := from_capture g k E
  refine ⟨3*E^2*N,?_⟩
  intro A L T m I W V o sub dense p
  obtain ⟨s,v⟩ := p.aggregate sub dense
  have pp := restrict_planar o s
  obtain ⟨Y,ys,big,c⟩ := find_core pp v
  let R := internalRecords (I.biUnion V) Y
  have rs : R ⊆ I.biUnion V := filter_subset ..
  have r : Y.card^2 ≤ E*R.card := (Nat.pow_le_pow_left (card_le_card ys) _).trans big
  obtain ⟨X,xs,j,F,nf,df,z⟩ := h (trim_planar pp ys) r
  have le : R.card ≤ Y.card^2 := sup_count (rs.trans s) (fun _ q => (mem_filter.mp q).2)
  have pay : (incident R X).card ≤ 3*pairMass I W (constantRows F) :=
    (card_le_card (filter_subset_filter _ rs)).trans (p.end_count o sub z)
  have a : Y.card*X.card ≤ E*(incident R X).card := c X xs
  refine ⟨F,nf,df,?_⟩
  calc
    _ ≤ E*Y.card^2 := big.trans (Nat.mul_le_mul_left _ le)
    _ ≤ E*(Y.card*(N*X.card)) := by rw [sq];gcongr
    _ = E*N*(Y.card*X.card) := by ring
    _ ≤ E*N*(E*(3*pairMass I W (constantRows F))) :=
      Nat.mul_le_mul_left _ (a.trans (Nat.mul_le_mul_left _ pay))
    _ = _ := by ring



end GreenSweep
end

/- # Green 69 as a test for local pairs in trapezoid cells -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSweep

open GreenBlocks OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenFreeze GreenRect

variable {A : Finset P} {k C m : ℕ} {L : Latin} {T G : Finset Triple} {θ : ℝ}

variable {I : Finset CellKey} {W : CellKey → Finset P} {V : CellKey → Finset Triple}
  {X Y : Finset P} {D E : ℕ}

variable {Q B : Finset (Finset P)} {J : Finset CellKey} {g : CellKey → Finset P}

variable {d : ℕ} {a b : P → Curve}

/-- The collection may have unboundedly many members. Its total mark
count, including repetitions, must be linear. -/
def clusterCase : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ D : ℕ, ∀ l : ℕ, ∃ m ≥ l, ∃ N H : ℕ,
    ∀ (A : Finset P) (L : Latin), N ≤ A.card → Planar A k L → separateLines L →
      A.card^2 ≤ C*L.T.card → core A L.T C → quietAll L.T A.card H →
      ∃ I W V Q, geometricPack A L.T m C I W V ∧ Collection A m D Q ∧ clustered A I W Q m D

/-- Count all ordered pairs in each small chart, with multiplicity
across charts. The pairs need not determine any triple of the table.
One polynomial test is allowed for the entire packing. -/
def pairCase : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ d D : ℕ, ∀ l : ℕ, ∃ m ≥ l, ∃ N H : ℕ,
    ∀ (A : Finset P) (L : Latin), N ≤ A.card → Planar A k L → separateLines L →
      A.card^2 ≤ C*L.T.card → core A L.T C → quietAll L.T A.card H →
      ∃ I W V a b, geometricPack A L.T m C I W V ∧ Relation a b d ∧
        A.card^2 ≤ D*pairMass I W a

theorem four_of_clusters (h : clusterCase) : fourCase := by
  intro k C hk hc
  obtain ⟨D,s⟩ := h k C hk hc
  refine ⟨cycleCost C D+1,Nat.succ_pos _,?_⟩
  intro l
  obtain ⟨m,ml,N,H,p⟩ := s (l+1)
  refine ⟨16*m,by omega,N+1,H,?_⟩
  intro A L big o sep d cr q
  obtain ⟨I,W,V,Q,t,a,c⟩ := p A L (by omega) o sep d cr q
  rcases c.rectangles o Subset.rfl t (by omega) (by omega) a with f|f|f
  · exact .inl (plentiful_mono f (Nat.le_succ _))
  · exact .inr (.inl (plentiful_mono f (Nat.le_succ _)))
  exact .inr (.inr (plentiful_mono f (Nat.le_succ _)))

theorem clusters_of_pairs (h : pairCase) : clusterCase := by
  intro k C hk hc
  obtain ⟨d,D,s⟩ := h k C hk hc
  obtain ⟨M,r⟩ := curve_groups k d (multiplier D)
  refine ⟨groupCost k d (multiplier D),?_⟩
  intro l
  obtain ⟨m,ml,N,H,p⟩ := s (M+l+1)
  refine ⟨m,by omega,N,H,?_⟩
  intro A L big o sep dense cr q
  obtain ⟨I,W,V,a,b,u,g,many⟩ := p A L big o sep dense cr q
  obtain ⟨Q,control,f⟩ := r m (by omega) A (capped_of_green o.cap) a b g
  obtain ⟨J,js,n,z⟩ := u.1.select_pairs (by omega) many
  have e : multiplier D ≤ groupCost k d (multiplier D) := by unfold groupCost;omega
  refine ⟨I,W,V,Q,u,control,J,js,n.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)),?_⟩
  intro i hi
  have v := u.1.1 i (js hi)
  exact f _ v.marks v.small (z i hi)

theorem pairs_of_green (g : type_of% @Green69.green_69) : pairCase := by
  intro k C hk hc
  obtain ⟨D,h⟩ := from_green g k C
  refine ⟨3,D,?_⟩
  intro l
  let m := l+4*k+1
  refine ⟨m,by unfold m;omega,m,1,?_⟩
  intro A L n o _ d _ _
  obtain ⟨I,W,V,p⟩ := pack_with_walls o Subset.rfl hc d (m:=m)
    (Nat.succ_pos _) (by unfold m;omega) n
  obtain ⟨F,z,df,many⟩ := h o Subset.rfl d p.1
  exact ⟨I,W,V,_,_,p,constant_relation z df,many⟩

theorem clusters_equivalent : clusterCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => four_equivalent.mp (four_of_clusters h),fun g => clusters_of_pairs (pairs_of_green g)⟩

theorem pairs_equivalent : pairCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => clusters_equivalent.mp (clusters_of_pairs h),pairs_of_green⟩



end GreenSweep
end
