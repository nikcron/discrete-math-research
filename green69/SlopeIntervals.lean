import PivotPaths

/-! # A band of slopes avoided by pivot secants

In a dense family of selected collinear triples, suppose the slopes of
these triples belong to a real interval and every secant of their middle
marks avoids that interval. Then an irreducible real cubic of degree
three contains all three marks of a positive fraction of the records.
The constants are independent of the slope interval and its length.

See GreenOrders.band_capture and partial_capture. At every slope in
the band, the dual lines of the pivots are in a fixed order. The
pivots met by an endpoint during the band form an interval in that
order. A comparison of two intersection times is likewise an interval
where both are active. This supplies bounded comparison costs without
imposing a crossing condition on arbitrary lines.
-/

/- # Extending partial comparisons on intervals -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}
variable {S : Set ℝ} {a₁ a₂ a₃ : ℝ} {g : P → ℝ}

def streak (b : ℕ → Prop) := ∀ i j k, i < j → j < k → b i → b k → b j

def flips (b : ℕ → Prop) (n : ℕ) := (range n).filter fun i => ¬ (b i ↔ b (i+1))

lemma streak.different {b : ℕ → Prop} (d : streak b) (p : i ∈ flips b n)
    (q : j ∈ flips b n) (l : i < j) : ¬ (b i ↔ b j) := by
  intro t
  have a := (mem_filter.mp p).2
  have c := (mem_filter.mp q).2
  by_cases v : b i
  · have z : b (i+1) := by
      rcases (show i+1 ≤ j from l).eq_or_lt with r|r
      · rw [r];exact t.mp v
      exact d i (i+1) j (by omega) r v (t.mp v)
    exact a (iff_of_true v z)
  have w : ¬ b j := mt t.mpr v
  have y : b (i+1) := of_not_not fun h => a (iff_of_false v h)
  have z : b (j+1) := of_not_not fun h => c (iff_of_false w h)
  rcases (show i+1 ≤ j from l).eq_or_lt with r|r
  · exact w (r ▸ y)
  exact w (d (i+1) j (j+1) r (by omega) y z)

lemma streak.bound {b : ℕ → Prop} (d : streak b) (n : ℕ) : (flips b n).card ≤ 2 := by
  have e : (univ : Finset Bool).card=2 := by simp
  rw [← e]
  apply card_le_card_of_injOn (fun i => decide (b i)) (fun _ _ => mem_univ _)
  intro i p j q r
  have z : b i ↔ b j := by simpa using congrArg (· = true) r
  rcases lt_trichotomy i j with l|l|l
  · exact (d.different p q l z).elim
  · exact l
  exact (d.different q p l z.symm).elim

def visibleOrder (F : ℕ → P → ℝ) (act : ℕ → P → Prop) (x z : P) (i : ℕ) :=
  act i x ∧ act i z ∧ F i z < F i x

def fill (F : ℕ → P → ℝ) (act : ℕ → P → Prop) (g : P → ℝ) (i : ℕ) (x : P) :=
  if act i x then F i x else g x

variable {act : ℕ → P → Prop}

lemma order_stable (h : ∀ i u v, act i u → g v < F i u)
    (a : act i x ↔ act (i+1) x) (b : act i z ↔ act (i+1) z)
    (c : visibleOrder F act x z i ↔ visibleOrder F act x z (i+1)) :
    ¬ changes (fill F act g) i x z := by
  intro t
  apply t
  by_cases p : act i x <;> by_cases q : act i z
  · simpa only [visibleOrder,fill,p,q,a.mp p,b.mp q,true_and,↓reduceIte] using c
  · simp only [fill,p,q,a.mp p,mt b.mpr q,↓reduceIte]
    exact iff_of_true (h i x z p) (h (i+1) x z (a.mp p))
  · simp only [fill,p,q,mt a.mpr p,b.mp q,↓reduceIte]
    exact iff_of_false (h i z x q).not_gt (h (i+1) z x (b.mp q)).not_gt
  simp only [fill,p,q,mt a.mpr p,mt b.mpr q,↓reduceIte]

theorem interval_swaps (h : ∀ i u v, act i u → g v < F i u)
    (a : streak fun i => act i x) (b : streak fun i => act i z)
    (c : streak (visibleOrder F act x z)) (n : ℕ) :
    (swaps (fill F act g) n x z).card ≤ 6 := by
  let L := flips (fun i => act i x) n
  let R := flips (fun i => act i z) n
  let M := flips (visibleOrder F act x z) n
  have d : swaps (fill F act g) n x z ⊆ L ∪ (R ∪ M) := by
    intro i p
    obtain ⟨r,t⟩ := mem_filter.mp p
    by_contra v
    have e {b : ℕ → Prop} (q : i ∉ flips b n) : b i ↔ b (i+1) :=
      of_not_not fun z => q (mem_filter.mpr ⟨r,z⟩)
    simp only [mem_union,not_or] at v
    exact order_stable h (e v.1) (e v.2.1) (e v.2.2) t
  exact ((card_le_card d).trans (card_union_le ..)).trans
    (Nat.add_le_add (a.bound n) ((card_union_le ..).trans (Nat.add_le_add (b.bound n) (c.bound n))))

end GreenOrders
end

/- # Order data only during the times when an endpoint is active -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}
variable {S : Set ℝ} {a₁ a₂ a₃ : ℝ} {g : P → ℝ}
variable {act : ℕ → P → Prop} {b : ℝ}

structure Partial (E B : Finset P) (T : Finset Triple) (n J : ℕ)
    (a : P → ℕ) (F : ℕ → P → ℝ) (act : ℕ → P → Prop) (b : ℝ) : Prop where
  size : E.card ≤ n
  inj : Set.InjOn a (↑B : Set P)
  index : ∀ p ∈ B, a p < n
  bounded : ∀ i x, act i x → b ≤ F i x
  levels : ∀ i c, ((part E (F i) c).filter (act i)).card ≤ J
  intervals : ∀ x ∈ E, streak fun i => act i x
  order : ∀ x ∈ E, ∀ z ∈ E, streak (visibleOrder F act x z)
  ties : ∀ t ∈ T, t.1 ∈ E ∧ t.2.1 ∈ B ∧ t.2.2 ∈ E ∧
    act (a t.2.1) t.1 ∧ act (a t.2.1) t.2.2 ∧ F (a t.2.1) t.1=F (a t.2.1) t.2.2

lemma low_labels (E : Finset P) (b : ℝ) :
    ∃ g : P → ℝ, Set.InjOn g (↑E : Set P) ∧ ∀ x, g x < b := by
  obtain ⟨θ,h⟩ := GreenSweep.general_view E
  let z := GreenNear.number E (GreenSweep.horiz θ)
  refine ⟨fun x => b-(z x : ℝ)-1,?_,fun x => ?_⟩
  · intro x p y q e
    have d : (z x : ℝ)=z y := by dsimp at e;linarith
    exact GreenNear.number_inj h p q (show z x=z y by exact_mod_cast d)
  linarith only [Nat.cast_nonneg (α:=ℝ) (z x)]

lemma Partial.complete (p : Partial E B T n J a F act b) :
    ∃ G, Displays E B T n (J+6) a G := by
  obtain ⟨g,f,h⟩ := low_labels E b
  refine ⟨fill F act g,p.size,p.inj,p.index,?_,?_,?_⟩
  · intro i c
    have s : part E (fill F act g i) c ⊆
        ((part E (F i) c).filter (act i)) ∪ part E g c := by
      intro x t
      obtain ⟨m,e⟩ := mem_filter.mp t
      unfold fill at e
      split at e
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,e⟩,by assumption⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨m,e⟩)
    have y : (part E g c).card ≤ 1 := card_le_one.mpr fun _ l _ r =>
      f (mem_filter.mp l).1 (mem_filter.mp r).1 ((mem_filter.mp l).2.trans (mem_filter.mp r).2.symm)
    exact ((card_le_card s).trans (card_union_le ..)).trans
      (Nat.add_le_add (p.levels i c) (y.trans (by decide)))
  · have u (x) (hx : x ∈ E) (z) (hz : z ∈ E) : (swaps (fill F act g) (2*n) x z).card ≤ 6 :=
      interval_swaps (fun i y v a => (h v).trans_le (p.bounded i y a))
        (p.intervals x hx) (p.intervals z hz) (p.order x hx z hz) _
    apply (sum_le_card_nsmul E _ _ (fun x hx => sum_le_card_nsmul E _ _ (u x hx))).trans
    rw [smul_eq_mul,smul_eq_mul]
    exact (Nat.mul_le_mul p.size (Nat.mul_le_mul p.size (Nat.le_add_left 6 J))).trans_eq (by ring)
  intro w r
  obtain ⟨x,y,z,q,t,l⟩ := p.ties _ r
  exact ⟨x,y,z,by rwa [fill,fill,if_pos q,if_pos t]⟩

theorem partial_capture (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A B E : Finset P} {T : Finset Triple} {a : P → ℕ} {F : ℕ → P → ℝ}
      {act : ℕ → P → Prop} {b : ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      Partial E B T A.card J a F act b → richCopy T A.card K := by
  obtain ⟨K,N,z,u⟩ := order_capture k C (J+6) kp cp
  refine ⟨K,N,z,?_⟩
  intro A B E T a F act b h cap t den p
  obtain ⟨G,g⟩ := p.complete
  exact u h cap t den g

end GreenOrders
end

/- # Transverse intersections along an ordered family in a strip -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}
variable {S : Set ℝ} {a₁ a₂ a₃ : ℝ} {g : P → ℝ}
variable {lo hi d₁ d₂ : ℝ} {Y₀ : ℕ → P}

def ht (p : P) (t : ℝ) := p.2-t*p.1

def lanes (Y : ℕ → P) (l : ℕ) (lo hi : ℝ) :=
  ∀ i j : ℕ, i < j → j < l → ∀ t ∈ Set.Icc lo hi, ht (Y i) t < ht (Y j) t

def pos (Y : ℕ → P) (i : ℕ) (x : P) := GreenBlocks.slope (Y i) x

def onLane (Y : ℕ → P) (l : ℕ) (lo hi : ℝ) (i : ℕ) (x : P) :=
  i < l ∧ x.1 ≠ (Y i).1 ∧ pos Y i x ∈ Set.Icc lo hi

lemma level_diff (t : ℝ) (d : x.1≠(Y i).1) :
    ht x t-ht (Y i) t=(pos Y i x-t)*(x.1-(Y i).1) := by
  have b : pos Y i x*(x.1-(Y i).1) = x.2-(Y i).2 := div_mul_cancel₀ _ (sub_ne_zero.mpr d)
  unfold ht
  linarith only [b]

lemma lane_meet (a : onLane Y l lo hi i x) : ht x (pos Y i x)=ht (Y i) (pos Y i x) :=
  sub_eq_zero.mp (by rw [level_diff _ a.2.1,sub_self,zero_mul])

lemma pos_unique (d : x.1≠(Y i).1) (t : ℝ) (e : ht x t=ht (Y i) t) : pos Y i x=t := by
  have b := level_diff t d
  rw [e,sub_self] at b
  exact sub_eq_zero.mp ((mul_eq_zero.mp b.symm).resolve_right (sub_ne_zero.mpr d))

lemma lanes.across (u : lanes Y l lo hi) (m : i < j)
    (a : onLane Y l lo hi i x) (b : onLane Y l lo hi j x) :
    (pos Y i x < pos Y j x ∧ x.1 < (Y i).1 ∧ x.1 < (Y j).1) ∨
    (pos Y j x < pos Y i x ∧ (Y i).1 < x.1 ∧ (Y j).1 < x.1) := by
  have h := u i j m b.1 _ a.2.2
  have t := u i j m b.1 _ b.2.2
  rw [← lane_meet a] at h
  rw [← lane_meet b] at t
  have p := sub_neg.mpr h
  have q := sub_pos.mpr t
  rw [level_diff _ b.2.1] at p
  rw [level_diff _ a.2.1] at q
  rw [mul_neg_iff] at p
  rw [mul_pos_iff] at q
  simp only [sub_pos,sub_neg] at p q
  grind

lemma lanes.middle (u : lanes Y l lo hi) (m : i < j) (n : j < k)
    (a : onLane Y l lo hi i x) (b : onLane Y l lo hi k x) :
    onLane Y l lo hi j x ∧ pos Y j x ∈ Set.uIcc (pos Y i x) (pos Y k x) := by
  have j' := n.trans b.1
  have r := u i j m j' _ a.2.2
  have s := u j k n b.1 _ b.2.2
  rw [← lane_meet a] at r
  rw [← lane_meet b] at s
  have d : x.1 ≠ (Y j).1 := by
    intro e
    unfold ht at r s
    rw [e] at r s
    linarith only [r,s]
  let f (t : ℝ) := ht x t - ht (Y j) t
  have g : Continuous f := by unfold f ht;fun_prop
  have w : (0:ℝ) ∈ Set.uIcc (f (pos Y i x)) (f (pos Y k x)) :=
    Set.mem_uIcc.mpr (Or.inl ⟨(sub_neg.mpr r).le,(sub_pos.mpr s).le⟩)
  obtain ⟨t,c,eq⟩ := intermediate_value_uIcc
    (g.continuousOn : ContinuousOn f (Set.uIcc (pos Y i x) (pos Y k x))) w
  have z := pos_unique d t (sub_eq_zero.mp eq)
  rw [← z] at c
  have aa := a.2.2
  have bb := b.2.2
  refine ⟨⟨j',d,?_⟩,c⟩
  rcases Set.mem_uIcc.mp c with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨aa.1.trans p,q.trans bb.2⟩
  exact ⟨bb.1.trans p,q.trans aa.2⟩

lemma lanes.contiguous (u : lanes Y l lo hi) (x : P) :
    streak fun i => onLane Y l lo hi i x :=
  fun _ _ _ a b p q => (u.middle a b p q).1

end GreenOrders
end

/- # Order changes inside a shared slope interval -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}
variable {S : Set ℝ} {a₁ a₂ a₃ : ℝ} {g : P → ℝ}
variable {lo hi d₁ d₂ : ℝ} {Y₀ : ℕ → P}

lemma pos_lead (a : onLane Y l lo hi i x) (b : onLane Y l lo hi i z)
    (p : (Y i).1 < z.1) :
    pos Y i z < pos Y i x ↔ ht z (pos Y i x) < ht x (pos Y i x) := by
  symm
  rw [lane_meet a,← sub_neg,level_diff _ b.2.1]
  simp only [mul_neg_iff,sub_neg,sub_pos]
  grind

lemma pos_trail (a : onLane Y l lo hi i x) (b : onLane Y l lo hi i z)
    (p : z.1 < (Y i).1) :
    pos Y i z < pos Y i x ↔ ht x (pos Y i x) < ht z (pos Y i x) := by
  symm
  rw [lane_meet a,← sub_pos,level_diff _ b.2.1]
  simp only [mul_pos_iff,sub_neg,sub_pos]
  grind

lemma between_ht (a : ht x a₁ < ht z a₁) (b : ht x a₃ < ht z a₃)
    (u : a₂ ∈ Set.uIcc a₁ a₃) : ht x a₂ < ht z a₂ := by
  have t (p : P) (i : ℝ) : ht p i=GreenSweep.alt 0 i p := by
    simp [ht,GreenSweep.alt,GreenSweep.horiz]
  simp only [t] at a b ⊢
  rcases Set.mem_uIcc.mp u with ⟨p,q⟩|⟨p,q⟩
  · exact GreenSweep.between_strict p q a b
  exact GreenSweep.between_strict p q b a

lemma lanes.agree (u : lanes Y l lo hi) (m : i < j)
    (a : onLane Y l lo hi i x) (b : onLane Y l lo hi j x) :
    ((Y i).1 < x.1 ↔ (Y j).1 < x.1) := by
  rcases u.across m a b with ⟨_,p,q⟩|⟨_,p,q⟩
  · exact iff_of_false p.not_gt q.not_gt
  exact iff_of_true p q

lemma lanes.ordered (u : lanes Y l lo hi) (x z : P) :
    streak (visibleOrder (pos Y) (onLane Y l lo hi) x z) := by
  intro i j k m n p q
  obtain ⟨a,b,t⟩ := p
  obtain ⟨c,d,y⟩ := q
  obtain ⟨e,w⟩ := u.middle m n a c
  obtain ⟨f,_⟩ := u.middle m n b d
  refine ⟨e,f,?_⟩
  rcases lt_or_gt_of_ne f.2.1 with h|h
  · have g := lt_of_le_of_ne (le_of_not_gt (mt (u.agree m b f).mp h.not_gt)) b.2.1
    have r := lt_of_le_of_ne (le_of_not_gt (mt (u.agree n f d).mpr h.not_gt)) d.2.1
    exact (pos_trail e f h).mpr (between_ht ((pos_trail a b g).mp t) ((pos_trail c d r).mp y) w)
  have g := (u.agree m b f).mpr h
  have r := (u.agree n f d).mp h
  exact (pos_lead e f h).mpr (between_ht ((pos_lead a b g).mp t) ((pos_lead c d r).mp y) w)

end GreenOrders
end

/- # When secants of the pivots avoid the slopes of the records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}
variable {S : Set ℝ} {a₁ a₂ a₃ : ℝ} {g : P → ℝ}
variable {lo hi d₁ d₂ : ℝ} {Y₀ : ℕ → P}

/-- Only the chosen triples must cross in the designated slope band. -/
def through (lo hi : ℝ) (t : Triple) :=
  ∃ s ∈ Set.Icc lo hi, ht t.1 s=ht t.2.1 s ∧ ht t.2.2 s=ht t.2.1 s

def band (B : Finset P) (lo hi : ℝ) :=
  ∀ x ∈ B, ∀ z ∈ B, x ≠ z → ∀ t ∈ Set.Icc lo hi, ht x t≠ht z t

lemma no_parallel (d : x ≠ y) (a : ht x d₁=ht y d₁) : x.1≠y.1 := by
  intro t
  unfold ht at a
  rw [t] at a
  exact d (Prod.ext t (sub_left_inj.mp a))

lemma lanes.display (u : lanes Y l lo hi) (cap : Green69.AtMostOnLine k A) (ln : l ≤ A.card)
    (t : triples A T) (p : ∀ w ∈ T, w.2.1 ∈ (range l).image Y ∧ through lo hi w) :
    Partial A ((range l).image Y) T A.card (2*k) (visit Y l) (pos Y) (onLane Y l lo hi) lo := by
  refine ⟨le_rfl,visit_inj ..,fun _ e => (visit_spec e).1.trans_le ln,fun _ _ h => h.2.2.1,
    ?_,fun x _ => u.contiguous x,fun x _ z _ => u.ordered x z,?_⟩
  · intro i c
    exact (card_filter_le ..).trans (slope_fiber (capped_of_green cap) (Y i) c)
  intro w h
  obtain ⟨x,_,z,d,_,e,_⟩ := t w h
  obtain ⟨b,v,r,g,q⟩ := p _ h
  obtain ⟨i,y⟩ := visit_spec b
  rw [← y] at g q d e
  have a := no_parallel d g
  have b' := no_parallel e.symm q
  have c := pos_unique a _ g
  have f := pos_unique b' _ q
  exact ⟨x,b,z,⟨i,a,c.symm ▸ r⟩,⟨i,b',f.symm ▸ r⟩,c.trans f.symm⟩

lemma band.consistent (u : band B lo hi) (a : x ∈ B) (b : z ∈ B) (d : ht x lo < ht z lo)
    (c : d₁ ∈ Set.Icc lo hi) : ht x d₁ < ht z d₁ := by
  by_contra! h
  let f (t : ℝ) := ht x t-ht z t
  have g : Continuous f := by unfold f ht;fun_prop
  have e : (0:ℝ) ∈ Set.uIcc (f lo) (f d₁) :=
    Set.mem_uIcc.mpr (Or.inl ⟨(sub_neg.mpr d).le,sub_nonneg.mpr h⟩)
  obtain ⟨v,j,l⟩ := intermediate_value_uIcc
    (g.continuousOn : ContinuousOn f (Set.uIcc lo d₁)) e
  rw [Set.uIcc_of_le c.1] at j
  exact u _ a _ b (by intro eq;rw [eq] at d;exact lt_irrefl _ d) v
    ⟨j.1,j.2.trans c.2⟩ (sub_eq_zero.mp l)

open GreenNear

lemma band.sort (u : band B lo hi) (w : lo ≤ hi) :
    ∃ Y : ℕ → P, lanes Y B.card lo hi ∧ B ⊆ (range B.card).image Y := by
  let g (x : P) := ht x lo
  have h : Set.InjOn g (↑B : Set P) := by
    intro x a z b e
    by_contra l
    exact u _ a _ b l lo ⟨le_rfl,w⟩ e
  refine ⟨lookup B g,?_,?_⟩
  · intro i j m l t r
    obtain ⟨a,p⟩ := lookup_spec h (m.trans l)
    obtain ⟨b,q⟩ := lookup_spec h l
    exact u.consistent a b ((number_iff (w:=g) a).mp (by rwa [p,q])) r
  intro x a
  obtain ⟨i,p⟩ := lookup_spec h (number_lt g a)
  exact mem_image.mpr ⟨_,mem_range.mpr (number_lt g a),number_inj h i a p⟩

/-- A fixed positive proportion of selected records can be captured
if their slopes stay in a band avoided by all secants of the pivots. -/
theorem band_capture (k C : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A B : Finset P} {T : Finset Triple} {lo hi : ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      B.card ≤ A.card → lo ≤ hi → band B lo hi →
      (∀ t ∈ T, t.2.1 ∈ B ∧ through lo hi t) → richCopy T A.card K := by
  obtain ⟨K,N,z,u⟩ := partial_capture k C (2*k) kp cp
  refine ⟨K,N,z,?_⟩
  intro A B T lo hi big cap t den size w h b
  obtain ⟨Y,p,s⟩ := h.sort w
  exact u big cap t den (p.display cap size t (fun w e => ⟨s (b w e).1,(b w e).2⟩))

end GreenOrders
end
