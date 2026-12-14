import LocalWindows

/-!
# A maximal inequality for cubic traces at the square-root scale

A table on n labels has distinct integer sites in the plane. Occurrences
of each label can be visited in time D n at unit speed. It is enough
that every label subset X supports at most |X|² complete records.

The new step is a packing argument for squares seeing many labels.
It charges disjoint intervals of visiting times across all radii at
once. The resulting maximal estimate uses threshold K m in a square
of radius m². Its error apart from the term for global concentrations
is at most (16200/K² + 98 K/r) (D+1) n² for all m ≥ r and K ≥ 9.

This extends the earlier GreenWindows.maximal. The local question
was motivated by N. Thrubwell, Collinear triples, cubic curves and
visibility Ramsey, §2, https://hexagonmath.org/pdf/2612.01655v1.
-/

noncomputable section
open scoped Classical
open Finset

namespace GreenMaximal
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges GreenWindows
variable {A W X : Finset P} {T U G : Finset Triple}
    {K D n b m r s q : ℕ} {a : P} {t u : Triple} {F : Curve}
    {f : Triple → ℤ × ℤ} {x y z : ℤ × ℤ}

/-- A finite packing estimate. A center of maximal radius can pay for
every remaining center whose budget set meets its own. -/
lemma packing {α β : Type*} [DecidableEq β] (U : Finset α) (B : Finset β)
    (ρ : α → ℕ) (J : α → Finset β) (w d : ℕ)
    (sub : ∀ i ∈ U, J i ⊆ B)
    (step : ∀ S ⊆ U, ∀ i ∈ S, (∀ j ∈ S, ρ j ≤ ρ i) →
      w*(S.filter fun j => ¬ Disjoint (J i) (J j)).card ≤ d*(J i).card)
    (ne : ∀ i ∈ U, (J i).Nonempty) : w*U.card ≤ d*B.card := by
  suffices ∀ S ⊆ U, ∀ L : Finset β, (∀ i ∈ S, J i ⊆ L) → w*S.card ≤ d*L.card from
    this U Subset.rfl B sub
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h L hl
    rcases eq_empty_or_nonempty S with hS | hS
    · simp [hS]
    obtain ⟨i,hi,top⟩ := S.exists_max_image ρ hS
    let V := S.filter fun j => ¬ Disjoint (J i) (J j)
    have cost : w*V.card ≤ d*(J i).card := step _ h _ hi top
    have vi : i ∈ V := mem_filter.mpr ⟨hi,not_disjoint_iff.mpr (by
      obtain ⟨x,hx⟩ := ne i (h hi)
      exact ⟨x,hx,hx⟩)⟩
    have small : S \ V ⊂ S := ⟨sdiff_subset,
      fun e => (mem_sdiff.mp (e hi)).2 vi⟩
    have left := ih _ small (sdiff_subset.trans h) (L \ J i) (by
      intro j hj x hx
      obtain ⟨hs,hv⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨hl _ hs hx,fun hy =>
        hv (mem_filter.mpr ⟨hs,not_disjoint_iff.mpr ⟨x,hy,hx⟩⟩)⟩)
    calc
      _ ≤ w*(V.card + (S \ V).card) :=
        Nat.mul_le_mul_left _ (card_le_card_sdiff_add_card.trans_eq (Nat.add_comm ..))
      _ ≤ d*((J i).card + (L \ J i).card) := by
        rw [mul_add,mul_add]; exact Nat.add_le_add cost left
      _ = _ := by rw [add_comm,card_sdiff_add_card_eq_card (hl i hi)]

def times (T : Finset Triple) (f : Triple → ℤ × ℤ) (h : P → Triple → ℕ)
    (t : Triple) (m : ℕ) : Finset (P × ℕ) :=
  ((marksOf (patch T f (f t) (3*m))).biUnion fun a =>
    ((patch T f (f t) (3*m)).filter (uses a)).biUnion fun u =>
       ({a} : Finset P) ×ˢ Ico (h a u) (h a u+m))

lemma time_iff {h : P → Triple → ℕ} {i : ℕ} :
    (a,i) ∈ times T f h t m ↔
      ∃ u ∈ patch T f (f t) (3*m), uses a u ∧ h a u ≤ i ∧ i < h a u + m := by
  constructor
  · intro hs
    obtain ⟨c,_,hy⟩ := mem_biUnion.mp hs
    obtain ⟨u,hu,hw⟩ := mem_biUnion.mp hy
    obtain ⟨hc,hi⟩ := mem_product.mp hw
    have : a = c := mem_singleton.mp hc
    subst c
    exact ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,mem_Ico.mp hi⟩
  rintro ⟨u,hu,ha,hh⟩
  exact mem_biUnion.mpr ⟨a,label_iff.mpr ⟨u,hu,ha⟩,
    mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,ha⟩,
      mem_product.mpr ⟨mem_singleton.mpr rfl,mem_Ico.mpr hh⟩⟩⟩

lemma time_cost (h : P → Triple → ℕ) (t : Triple) (m : ℕ) :
    (marksOf (patch T f (f t) (3*m))).card*m ≤ (times T f h t m).card := by
  let W := marksOf (patch T f (f t) (3*m))
  have e (a) (ha : a ∈ W) : ∃ u ∈ patch T f (f t) (3*m), uses a u := label_iff.mp ha
  choose! u hu using e
  suffices (W ×ˢ range m).card ≤ (times T f h t m).card by simpa [W] using this
  apply card_le_card_of_injOn (fun p : P × ℕ => (p.1,h p.1 (u p.1)+p.2))
  · rintro ⟨a,i⟩ hp
    obtain ⟨ha,hi⟩ := mem_product.mp hp
    refine time_iff.mpr ⟨_,(hu a ha).1,(hu a ha).2,by simp,?_⟩
    exact Nat.add_lt_add_left (mem_range.mp hi) _
  rintro ⟨a,i⟩ _ ⟨b,j⟩ _ eq
  have : a = b := (Prod.mk.inj eq).1
  subst b
  exact Prod.ext rfl (Nat.add_left_cancel (Prod.mk.inj eq).2)

/-- A square that may be too crowded for the trace estimate. -/
def crowded (T : Finset Triple) (f : Triple → ℤ × ℤ) (n K : ℕ) :=
  T.filter fun t => ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
    K^2*m < 72*(marksOf (patch T f (f t) (3*m))).card

private lemma cost_le {K x m w : ℕ} (pos : 0 < m) (a : x ≤ (2*(7*m)+1)^2)
    (b : K^2*m^2 < 72*w) : K^2*x ≤ 16200*w := by
  have t := a.trans (Nat.pow_le_pow_left (show 2*(7*m)+1 ≤ 15*m by omega) 2)
  linarith only [Nat.mul_le_mul_left (K^2) t,b]

theorem crowded_bound (v : visits T f (D*n)) (s : supported T A) (a : A.card ≤ n)
    (ip : Set.InjOn f (↑T : Set Triple)) (K : ℕ) :
    K^2*(crowded T f n K).card ≤ 16200*(D+1)*n^2 := by
  obtain ⟨h,time,dist⟩ := v
  let U := crowded T f n K
  let B := A ×ˢ range ((D+1)*n)
  have e (t) (ht : t ∈ U) : ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
      K^2*m < 72*(marksOf (patch T f (f t) (3*m))).card := (mem_filter.mp ht).2
  choose! ρ hr using e
  let J := fun t => times T f h t (ρ t)
  have sub : ∀ t ∈ U, J t ⊆ B := by
    rintro t ht ⟨p,i⟩ hi
    obtain ⟨u,hu,hp,_,clock⟩ := time_iff.mp hi
    have hu' := (mem_filter.mp hu).1
    have hp' : p ∈ A :=
      labels_sub s f _ _ (label_iff.mpr ⟨u,hu,hp⟩)
    refine mem_product.mpr ⟨hp',mem_range.mpr ?_⟩
    rw [add_mul,one_mul]
    exact clock.trans_le (Nat.add_le_add (time p u hu' hp) (hr _ ht).2.1)
  have large (t) (ht : t ∈ U) : K^2*(ρ t)^2 < 72*(J t).card := by
    have hs := Nat.mul_lt_mul_of_pos_right (hr _ ht).2.2 (hr _ ht).1
    rw [mul_assoc, mul_assoc 72,←sq] at hs
    exact hs.trans_le (Nat.mul_le_mul_left _ (time_cost h t (ρ t)))
  refine (packing U B ρ J (K^2) 16200 sub ?_ ?_).trans ?_
  · intro S su t ht top
    have hs : S ⊆ T := su.trans (filter_subset ..)
    have close : (S.filter fun j => ¬ Disjoint (J t) (J j)) ⊆ patch T f (f t) (7*ρ t) := by
      intro j hj
      obtain ⟨js,d⟩ := mem_filter.mp hj
      obtain ⟨⟨p,i⟩,x,y⟩ := not_disjoint_iff.mp d
      obtain ⟨u,hu,c,lo,hi⟩ := time_iff.mp x
      obtain ⟨w,hw,g,lo',hi'⟩ := time_iff.mp y
      obtain ⟨us,ud⟩ := mem_filter.mp hu
      obtain ⟨ws,wd⟩ := mem_filter.mp hw
      have le := top _ js
      have z := dist p w ws g u us c (ρ t) (by omega) (by omega)
      exact mem_filter.mpr ⟨hs js,box_triangle (box_reverse wd)
        (box_triangle z ud (l:=4*ρ t) (by omega)) (by omega)⟩
    have pos := (hr _ (su ht)).1
    have bound := (card_le_card close).trans (patch_card ip _ _)
    exact cost_le pos bound (large t (su ht))
  · intro t ht
    have hh := large t ht
    exact card_pos.mp (by omega)
  rw [show B = A ×ˢ range ((D+1)*n) from rfl,card_product,card_range]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)).trans_eq (by ring)

/-- A condition only on complete records inside each set of labels. -/
def squareBound (T : Finset Triple) : Prop :=
  ∀ X : Finset P, (internalRecords T X).card ≤ X.card^2

lemma square_of_ends (h : Set.InjOn tipsOf (↑T : Set Triple)) : squareBound T := by
  intro X
  rw [sq,← card_product]
  apply card_le_card_of_injOn tipsOf
  · intro t ht
    obtain ⟨_,x,_,z⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨x,z⟩
  exact h.mono (show (↑(internalRecords T X) : Set Triple) ⊆ ↑T from
    fun _ e => (mem_filter.mp e).1)

/-- The same large-trace estimate as in GreenGrowth, with the
internal-record estimate supplied directly. -/
lemma square_charge (l : squareBound T) (sup : supported G W) (sub : G ⊆ T)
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
    have a := l X
    rw [sq] at a
    exact a.trans (Nat.mul_le_mul_left _ (mem_filter.mp hx).2.2.1)
  apply (card_le_card cover).trans
  apply (card_biUnion_le.trans (sum_le_sum cost)).trans
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (trace_sum scale b)

lemma trace_top (l : squareBound T) (h : limited T q)
    (w : X ∈ traces A s b) : (internalRecords T X).card ≤ X.card*q := by
  obtain ⟨F,u,rfl⟩ := (mem_filter.mp w).2.2.2
  have v : internalRecords T (zerosIn A F) ⊆ hits T F := by
    intro t ht
    obtain ⟨y,z,g,j⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨y,(mem_filter.mp z).2,(mem_filter.mp g).2,(mem_filter.mp j).2⟩
  rcases le_total q (zerosIn A F).card with p|p
  · exact (card_le_card v).trans ((h F u).trans (by rw [sq];exact Nat.mul_le_mul_right _ p))
  have y := l (zerosIn A F)
  rw [sq] at y
  exact y.trans (Nat.mul_le_mul_left _ p)

/-- The large trace count uses the largest *complete record* family on
a cubic. A bound on the number of points of any one cubic also suffices. -/
theorem sum_top (l : squareBound T) (h : limited T q) (g : G ⊆ T) (u : supported T A)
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

/-- A witness at a nearby scale can be charged at a dyadic scale. -/
def alert (T : Finset Triple) (f : Triple → ℤ × ℤ) (K r : ℕ) (t : Triple) :=
  localCubic (marksOf (patch T f (f t) (4*r^2))) (K*r) t

def last (T : Finset Triple) (f : Triple → ℤ × ℤ) (n K r : ℕ) :=
  (T \ crowded T f n K).filter fun t => alert T f K r t ∧ ¬ alert T f K (2*r) t

def closeTraces (T : Finset Triple) (f : Triple → ℤ × ℤ) (K r : ℕ) :=
  T.filter fun t => ∃ m ≥ r, localCubic (marksOf (patch T f (f t) (m^2))) (K*m) t

def passes (T : Finset Triple) (f : Triple → ℤ × ℤ) (n K r : ℕ) :=
  (T \ crowded T f n K).filter fun t =>
    alert T f K r t ∨ t ∈ closeTraces T f K r

lemma advances_scale (T : Finset Triple) (f : Triple → ℤ × ℤ) (n K r : ℕ) :
    passes T f n K r ⊆ last T f n K r ∪ passes T f n K (2*r) := by
  intro t ht
  obtain ⟨sub,seen⟩ := mem_filter.mp ht
  by_cases a : alert T f K (2*r) t
  · exact mem_union_right _ (mem_filter.mpr ⟨sub,Or.inl a⟩)
  rcases seen with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨sub,h,a⟩)
  obtain ⟨u,m,p,h⟩ := mem_filter.mp h
  by_cases l : 2*r ≤ m
  · exact mem_union_right _ (mem_filter.mpr ⟨sub,Or.inr (mem_filter.mpr ⟨u,m,l,h⟩)⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨sub,?_,a⟩)
  have ss : patch T f (f t) (m^2) ⊆ patch T f (f t) (4*r^2) := by
    intro b hb
    obtain ⟨bt,d⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨bt,box_widen d ?_⟩
    exact (Nat.pow_le_pow_left (le_of_not_ge l) 2).trans_eq (by ring)
  exact lower_threshold (GreenGrowth.Layout.monotone_cubic (marks_mono ss) h)
    (Nat.mul_le_mul_left _ p)

lemma last_patch (l : squareBound T) (hr : 0 < r) (rn : 4*r^2 ≤ n) (K : ℕ) (z : ℤ × ℤ) :
    (patch (last T f n K r) f z (4*r^2)).card ≤
    2*(marksOf (patch T f z (2*(4*r^2)))).card*(K*(2*r)) := by
  let m := 4*r^2
  let G := patch (last T f n K r) f z m
  let W := marksOf (patch T f z (2*m))
  have sub (t) (ht : t ∈ G) : t ∈ T := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  have sup : supported G W := by
    intro t ht
    apply support_self
    exact mem_filter.mpr ⟨sub _ ht,box_widen (mem_filter.mp ht).2 (by omega)⟩
  rcases eq_empty_or_nonempty G with e|e
  · exact (congrArg card e).trans_le (by simp)
  have scale : 18*W.card ≤ (K*r)^2 := by
    obtain ⟨t,ht⟩ := e
    have low := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
    have w : W ⊆ marksOf (patch T f (f t) (3*m)) :=
      marks_mono (patch_sub Subset.rfl (box_reverse (mem_filter.mp ht).2) (by omega))
    have cap : 72*(marksOf (patch T f (f t) (3*m))).card ≤ K^2*m :=
      le_of_not_gt fun h => low (mem_filter.mpr ⟨sub _ ht,m,by unfold m;positivity,rn,h⟩)
    have h := (Nat.mul_le_mul_left 72 (card_le_card w)).trans cap
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    exact (show 4*(18*W.card) = 72*W.card by ring).trans_le
      (h.trans_eq (by unfold m;ring))
  apply square_charge l sup (fun _ h => sub _ h) scale
  intro t ht
  obtain ⟨hu,pos⟩ := mem_filter.mp ht
  obtain ⟨_,⟨F,u,g,h⟩,stop⟩ := mem_filter.mp hu
  refine ⟨F,u,g,h.trans (card_le_card ?_),?_⟩
  · apply filter_subset_filter
    exact marks_mono (patch_sub Subset.rfl pos (by omega))
  by_contra! hbig
  apply stop
  have ss : W ⊆ marksOf (patch T f (f t) (4*(2*r)^2)) :=
    marks_mono (patch_sub Subset.rfl (box_reverse pos) (by unfold m;nlinarith))
  exact GreenGrowth.Layout.monotone_cubic ss ⟨F,u,g,hbig.le⟩

lemma last_bound (l : squareBound T) (v : visits T f (D*n)) (s : supported T A)
    (a : A.card ≤ n) (hr : 0 < r) (rn : 4*r^2 ≤ n) (K : ℕ) :
    r*(last T f n K r).card ≤ 49*K*(D+1)*n^2 := by
  obtain ⟨Z,h⟩ := sum_patch (last T f n K r) f (4*r^2)
  have w := sum_width v s a (by positivity) rn Z
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16*r^3 by positivity)
  calc
    _ = (last T f n K r).card * (4*r^2)^2 := by ring
    _ ≤ (last T f n K r).card * (2*(4*r^2)+1)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := h.symm
    _ ≤ ∑ z ∈ Z, 2*(marksOf (patch T f z (2*(4*r^2)))).card*(K*(2*r)) :=
      sum_le_sum (fun z _ => last_patch l hr rn K z)
    _ ≤ 2*(49*(D+1)*n^2*(4*r^2))*(K*(2*r)) := by
      rw [← sum_mul,← mul_sum]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w)
    _ = _ := by ring

lemma passes_bound (l : squareBound T) (v : visits T f (D*n)) (s : supported T A)
    (a : A.card ≤ n) (h : limited T q) (hk : 9 ≤ K) (hr : 0 < r) :
    r*(passes T f n K r).card ≤ 98*K*(D+1)*n^2+r*(2*n*q) := by
  suffices ∀ j : ℕ, ∀ b : ℕ, 0 < b → n < b+j →
      b*(passes T f n K b).card ≤ 98*K*(D+1)*n^2+b*(2*n*q) from
    this n r hr (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro b hb e
    by_cases c : 4*b^2 ≤ n
    · have y : b ≤ n := by nlinarith
      have u := ih (j-1) (by omega) (2*b) (by omega) (by omega)
      have k := last_bound l v s a hb c K
      have d := Nat.mul_le_mul_left b
        ((card_le_card (advances_scale T f n K b)).trans (card_union_le ..))
      rw [mul_add] at d
      nlinarith only [k,d,u]
    have w : 18*A.card ≤ (K*b)^2 := calc
      _ ≤ 18*(4*b^2) := Nat.mul_le_mul_left _ (a.trans (le_of_not_ge c))
      _ = 72*b^2 := by ring
      _ ≤ K^2*b^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := (mul_pow ..).symm
    have d : (passes T f n K b).card ≤ 2*A.card*q := by
      apply sum_top l h ((filter_subset ..).trans sdiff_subset) s w
      intro t ht
      rcases (mem_filter.mp ht).2 with p|p
      · exact GreenGrowth.Layout.monotone_cubic (labels_sub s _ _ _) p
      obtain ⟨_,m,g,u⟩ := mem_filter.mp p
      exact lower_threshold (GreenGrowth.Layout.monotone_cubic (labels_sub s _ _ _) u)
        (Nat.mul_le_mul_left _ g)
    have cap := d.trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 a))
    exact (Nat.mul_le_mul_left b cap).trans (Nat.le_add_left _ _)

/-- The square-root maximal inequality. The visiting path, label set and
table are fixed. The witnessing scale and cubic can vary with the record. -/
theorem maximal_square (l : squareBound T) (ip : Set.InjOn f (↑T : Set Triple))
    (v : visits T f (D*n)) (s : supported T A) (a : A.card ≤ n) (h : limited T q)
    (hk : 9 ≤ K) (hr : 0 < r) :
    K^2*r*(closeTraces T f K r).card ≤
    (16200*r+98*K^3)*(D+1)*n^2 + K^2*r*(2*n*q) := by
  have sub : closeTraces T f K r ⊆ crowded T f n K ∪ passes T f n K r := by
    intro t ht
    by_cases c : t ∈ crowded T f n K
    · exact mem_union_left _ c
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ht).1,c⟩,.inr ht⟩)
  have p := Nat.mul_le_mul_left r (crowded_bound v s a ip K)
  have u := Nat.mul_le_mul_left (K^2) (passes_bound l v s a h hk hr)
  have b := Nat.mul_le_mul_left (K^2*r) ((card_le_card sub).trans (card_union_le ..))
  linarith only [p,u,b]

def earlier (T : Finset Triple) (f : Triple → ℤ × ℤ) (r : ℕ) :=
  T.filter fun t => ∃ m ≥ r, localCubic (marksOf (patch T f (f t) (m^3))) (m^2) t

lemma earlier_sub (h : (K+1)^2 ≤ r) :
    earlier T f r ⊆ closeTraces T f K (r*K) := by
  intro t ht
  obtain ⟨a,m,lo,e⟩ := mem_filter.mp ht
  let d := (m^3).sqrt
  have low : (K+1)^2 ≤ m := h.trans lo
  have sq : d^2 ≤ m^3 := by rw [pow_two]; exact Nat.le_sqrt.mp le_rfl
  have sup : m^3 < (d+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  have rd : r*K ≤ d := by
    apply Nat.le_sqrt.mpr
    rw [← pow_two,mul_pow]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left lo 2) ((Nat.pow_le_pow_left (Nat.le_succ K) 2).trans low)).trans_eq (by ring)
  have kd : K ≤ d := (Nat.le_mul_of_pos_left K (by nlinarith : 0 < r)).trans rd
  have c : K*(d+1) ≤ m^2 := calc
    _ ≤ (K+1)*d := by linarith
    _ ≤ m^2 := by
      apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
      rw [mul_pow]
      exact (Nat.mul_le_mul low sq).trans_eq (by ring)
  have sub : patch T f (f t) (m^3) ⊆ patch T f (f t) ((d+1)^2) := by
    intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1,box_widen (mem_filter.mp hb).2 sup.le⟩
  exact mem_filter.mpr ⟨a,d+1,by omega,lower_threshold
    (GreenGrowth.Layout.monotone_cubic (marks_mono sub) e) c⟩

/-- The earlier radius-cubed theorem for arbitrary tables with the
first and last positions determining a record. The constant improves. -/
theorem maximal_ends (l : Set.InjOn tipsOf (↑T : Set Triple))
    (ip : Set.InjOn f (↑T : Set Triple)) (v : visits T f (D*n)) (s : supported T A)
    (a : A.card ≤ n) (h : limited T q) (hr : 144 ≤ r) :
    r*(earlier T f r).card ≤ 32498*(D+1)*n^2+r*(2*n*q) := by
  let K := r.sqrt-1
  have p : 12 ≤ r.sqrt := Nat.le_sqrt.mpr hr
  have hk : 9 ≤ K := by unfold K;omega
  have hK : K+1 = r.sqrt := by unfold K;omega
  have sq : (K+1)^2 ≤ r := by rw [hK,pow_two]; exact Nat.le_sqrt.mp le_rfl
  have high : r ≤ 2*K^2 := by
    have g : r < (K+2)^2 := by rw [show K+2 = r.sqrt+1 by omega, pow_two]; exact Nat.lt_succ_sqrt _
    nlinarith
  have u := (Nat.mul_le_mul_left _ (card_le_card (earlier_sub (T:=T) (f:=f) sq))).trans
    (maximal_square (square_of_ends l) ip v s a h hk (show 0 < r*K by positivity))
  have b : 16200*(r*K)+98*K^3 ≤ 32498*K^3 := by
    nlinarith only [Nat.mul_le_mul_right K high]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K^3 by positivity)
  have c := u.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ b)) _)
  linarith only [c]

lemma square_of_subsets (s : supported T A)
    (h : ∀ X ⊆ A, (internalRecords T X).card ≤ X.card^2) : squareBound T := by
  intro X
  have sub : internalRecords T X ⊆ internalRecords T (X ∩ A) := by
    intro t ht
    obtain ⟨e,g,i,j⟩ := mem_filter.mp ht
    obtain ⟨x,y,z⟩ := s t e
    exact mem_filter.mpr ⟨e,mem_inter.mpr ⟨g,x⟩,mem_inter.mpr ⟨i,y⟩,mem_inter.mpr ⟨j,z⟩⟩
  exact ((card_le_card sub).trans (h _ inter_subset_right)).trans
    (Nat.pow_le_pow_left (card_le_card inter_subset_left) 2)

/-- The complementary estimate uses a bounded region for the sites. -/
def thin (T : Finset Triple) (f : Triple → ℤ × ℤ) (n b : ℕ) :=
  T.filter fun t => ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ b*(patch T f (f t) (2*m)).card ≤ m^2

theorem thin_bound (inside : ∀ t ∈ T, f t ∈ GreenWindows.box z r) (n b : ℕ) :
    4*b*(thin T f n b).card ≤ (2*(r+n)+1)^2 := by
  let U := thin T f n b
  have e (t) (ht : t ∈ U) : ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
      b*(patch T f (f t) (2*m)).card ≤ m^2 := (mem_filter.mp ht).2
  choose! ρ hr using e
  let J := fun t => GreenWindows.box (f t) (ρ t)
  rw [← box_card z (r+n),← one_mul (GreenWindows.box z (r+n)).card]
  refine packing U _ ρ J (4*b) 1 ?_ ?_ ?_
  · intro t ht u hu
    exact box_triangle hu (inside t (mem_filter.mp ht).1)
      (by have := (hr t ht).2.1;omega)
  · intro S su t ht top
    have hs : S ⊆ T := su.trans (filter_subset ..)
    have close : (S.filter fun j => ¬ Disjoint (J t) (J j)) ⊆ patch T f (f t) (2*ρ t) := by
      intro j hj
      obtain ⟨js,d⟩ := mem_filter.mp hj
      obtain ⟨p,x,y⟩ := not_disjoint_iff.mp d
      have le := top _ js
      exact mem_filter.mpr ⟨hs js,box_triangle (box_reverse y) x (by omega)⟩
    rw [one_mul,mul_assoc]
    have q := (Nat.mul_le_mul_left b (card_le_card close)).trans (hr _ (su ht)).2.2
    refine (Nat.mul_le_mul_left 4 q).trans ?_
    unfold J
    rw [box_card,show 4*(ρ t)^2 = (2*ρ t)^2 by ring]
    exact Nat.pow_le_pow_left (Nat.le_succ _) 2
  intro t _
  exact ⟨f t,by rw [show J t = GreenWindows.box (f t) (ρ t) from rfl,box_mem]; omega⟩

end GreenMaximal
end
