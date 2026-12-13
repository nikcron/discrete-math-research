import LocalWindows

/-! # Integer rank drawings and a single local witness for Green 69

The discrete coordinates are from section 4.1 of N. Thrubwell,
Collinear triples, cubic curves and visibility Ramsey,
https://hexagonmath.org/pdf/2612.01655v1. The proof of the growth
bound used here is in LocalWindows.

GreenLattice.window_equivalent is an exact equivalence with Green 69.
In every sufficiently large dense diagram with three slope bands,
it suffices to find ONE selected triple lying on an irreducible cubic
with s² labels appearing near that triple, within lattice distance s³.
Here s may be anywhere above a prescribed lower cutoff. The other
labels need not lie on any further selected triple on the cubic.

By GreenLattice.green_of_ordered_patch, a single local dense patch
with monotone links at only one role also suffices. Existence of
such a patch is a separate hypothesis in that theorem.
-/

/- # Distinct supporting lines give distinct dual sites -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}


def site (θ : ℝ) (t : Triple) : P := (meetAt θ t, alt θ (meetAt θ t) t.1)

def residual (θ : ℝ) (a p : P) := p.2 - alt θ p.1 a

lemma through (o : Planar A k L) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    (h : t ∈ L.T) (v : uses a t) : residual θ a (site θ t) = 0 := by
  obtain ⟨x,y,z⟩ := in_row o inj h
  have b : alt θ (meetAt θ t) a = alt θ (meetAt θ t) t.1 := by
    rcases v with rfl|rfl|rfl
    · exact (mem_filter.mp x).2
    · exact (mem_filter.mp y).2
    exact (mem_filter.mp z).2
  exact sub_eq_zero.mpr b.symm

lemma in_support (s : horiz θ c ≠ horiz θ d)
    (x : residual θ c p=0) (y : residual θ d p=0) (z : residual θ e p=0) :
    e ∈ line[ℝ,c,d] := by
  let l := (horiz θ e-horiz θ c)/(horiz θ d-horiz θ c)
  have f : l*(horiz θ d-horiz θ c) = horiz θ e-horiz θ c :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr s.symm)
  unfold residual alt at x y z
  have e2 : e.2 = c.2 + l*(d.2-c.2) := by
    linear_combination x - z + l*(y-x) - p.1*f
  have e1 : e.1 = c.1 + l*(d.1-c.1) := by
    unfold horiz at f
    linear_combination -f - θ*e2
  have eq : e = c + l • (d-c) := by
    exact Prod.ext e1 e2
  rw [eq]
  exact affine_mem ..

lemma site_inj (o : Planar A k L) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    (sep : separateLines L) : Set.InjOn (site θ) (↑L.T : Set Triple) := by
  intro t ht u hu e
  have g : triples A L.T := triples.of_table o Subset.rfl
  obtain ⟨a,b,_,n,_⟩ := g _ hu
  have w : horiz θ u.1 ≠ horiz θ u.2.1 := fun v => n (inj a b v)
  have t1 := through o inj ht (a:=t.1) (.inl rfl)
  have t2 := through o inj ht (a:=t.2.1) (.inr (.inl rfl))
  rw [e] at t1 t2
  apply sep ht hu
  have p := through o inj hu (a:=u.1) (.inl rfl)
  have q := through o inj hu (a:=u.2.1) (.inr (.inl rfl))
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne
    (in_support w p q t1) (in_support w p q t2) (g t ht).2.2.2.1

end GreenLattice
end

/- # Separation by three bands of slopes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}


-- Counting coordinates from N. Thrubwell, Collinear triples, cubic curves
-- and visibility Ramsey, Hexagon 2612.01655v1, section 4.1.
def tally (v : ℝ) : ℤ := if v < 0 then 0 else if v = 0 then 1 else 2

lemma tally_bounds (x : ℝ) : 0 ≤ tally x ∧ tally x ≤ 2 := by
  unfold tally
  split_ifs <;> decide

lemma tally_mono {x y : ℝ} (h : x ≤ y) : tally x ≤ tally y := by
  unfold tally
  split_ifs <;> first | decide | linarith +splitNe

def level (θ : ℝ) (X : Finset P) (p : P) := ∑ a ∈ X, tally (residual θ a p)

def touches (θ : ℝ) (X : Finset P) (p : P) := ∃ a ∈ X, residual θ a p = 0
def before (θ : ℝ) (X Y : Finset P) :=
  ∀ c ∈ X, ∀ d ∈ Y, horiz θ c < horiz θ d

lemma level_mono (h : ∀ a ∈ X, residual θ a p ≤ residual θ a v) :
    level θ X p ≤ level θ X v :=
  sum_le_sum (fun a z => tally_mono (h a z))

lemma level_lt (z : touches θ X p ∨ touches θ X v)
    (h : ∀ a ∈ X, residual θ a p < residual θ a v) : level θ X p < level θ X v := by
  apply sum_lt_sum (fun a w => tally_mono (h a w).le)
  rcases z with ⟨a,u,e⟩|⟨a,u,e⟩
  · have g := h a u
    rw [e] at g
    exact ⟨a,u,by simp [e,tally,not_lt.mpr g.le,g.ne']⟩
  have g := h a u
  rw [e] at g
  exact ⟨a,u,by simp [e,tally,g]⟩

lemma shift_sign (time : p.1 ≤ v.1) (cd : horiz θ c < horiz θ d) :
    residual θ c v - residual θ c p ≤ residual θ d v - residual θ d p := by
  unfold residual alt
  linarith only [mul_nonneg (sub_nonneg.mpr time) (sub_nonneg.mpr cd.le)]

lemma lose_first (time : p.1 ≤ v.1) (ne : p ≠ v) (cd : horiz θ c < horiz θ d)
    (e : residual θ d v ≤ residual θ d p) : residual θ c v < residual θ c p := by
  unfold residual alt at *
  rcases time.eq_or_lt with q|q
  · rw [q] at e ⊢
    have r : p.2 ≠ v.2 := fun w => ne (Prod.ext q w)
    linarith +splitNe
  linarith only [e,mul_pos (sub_pos.mpr q) (sub_pos.mpr cd)]

/-- The factor two assigns half weight to ties with integer arithmetic. -/
def coordinates (θ : ℝ) (X Y B : Finset P) (p : P) : ℤ × ℤ :=
  (level θ X p - level θ B p, -level θ Y p - level θ B p)

lemma ordered_inj (a : before θ X Y) (b : before θ Y B)
    (py : touches θ Y p) (pb : touches θ B p)
    (time : p.1 ≤ v.1) (e : coordinates θ X Y B p = coordinates θ X Y B v) :
    p=v := by
  by_contra ne
  obtain ⟨u,w⟩ := Prod.mk.inj e
  rcases le_or_gt (level θ X v) (level θ X p) with f|f
  · have h : ∃ c ∈ B, residual θ c v ≤ residual θ c p := by
      by_contra! h
      have g := level_lt (.inl pb) h
      omega
    obtain ⟨c,hc,g⟩ := h
    have k := level_lt (v:=p) (p:=v) (.inr py)
      (fun z hz => lose_first time ne (b z hz c hc) g)
    omega
  have h : ∃ c ∈ X, residual θ c p < residual θ c v := by
    by_contra! h
    exact f.not_ge (level_mono h)
  obtain ⟨c,hc,g⟩ := h
  have k := level_lt (v:=v) (.inl py) (fun z hz => by
    linarith only [shift_sign time (a c hc z hz),g])
  omega

end GreenLattice
end

/- # A time coordinate along every participating dual line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}


def tick (θ : ℝ) (c a p : P) :=
  if horiz θ c ≤ horiz θ a then tally (residual θ a p) else 2 - tally (residual θ a p)

def elapsed (θ : ℝ) (c : P) (X : Finset P) (p : P) := ∑ a ∈ X, tick θ c a p

def clock (θ : ℝ) (X Y B : Finset P) (c p : P) :=
  elapsed θ c X p + elapsed θ c Y p + elapsed θ c B p

lemma tick_bounds (θ : ℝ) (c a p : P) :
    0 ≤ tick θ c a p ∧ tick θ c a p ≤ 2 := by
  have b := tally_bounds (residual θ a p)
  unfold tick
  split <;> omega

lemma elapsed_bounds (θ : ℝ) (c : P) (X : Finset P) (p : P) :
    0 ≤ elapsed θ c X p ∧ elapsed θ c X p ≤ 2*(X.card:ℤ) := by
  constructor
  · exact sum_nonneg (fun a _ => (tick_bounds θ c a p).1)
  have w := sum_le_sum (s:=X) (fun a _ => (tick_bounds θ c a p).2)
  simpa only [elapsed,sum_const,nsmul_eq_mul,mul_comm (X.card:ℤ)] using w

lemma clock_bounds (θ : ℝ) (c p : P) (x : X ⊆ A) (y : Y ⊆ A) (b : B ⊆ A) :
    0 ≤ clock θ X Y B c p ∧ clock θ X Y B c p ≤ 6*(A.card:ℤ) := by
  have g := elapsed_bounds θ c X p
  have h := elapsed_bounds θ c Y p
  have j := elapsed_bounds θ c B p
  have s := card_le_card x
  have t := card_le_card y
  have u := card_le_card b
  unfold clock
  omega

lemma tick_step (x : residual θ c p=0) (y : residual θ c v=0) (e : p.1 ≤ v.1)
    (a : P) :
    |tally (residual θ a v) - tally (residual θ a p)| ≤ tick θ c a v - tick θ c a p := by
  rw [abs_le]
  unfold tick
  split
  next h =>
    have u : residual θ a p ≤ residual θ a v := by
      unfold residual alt at *
      linarith only [x,y,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]
    have w := tally_mono u
    omega
  next h =>
    have j := shift_sign e (lt_of_not_ge h)
    have u := tally_mono (show residual θ a v ≤ residual θ a p by linarith only [x,y,j])
    omega

lemma total_step (x : residual θ c p=0) (y : residual θ c v=0) (e : p.1 ≤ v.1)
    (X : Finset P) : |level θ X v - level θ X p| ≤ elapsed θ c X v - elapsed θ c X p := by
  simp only [level,elapsed,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun a _ => tick_step x y e a))

lemma clock_step (x : residual θ c p=0) (y : residual θ c v=0) (e : p.1 ≤ v.1)
    (h : clock θ X Y B c v ≤ clock θ X Y B c p + m) :
    coordinates θ X Y B p ∈ box (coordinates θ X Y B v) m := by
  have i := abs_le.mp (total_step x y e X)
  have j := abs_le.mp (total_step x y e Y)
  have z := abs_le.mp (total_step x y e B)
  unfold clock at h
  simp only [box_mem,coordinates]
  omega

end GreenLattice
end

/- # The integer location and its path and density bounds -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}


def crosses_band (T : Finset Triple) (X : Finset P) :=
  ∀ t ∈ T, ∃ a ∈ X, uses a t

structure Bands (A : Finset P) (T : Finset Triple) (θ : ℝ) (X Y B : Finset P) : Prop where
  view : Set.InjOn (horiz θ) (↑A : Set P)
  first : X ⊆ A
  second : Y ⊆ A
  third : B ⊆ A
  lo : before θ X Y
  hi : before θ Y B
  meetX : crosses_band T X
  meetY : crosses_band T Y
  meetB : crosses_band T B

def place (θ : ℝ) (X Y B : Finset P) (t : Triple) :=
  coordinates θ X Y B (site θ t)

lemma site_touches (o : Planar A k L) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    (sub : T ⊆ L.T) (c : crosses_band T X) (h : t ∈ T) : touches θ X (site θ t) := by
  obtain ⟨a,b,v⟩ := c t h
  exact ⟨a,b,through o inj (sub h) v⟩

theorem Bands.injective (h : Bands A T θ X Y B) (o : Planar A k L)
    (sep : separateLines L) (sub : T ⊆ L.T) :
    Set.InjOn (place θ X Y B) (↑T : Set Triple) := by
  intro t ht u hu e
  apply site_inj o h.view sep (sub ht) (sub hu)
  rcases le_total (site θ t).1 (site θ u).1 with a|a
  · exact ordered_inj h.lo h.hi (site_touches o h.view sub h.meetY ht)
      (site_touches o h.view sub h.meetB ht) a e
  exact (ordered_inj h.lo h.hi (site_touches o h.view sub h.meetY hu)
    (site_touches o h.view sub h.meetB hu) a e.symm).symm

theorem Bands.paths (h : Bands A T θ X Y B) (o : Planar A k L)
    (sub : T ⊆ L.T) : visits T (place θ X Y B) (6*A.card) := by
  let c (a : P) (t : Triple) := (clock θ X Y B a (site θ t)).toNat
  have b (a : P) (t : Triple) := clock_bounds θ a (site θ t) h.first h.second h.third
  refine ⟨c,fun a t _ _ => ?_,?_⟩
  · have := b a t
    unfold c
    omega
  intro a t ht ta u hu ua m e g
  have z := through o h.view (sub ht) ta
  have w := through o h.view (sub hu) ua
  have i := b a t
  have j := b a u
  unfold c at e g
  rcases le_total (site θ t).1 (site θ u).1 with q|q
  · exact clock_step z w q (by omega)
  exact box_reverse (clock_step w z q (by omega))

lemma level_bounds (x : X ⊆ A) (θ : ℝ) (p : P) :
    0 ≤ level θ X p ∧ level θ X p ≤ 2*(A.card:ℤ) := by
  constructor
  · exact sum_nonneg (fun _ _ => (tally_bounds _).1)
  apply (sum_le_sum (s:=X) (fun a _ => (tally_bounds (residual θ a p)).2)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card x) (by decide)

theorem Bands.bound (h : Bands A T θ X Y B) (t : Triple) :
    place θ X Y B t ∈ box (0,0) (4*A.card) := by
  have i := level_bounds h.first θ (site θ t)
  have j := level_bounds h.second θ (site θ t)
  have b := level_bounds h.third θ (site θ t)
  simp only [box_mem,place,coordinates]
  omega

end GreenLattice
end

/- # Discarding triples with two labels in one band -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}
open GreenPrivate (members classes classes_le)
open GreenNear (number number_inj number_lt number_le)
variable {g : P → ℕ} {i j₁ j₂ : ℕ}


def separated (T : Finset Triple) (g : P → ℕ) :=
  T.filter fun t => g t.1 ≠ g t.2.1 ∧ g t.1 ≠ g t.2.2 ∧ g t.2.1 ≠ g t.2.2

lemma count_eq (b : ∀ i, (members A g i).card ≤ m)
    (pair : Triple → P × P) (h : Set.InjOn pair (↑T : Set Triple))
    (s : ∀ t ∈ T, (pair t).1 ∈ A ∧ (pair t).2 ∈ A) :
    (T.filter fun t => g (pair t).1=g (pair t).2).card ≤ A.card*m := by
  apply le_trans _ (classes_le b)
  apply card_le_card_of_injOn pair
  · intro t ht
    obtain ⟨a,v⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_product.mpr (s t a),v⟩
  exact fun _ a _ w z => h (mem_filter.mp a).1 (mem_filter.mp w).1 z

lemma distinct_bins (s : supported T A) (sub : T ⊆ L.T)
    (b : ∀ i, (members A g i).card ≤ m) :
    T.card ≤ (separated T g).card+3*A.card*m := by
  let U := T.filter fun t => g t.1=g t.2.1
  let V := T.filter fun t => g t.1=g t.2.2
  let W := T.filter fun t => g t.2.1=g t.2.2
  have cov : T ⊆ ((separated T g ∪ U) ∪ V) ∪ W := by
    intro t ht
    simp only [U,V,W,separated,mem_union,mem_filter,ht,true_and,ne_eq]
    tauto
  have u : U.card ≤ A.card*m := by
    apply count_eq b (fun t => (t.1,t.2.1)) _
      (fun t h => ⟨(s _ h).1,(s _ h).2.1⟩)
    rintro ⟨x,y,z⟩ a ⟨v,w,p⟩ c e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Prod.ext rfl (Prod.ext rfl (L.xy _ _ _ _ (sub a) (sub c)))
  have v : V.card ≤ A.card*m := count_eq b tipsOf (tips_inj sub)
    (fun t h => ⟨(s _ h).1,(s _ h).2.2⟩)
  have w : W.card ≤ A.card*m := by
    apply count_eq b (fun t => (t.2.1,t.2.2)) _
      (fun t h => (s _ h).2)
    rintro ⟨x,y,z⟩ a ⟨v,w,p⟩ c e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Prod.ext (L.yz _ _ _ _ (sub a) (sub c)) rfl
  have t := (card_le_card cov).trans (card_union_le ..)
  have e := card_union_le (separated T g ∪ U) V
  have f := card_union_le (separated T g) U
  rw [mul_assoc]
  omega

lemma many_bins
    (s : supported T A) (sub : T ⊆ L.T) (den : A.card^2 ≤ C*T.card)
    (b : ∀ i, (members A g i).card ≤ A.card/(6*C)) :
    A.card^2 ≤ 2*C*(separated T g).card := by
  have u := Nat.mul_le_mul_left (2*C) (distinct_bins s sub b)
  have w := Nat.mul_le_mul_left A.card (Nat.mul_div_le A.card (6*C))
  nlinarith only [den,u,w]

end GreenLattice
end

/- # Selecting three separated bands with many records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}
open GreenPrivate (members classes classes_le)
open GreenNear (number number_inj number_lt number_le)
variable {g : P → ℕ} {i j₁ j₂ : ℕ}


def bandIndex (A : Finset P) (θ : ℝ) (m : ℕ) :=
  GreenWindows.slice (number A (horiz θ)) m

lemma band_size (h : Set.InjOn (horiz θ) (↑A : Set P)) (p : 0 < m) (i : ℕ) :
    (members A (bandIndex A θ m) i).card ≤ m :=
  rank_slice ⟨number_inj h,fun _ e => (number_lt _ e).le⟩ p i

lemma band_order (A : Finset P) (θ : ℝ) (m : ℕ) (u : i < j₁) :
    before θ (members A (bandIndex A θ m) i) (members A (bandIndex A θ m) j₁) := by
  intro c hc d hd
  have b := (mem_filter.mp hc).2
  have e := (mem_filter.mp hd).2
  by_contra! h
  have z : bandIndex A θ m d ≤ bandIndex A θ m c := Nat.div_le_div_right (number_le A h)
  omega

lemma sorted_bands (h : Set.InjOn (horiz θ) (↑A : Set P)) (m : ℕ)
    (u : i ≠ j₁) (v : i ≠ j₂) (w : j₁ ≠ j₂)
    (a : crosses_band T (members A (bandIndex A θ m) i))
    (b : crosses_band T (members A (bandIndex A θ m) j₁))
    (c : crosses_band T (members A (bandIndex A θ m) j₂)) :
    ∃ X Y B, Bands A T θ X Y B := by
  let R := members A (bandIndex A θ m)
  have pick (i j k : ℕ) (l : i < j) (r : j < k)
      (x : crosses_band T (R i)) (y : crosses_band T (R j)) (b : crosses_band T (R k)) :
      ∃ X Y B, Bands A T θ X Y B :=
    ⟨R i,R j,R k,h,filter_subset ..,filter_subset ..,filter_subset ..,
      band_order A θ m l,band_order A θ m r,x,y,b⟩
  rcases lt_or_gt_of_ne u with d|d
  · rcases lt_or_gt_of_ne w with e|e
    · exact pick _ _ _ d e a b c
    rcases lt_or_gt_of_ne v with f|f
    · exact pick _ _ _ f e a c b
    exact pick _ _ _ f d c a b
  rcases lt_or_gt_of_ne v with e|e
  · exact pick _ _ _ d e b a c
  rcases lt_or_gt_of_ne w with f|f
  · exact pick _ _ _ f e b c a
  exact pick _ _ _ f d c b a

def name (g : P → ℕ) (t : Triple) := (g t.1,g t.2.1,g t.2.2)

lemma one_fiber (h : Set.InjOn (horiz θ) (↑A : Set P)) (s : supported T A)
    (m : ℕ) (ht : t ∈ separated T (bandIndex A θ m)) :
    let b := bandIndex A θ m
    ∃ X Y B, Bands A (part (separated T b) (name b) (name b t)) θ X Y B := by
  obtain ⟨_,u,v,w⟩ := mem_filter.mp ht
  apply sorted_bands h m u v w
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    exact ⟨j.1,mem_filter.mpr ⟨(s _ (mem_filter.mp p).1).1,(Prod.mk.inj e).1⟩,.inl rfl⟩
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    exact ⟨j.2.1,mem_filter.mpr ⟨(s _ (mem_filter.mp p).1).2.1,
      (Prod.mk.inj (Prod.mk.inj e).2).1⟩,.inr (.inl rfl)⟩
  intro j hj
  obtain ⟨p,e⟩ := mem_filter.mp hj
  exact ⟨j.2.2,mem_filter.mpr ⟨(s _ (mem_filter.mp p).1).2.2,
    (Prod.mk.inj (Prod.mk.inj e).2).2⟩,.inr (.inr rfl)⟩

end GreenLattice
end

/- # A positive proportion in three ordered bands -/

-- The lattice drawing used in this part is based on section 4.1 of
-- N. Thrubwell, Collinear triples, cubic curves and visibility Ramsey,
-- Hexagon 2612.01655v1. The erasure argument uses LocalWindows.
noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}
open GreenPrivate (members classes classes_le)
open GreenNear (number number_inj number_lt number_le)
variable {g : P → ℕ} {i j₁ j₂ : ℕ}


lemma image_bound (s : supported T A) (g : P → ℕ) :
    (T.image (name g)).card ≤ (A.image g).card^3 := by
  let S := A.image g
  have v : T.image (name g) ⊆ S ×ˢ (S ×ˢ S) := by
    intro w hw
    obtain ⟨t,h,rfl⟩ := mem_image.mp hw
    obtain ⟨x,y,z⟩ := s t h
    exact mem_product.mpr ⟨mem_image_of_mem _ x,
      mem_product.mpr ⟨mem_image_of_mem _ y,mem_image_of_mem _ z⟩⟩
  apply (card_le_card v).trans
  rw [card_product,card_product]
  unfold S
  exact le_of_eq (by ring)

lemma few_bands (h : Set.InjOn (horiz θ) (↑A : Set P)) (p : 0 < C) (a : 6*C ≤ A.card) :
    (A.image (bandIndex A θ (A.card/(6*C)))).card ≤ 24*C := by
  let m := A.card/(6*C)
  have cp : 0 < 6*C := by positivity
  have mp : 0 < m := Nat.div_pos a cp
  have z : A.card < (m+1)*(6*C) := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  have y : A.card ≤ (2*m)*(6*C) :=
    z.le.trans (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ mp
  apply (rank_bins (R:=number A (horiz θ))
    ⟨number_inj h,fun _ e => (number_lt _ e).le⟩ (Nat.div_le_self ..)).trans
  exact (Nat.mul_le_mul_left 2 y).trans (le_of_eq (by ring))

def density_cost (C : ℕ) := 2*C*(24*C)^3

/-- At every prescribed generic view there is a dense subsystem for
which the three point labels are in strictly ordered bands. -/
theorem choose_bands (h : Set.InjOn (horiz θ) (↑A : Set P)) (p : 0 < C)
    (a : 6*C ≤ A.card) (s : supported T A) (sub : T ⊆ L.T)
    (den : A.card^2 ≤ C*T.card) :
    ∃ U ⊆ T, A.card^2 ≤ density_cost C*U.card ∧ ∃ X Y B, Bands A U θ X Y B := by
  let m := A.card/(6*C)
  let g := bandIndex A θ m
  let G := separated T g
  have sm : G ⊆ T := filter_subset ..
  have cp : 0 < 6*C := by positivity
  have w : A.card^2 ≤ 2*C*G.card := many_bins s sub den (band_size h (Nat.div_pos a cp))
  have gp : 0 < G.card := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (pow_pos (cp.trans_le a) 2) w)
  have ge : (G.image (name g)).Nonempty := (card_pos.mp gp).image _
  obtain ⟨i,u,v⟩ := (G.image (name g)).exists_max_image (fun b => (part G (name g) b).card) ge
  have z := part_le (S:=G) (f:=name g) (fun _ x => mem_image_of_mem _ x) v
  obtain ⟨t,ht,rfl⟩ := mem_image.mp u
  have size := (image_bound (T:=G) (A:=A) (fun _ b => s _ (sm b)) g).trans
    (Nat.pow_le_pow_left (few_bands h p a) 3)
  refine ⟨part G (name g) (name g t),(filter_subset ..).trans sm,?_,one_fiber h s m ht⟩
  unfold density_cost
  rw [mul_assoc]
  exact w.trans (Nat.mul_le_mul_left _ (z.trans (Nat.mul_le_mul_right _ size)))

theorem lattice_part (p : 0 < C) (a : 6*C ≤ A.card)
    (o : Planar A k L) (sep : separateLines L) (sub : T ⊆ L.T)
    (den : A.card^2 ≤ C*T.card) :
    ∃ U ⊆ T, A.card^2 ≤ density_cost C*U.card ∧ ∃ θ X Y B, Bands A U θ X Y B ∧
      Set.InjOn (place θ X Y B) (↑U : Set Triple) ∧
      visits U (place θ X Y B) (6*A.card) ∧
      ∀ t, place θ X Y B t ∈ box (0,0) (4*A.card) := by
  obtain ⟨θ,h⟩ := general_view A
  obtain ⟨U,u,d,X,Y,B,g⟩ := choose_bands h p a (triples.of_table o sub).support sub den
  exact ⟨U,u,d,θ,X,Y,B,g,g.injective o sep (u.trans sub),g.paths o (u.trans sub),g.bound⟩

end GreenLattice
end

/- # Erasing every record with a sufficiently large local cubic witness -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}
variable {f : Triple → ℤ × ℤ} {z : ℤ × ℤ}


/-- For every triple, check all scales at once. The threshold may
depend on the inverse density and the total path budget. -/
def clear (T : Finset Triple) (f : Triple → ℤ × ℤ) (r : ℕ) :=
  ∀ t ∈ T, ∀ b ≥ r, ¬ localCubic (marksOf (patch T f (f t) (b^3))) (b^2) t

def minScale (C D : ℕ) := 144 + 4*C*127008*(D+1)

lemma minScale_pos (C D : ℕ) : 0 < minScale C D := by unfold minScale;omega

lemma clear_sub (h : clear T f r) (s : U ⊆ T) : clear U f r := by
  intro t ht b g v
  apply h _ (s ht) _ g
  exact GreenGrowth.Layout.monotone_cubic
    (marks_mono (filter_subset_filter _ s)) v

lemma erase_clear (T : Finset Triple) (f : Triple → ℤ × ℤ) (r : ℕ) :
    clear (T \ visible T f r) f r := by
  intro t ht b g u
  obtain ⟨p,h⟩ := mem_sdiff.mp ht
  have v := GreenGrowth.Layout.monotone_cubic
    (marks_mono (filter_subset_filter _ (show T \ visible T f r ⊆ T from sdiff_subset))) u
  exact h (mem_filter.mpr ⟨p,.inr ⟨b,g,v⟩⟩)

theorem erase_or_capture (l : T ⊆ L.T) (p : Set.InjOn f (↑T : Set Triple))
    (v : visits T f (D*n)) (s : supported T A) (a : A.card ≤ n)
    (np : 0 < n) (den : n^2 ≤ C*T.card) :
    richCopy T n (4*(8*C)^2) ∨
    ∃ G ⊆ T, n^2 ≤ 2*C*G.card ∧ clear G f (minScale C D) := by
  let r := minScale C D
  let U := visible T f r
  let G := T \ U
  by_cases z : n^2 ≤ 2*C*G.card
  · exact .inr ⟨G,sdiff_subset,z,erase_clear T f r⟩
  apply Or.inl
  apply limit_capture T np
  intro q h
  have rp : 0 < r := minScale_pos _ _
  have g : 144 ≤ r := by unfold r minScale;omega
  have t := maximal l p v s a h g
  have m : T.card ≤ G.card+U.card := by
    have d : T ⊆ G ∪ U := by
      intro i hi
      by_cases e : i ∈ U
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩)
    exact (card_le_card d).trans (card_union_le ..)
  have size : n^2 ≤ 2*C*U.card := by
    have h := den.trans (Nat.mul_le_mul_left C m)
    rw [mul_add] at h
    rw [mul_assoc] at z ⊢
    omega
  have u := Nat.mul_le_mul_left r size
  have e := Nat.mul_le_mul_left (4*C) t
  have w := Nat.mul_le_mul_right (n^2) (show 4*C*127008*(D+1) ≤ r by unfold r minScale;omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos rp np)
  unfold U at u
  nlinarith only [u,e,w]

end GreenLattice
end

/- # A dense square with few labels at any prescribed radius -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}
variable {f : Triple → ℤ × ℤ} {z : ℤ × ℤ}


lemma boxed_sum (h : ∀ t ∈ T, f t ∈ box (0,0) (4*n)) (mn : m ≤ n) :
    (∑ z ∈ box (0,0) (5*n), (patch T f z m).card) = T.card*(2*m+1)^2 := by
  let Z := box (0,0) (5*n)
  have e (t) (ht : t ∈ T) :
      Z.filter (fun z => t ∈ patch T f z m) = box (f t) m := by
    ext z
    constructor
    · exact fun hz => box_reverse (mem_filter.mp (mem_filter.mp hz).2).2
    exact fun hz => mem_filter.mpr ⟨box_triangle hz (h _ ht) (by omega),
      mem_filter.mpr ⟨ht,box_reverse hz⟩⟩
  rw [swap_membership T Z (fun z => patch T f z m) (fun _ _ => filter_subset ..)]
  calc
    _ = ∑ _t ∈ T, (2*m+1)^2 := sum_congr rfl fun t ht => by rw [e t ht,box_card]
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma pick_score (h : ∀ t ∈ T, f t ∈ box (0,0) (4*n)) (mn : m ≤ n)
    (mp : 0 < m) (den : n^2 ≤ C*T.card) (v : visits T f (6*n)) (s : supported T A)
    (a : A.card ≤ n) :
    ∃ z, m^2 + m*(marksOf (patch T f z (2*m))).card ≤ 116*C*(patch T f z m).card := by
  let Z := box (0,0) (5*n)
  have ne : Z.Nonempty := ⟨(0,0),box_mem.mpr (by omega)⟩
  have b : Z.card ≤ 121*n^2 := by
    unfold Z
    rw [box_card,show 121*n^2=(11*n)^2 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  have g := sum_width v s a mp mn Z
  have r : (∑ z ∈ Z, (m^2 + m*(marksOf (patch T f z (2*m))).card)) ≤
      ∑ z ∈ Z, 116*C*(patch T f z m).card := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum,boxed_sum h mn]
    calc
      _ ≤ 121*n^2*m^2 + m*(49*(6+1)*n^2*m) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul_left _ g)
      _ = 116*n^2*(2*m)^2 := by ring
      _ ≤ 116*(C*T.card)*(2*m+1)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ den) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  by_contra! no
  exact r.not_gt (sum_lt_sum_of_nonempty ne (fun z _ => no z))

def patchCost (C : ℕ) := 9*(116*C)

theorem pick_patch (p : Set.InjOn f (↑T : Set Triple))
    (h : ∀ t ∈ T, f t ∈ box (0,0) (4*n)) (mn : m ≤ n)
    (mp : 0 < m) (den : n^2 ≤ C*T.card) (v : visits T f (6*n)) (s : supported T A)
    (a : A.card ≤ n) :
    ∃ z, m^2 ≤ patchCost C*(patch T f z m).card ∧
      (marksOf (patch T f z m)).card ≤ patchCost C*m := by
  obtain ⟨z,u⟩ := pick_score h mn mp den v s a
  have e : 116*C ≤ patchCost C := by unfold patchCost;omega
  refine ⟨z,(Nat.le_add_right ..).trans (u.trans (Nat.mul_le_mul_right _ e)),?_⟩
  have i : patch T f z m ⊆ patch T f z (2*m) := by
    intro t ht
    obtain ⟨x,y⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨x,box_widen y (by omega)⟩
  apply (card_le_card (marks_mono i)).trans
  apply Nat.le_of_mul_le_mul_left _ mp
  apply ((Nat.le_add_left ..).trans u).trans
  apply (Nat.mul_le_mul_left _ (patch_card p _ _)).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2*m+1 ≤ 3*m by omega) 2)).trans
  exact le_of_eq (by unfold patchCost;ring)

end GreenLattice
end

/- # Uniform exclusion in all windows of a surviving subtable -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}
variable {f : Triple → ℤ × ℤ} {z : ℤ × ℤ}


def radius (K r : ℕ) := (16*K)*(16*K+r)^2

lemma clear_no_hits (l : T ⊆ L.T) (h : clear T f r) (kp : 0 < K)
    (w : radius K r ≤ m) (z : ℤ × ℤ) : ¬ richCopy (patch T f z m) m K := by
  rintro ⟨F,u,g⟩
  have mp : 0 < m := lt_of_lt_of_le (by unfold radius;positivity) w
  have p := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos mp 2) g)
  obtain ⟨t,ht⟩ := card_pos.mp p
  obtain ⟨b,br,lo,hi⟩ := usable (16*K) r (by positivity) m w
  have le : K*((2*b)^2)^2 ≤ m^2 := by
    exact (le_of_eq (by ring : K*((2*b)^2)^2=(16*K)*(b^2)^2)).trans lo
  let U := patch T f z m
  have y := full_trace (U:=U) ((show U ⊆ T from filter_subset ..).trans l)
    (support_self U) F
  have w' := Nat.le_of_mul_le_mul_left ((le.trans g).trans (Nat.mul_le_mul_left _ y)) kp
  have sz := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp w'
  obtain ⟨x,c⟩ := mem_filter.mp ht
  obtain ⟨a,d⟩ := mem_filter.mp x
  have s : U ⊆ patch T f (f t) ((2*b)^3) :=
    patch_sub Subset.rfl (box_reverse d) (by rw [mul_pow];omega)
  apply h t a (2*b) (by omega)
  exact GreenGrowth.Layout.monotone_cubic (marks_mono s) ⟨F,u,c,sz⟩

/-- After erasure, a single ordered subsystem at a single sufficiently
large radius anywhere in the diagram is impossible. -/
theorem clear_no_order (k C r : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ M : ℕ, ∀ {A : Finset P} {T : Finset Triple} {L : Latin} {f : Triple → ℤ × ℤ}
      {m : ℕ}, M ≤ m → Green69.AtMostOnLine k A → triples A T → T ⊆ L.T →
      clear T f r → ∀ z, ¬ link_patch (patch T f z m) m C := by
  obtain ⟨K,N,z,h⟩ := link_patches k C hk hc
  refine ⟨N+radius K r,?_⟩
  intro A T L f m big cap d sub c p w
  exact clear_no_hits sub c z (show radius K r ≤ m by omega) p
    (h (by omega) cap (d.sub (filter_subset ..)) ((filter_subset ..).trans sub) w)

lemma clear_uniform (g : type_of% @Green69.green_69) (k C r : ℕ) (hk : 0 < k)
    (hc : 0 < C) :
    ∃ M : ℕ, ∀ {A : Finset P} {T : Finset Triple} {L : Latin} {f : Triple → ℤ × ℤ}
      {m : ℕ}, M ≤ m → Green69.AtMostOnLine k A → triples A T → T ⊆ L.T →
      clear T f r → ∀ z, m^2 ≤ C*(patch T f z m).card →
        C*m < (marksOf (patch T f z m)).card := by
  obtain ⟨K,N,z,h⟩ := full_from_green g k (C^2*C) hk
  refine ⟨C*N+radius (C*K) r,?_⟩
  intro A T L f m big cap d sub c p den
  by_contra! w
  let U := patch T f p m
  let W := marksOf U
  have s : U ⊆ T := filter_subset ..
  have a : m^2 ≤ C*W.card^2 :=
    den.trans (Nat.mul_le_mul_left _ (GreenSweep.sup_count (s.trans sub) (support_self U)))
  have b : m ≤ C*W.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact a.trans (Nat.mul_le_mul_right _ (by nlinarith))
  have nw : N ≤ W.card :=
    Nat.le_of_mul_le_mul_left ((show C*N ≤ m by omega).trans b) hc
  have dw : W.card^2 ≤ C^2*C*U.card := calc
    _ ≤ (C*m)^2 := Nat.pow_le_pow_left w _
    _ ≤ _ := by rw [mul_pow,mul_assoc];exact Nat.mul_le_mul_left _ den
  have cw : Green69.AtMostOnLine k W :=
    fun X t => cap X (t.trans (marks_le (d.sub s).support))
  obtain ⟨F,ir,u⟩ := h nw cw (on_support (d.sub s)) dw
  apply clear_no_hits sub c (show 0 < C*K by positivity) (show radius (C*K) r ≤ m by omega) p
  exact ⟨F,ir,a.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ u)⟩

end GreenLattice
end

/- # An equivalent obstruction at every fixed lower cutoff -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}
variable {f : Triple → ℤ × ℤ} {z : ℤ × ℤ}


lemma Bands.restrict (h : Bands A T θ X Y B) (s : U ⊆ T) : Bands A U θ X Y B :=
  ⟨h.view,h.first,h.second,h.third,h.lo,h.hi,fun t a => h.meetX t (s a),
    fun t a => h.meetY t (s a),fun t a => h.meetB t (s a)⟩

/-- All sufficiently large dense ranked diagrams have a single
witness above any prescribed cutoff. -/
def windowCase : Prop :=
  ∀ k C r : ℕ, 0 < k → 0 < C → ∃ N : ℕ, ∀ {A : Finset P} {L : Latin}
    {T : Finset Triple} {θ : ℝ} {X Y B : Finset P},
    N ≤ A.card → Planar A k L → separateLines L → T ⊆ L.T → A.card^2 ≤ C*T.card →
    Bands A T θ X Y B → ¬ clear T (place θ X Y B) r

theorem window_of_green (g : type_of% @Green69.green_69) : windowCase := by
  intro k C r hk hc
  obtain ⟨M,h⟩ := clear_uniform g k (patchCost C) r hk (by unfold patchCost;positivity)
  refine ⟨M+1,?_⟩
  intro A L T θ X Y B big o sep sub den d c
  have t := triples.of_table o sub
  obtain ⟨z,u,v⟩ := pick_patch (d.injective o sep sub) (fun t _ => d.bound t)
    big (Nat.succ_pos M) den (d.paths o sub) t.support le_rfl
  exact v.not_gt (h (Nat.le_succ M) o.cap t sub c z u)

lemma dense_capture (g : windowCase) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Planar A k L → separateLines L → A.card^2 ≤ C*L.T.card →
      richCopy L.T A.card K := by
  let D := density_cost C
  have dp : 0 < D := by unfold D density_cost;positivity
  obtain ⟨N,v⟩ := g k (2*D) (minScale D 6) hk (by positivity)
  refine ⟨4*(8*D)^2,N+6*C,by positivity,?_⟩
  intro A L big o sep den
  obtain ⟨U,s,d,θ,X,Y,B,e,p,w,_⟩ := lattice_part hc (by omega) o sep Subset.rfl den
  have t := triples.of_table o s
  rcases erase_or_capture s p w t.support le_rfl (by omega) d with yes|⟨G,u,y,c⟩
  · obtain ⟨F,z,h⟩ := yes
    exact ⟨F,z,h.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ s)))⟩
  exact False.elim (v (by omega) o sep (u.trans s) y (e.restrict u) c)

theorem green_of_window (g : windowCase) : type_of% @Green69.green_69 := by
  apply crossing_equivalent.mp
  intro k C hk hc
  obtain ⟨K,N,z,h⟩ := dense_capture g k C hk hc
  let D := N+K+curveBound k 3+1
  refine ⟨D,?_⟩
  intro A L o sep d _ _
  by_cases a : N ≤ A.card
  · obtain ⟨F,ir,w⟩ := h a o sep d
    let W := zerosIn A F
    have sz : A.card^2 ≤ K*W.card^2 :=
      w.trans (Nat.mul_le_mul_left _ (full_trace (L:=L) Subset.rfl
        (triples.of_table o Subset.rfl).support F))
    have l : A.card ≤ K*W.card := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [mul_pow]
      exact sz.trans (Nat.mul_le_mul_right _ (by nlinarith))
    have t : W ⊆ A := filter_subset ..
    have bc := curve_partitions (capped_of_green o.cap) t ir.1.ne_zero ir.2.le
      (fun _ x => (mem_filter.mp x).2)
    exact ⟨W,t,l.trans (Nat.mul_le_mul_right _ (by unfold D;omega)),
      bc.mono Subset.rfl (by unfold D;omega)⟩
  exact ⟨A,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    bounded_small _ (by unfold D;omega)⟩

theorem window_equivalent : windowCase ↔ (type_of% @Green69.green_69) :=
  ⟨green_of_window,window_of_green⟩

end GreenLattice
end

/- # A single ordered patch suffices, with no frequency assumption -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenGrowth GreenBlocks GreenFreeze GreenRect GreenRecords GreenChanges
variable {A W X : Finset P} {T U G : Finset Triple} {L : Latin}
    {k C K D H n b m r s l q : ℕ} {a : P} {t u : Triple} {F : Curve}
open GreenSweep (horiz alt meetAt in_row general_view)
open OrchardRoots.Energy (lineOf)
open GreenWindows
variable {Y B : Finset P} {θ : ℝ} {w p j v c d e : P}


/-- It is enough to find a single dense ordered subsystem in a single
square, at an arbitrarily large scale. The inverse density H must be
fixed before the lower cutoff M for the scale is specified. -/
def patchOrder : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ H : ℕ, 0 < H ∧ ∀ M : ℕ, ∃ N : ℕ,
    ∀ {A : Finset P} {L : Latin} {T : Finset Triple} {θ : ℝ} {X Y B : Finset P},
      N ≤ A.card → Planar A k L → separateLines L → T ⊆ L.T → A.card^2 ≤ C*T.card →
      Bands A T θ X Y B →
      ∃ m ≥ M, ∃ z, link_patch (patch T (place θ X Y B) z m) m H

theorem green_of_ordered_patch (p : patchOrder) : type_of% @Green69.green_69 := by
  apply green_of_window
  intro k C r hk hc
  obtain ⟨H,hp,w⟩ := p k C hk hc
  obtain ⟨M,avoid⟩ := clear_no_order k H r hk hp
  obtain ⟨N,v⟩ := w M
  refine ⟨N,?_⟩
  intro A L T θ X Y B big o sep sub den d c
  obtain ⟨m,a,z,u⟩ := v big o sep sub den d
  exact avoid a o.cap (triples.of_table o sub) sub c z u

end GreenLattice
end
