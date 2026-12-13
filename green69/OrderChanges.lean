import HighDensity

/-! # Rank motion and comparison changes in dense collinear tables

Assign distinct integer times to the participating pivots. Give the
participating endpoints ranks of bounded multiplicity at each time.
Assume the two ends of each record have equal ranks at their pivot
time. If the total rank variation over all marks and times is O(n^2),
one true cubic carries a positive fraction of the full chosen records.
It suffices that the strict comparisons of real labels change O(n^2)
times in total. Individual pairs can change arbitrarily often.

See GreenOrders.Tracks, Displays, tracks_capture and order_capture.
The proof groups the times into short blocks then applies the earlier
GreenRect four-cycle and GreenRecords factor results.
-/

/- # Four-cycles from one group of pivots with nearby endpoint ranks -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}

/-- Ranks for the two active ends. Values at other marks are ignored. -/
def limited (E : Finset P) (f : P → ℕ) (n J : ℕ) :=
  (∀ p ∈ E, f p ≤ n) ∧ ∀ i, (part E f i).card ≤ J

def near (E B : Finset P) (f : P → ℕ) (m q : ℕ) (t : Triple) :=
  t.1 ∈ E ∧ t.2.1 ∈ B ∧ t.2.2 ∈ E ∧
  f t.1 ≤ f t.2.2+q*m+q*m ∧ f t.2.2 ≤ f t.1+q*m+q*m

def sectionOf (f : P → ℕ) (m : ℕ) (t : Triple) := min (f t.1) (f t.2.2) / m

def bins (n m : ℕ) := range (n/m+1)

lemma bins_count (l : m ≤ n) : m*(bins n m).card ≤ 2*n := by
  rw [bins,card_range,mul_add,mul_one]
  have z := Nat.mul_div_le n m
  omega

lemma limited.index (l : limited E f n J) (p : near E B f m q t) :
    sectionOf f m t ∈ bins n m :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((min_le_left ..).trans (l.1 _ p.1))))

def spanSize (J q : ℕ) := 1+(2*q+1)*J

lemma cover_bin (s : B.card ≤ m) (l : limited E f n J) (mp : 0 < m)
    (a : ∀ t ∈ T, near E B f m q t) (i : ℕ) :
    ∃ V : Finset P, V.card ≤ spanSize J q*m ∧ supported (part T (sectionOf f m) i) V := by
  let I := Ico (i*m) (i*m+(2*q+1)*m)
  let V := E.filter fun p => f p ∈ I
  have v : V.card ≤ I.card*J := by
    apply part_le (f:=f) (fun _ z => (mem_filter.mp z).2)
    intro w _
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (l.2 w)
  refine ⟨B ∪ V,?_,?_⟩
  · have e : I.card=(2*q+1)*m := by simp [I]
    apply ((card_union_le ..).trans (Nat.add_le_add s v)).trans
    rw [e,spanSize]
    exact le_of_eq (by ring)
  intro w r
  obtain ⟨h,z⟩ := mem_filter.mp r
  obtain ⟨p,b,c,g,u⟩ := a w h
  subst i
  refine ⟨mem_union_right _ (mem_filter.mpr ⟨p,GreenFreeze.inside mp g⟩),mem_union_left _ b,
    mem_union_right _ (mem_filter.mpr ⟨c,?_⟩)⟩
  unfold I sectionOf
  rw [min_comm]
  exact GreenFreeze.inside mp u

def bill (D J q : ℕ) := 8*D^4*(spanSize J q)^4

lemma bill_pos (dp : 0<D) (J q : ℕ) : 0<bill D J q := by unfold bill spanSize;positivity

theorem rectangles_in_bins (sub : T ⊆ L.T) (s : B.card ≤ m) (l : limited E f n J)
    (mp : 0 < m) (ml : m ≤ n) (a : ∀ t ∈ T, near E B f m q t) (den : m*n ≤ D*T.card) :
    n*m^3 ≤ bill D J q*(rectangles T).card :=
  by_windows sub (sectionOf f m) (fun _ h => l.index (a _ h))
    (bins_count ml) (fun i _ => cover_bin s l mp a i) den mp (mp.trans_le ml)

end GreenOrders
end

/- # The total variation of the endpoint ranks pays for large moves -/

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

def shift (r : ℕ → P → ℕ) (x : P) (i : ℕ) :=
  Nat.dist (r i x) (r (i+1) x)

def effort (E : Finset P) (r : ℕ → P → ℕ) (n : ℕ) :=
  ∑ x ∈ E, ∑ i ∈ range n, shift r x i

def walk (r : ℕ → P → ℕ) (x : P) (m j : ℕ) :=
  ∑ u ∈ range m, shift r x (j*m+u)

lemma walk_cost (r : ℕ → P → ℕ) (x : P) (m l : ℕ) :
    (∑ j ∈ range l, walk r x m j)=∑ i ∈ range (l*m), shift r x i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]
    rfl

lemma walk_bound (r : ℕ → P → ℕ) (x : P) (l : i < m) (j : ℕ) :
    Nat.dist (r (j*m) x) (r (j*m+i) x) ≤ walk r x m j := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono l.le)
    (fun _ _ _ => Nat.zero_le _))
  clear l
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,shift,Nat.add_succ,← Nat.succ_eq_add_one]
    unfold Nat.dist at ih ⊢
    omega

lemma trip_bound (r : ℕ → P → ℕ) (x : P) (mp : 0 < m) (i : ℕ) :
    Nat.dist (r (i/m*m) x) (r i x) ≤ walk r x m (i/m) := by
  have t := walk_bound r x (Nat.mod_lt i mp) (i/m)
  rwa [Nat.div_add_mod' i m] at t

def far (E : Finset P) (r : ℕ → P → ℕ) (m q j : ℕ) :=
  E.filter fun p => q*m < walk r p m j

lemma far_cost (E : Finset P) (r : ℕ → P → ℕ) (q : ℕ) (l : m ≤ n) :
    q*m*(∑ j ∈ bins n m, (far E r m q j).card) ≤ effort E r (2*n) := by
  have h (j : ℕ) (_ : j ∈ bins n m) :
      q*m*(far E r m q j).card ≤ ∑ x ∈ E, walk r x m j := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show far E r m q j ⊆ E from filter_subset ..)
      (fun _ _ _ => Nat.zero_le _))
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ t => (mem_filter.mp t).2.le
  rw [mul_sum]
  apply (sum_le_sum h).trans
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  unfold bins
  rw [walk_cost]
  have z : (n/m+1)*m ≤ 2*n := by
    rw [mul_comm]
    simpa [bins] using bins_count l
  exact sum_le_sum_of_subset_of_nonneg (range_mono z) (fun _ _ _ => Nat.zero_le _)

end GreenOrders
end

/- # Records with little motion in a block of pivot times -/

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

/-- The participating endpoints have ranks at each pivot time. Ranks of
the two ends coincide at their pivot. Total variation is allowed to be
concentrated on any subset of the times or marks. -/
structure Tracks (E B : Finset P) (T : Finset Triple) (n J : ℕ)
    (a : P → ℕ) (r : ℕ → P → ℕ) : Prop where
  inj : Set.InjOn a (↑B : Set P)
  index : ∀ p ∈ B, a p < n
  levels : ∀ i, limited E (r i) n J
  cost : effort E r (2*n) ≤ J*n^2
  ties : ∀ t ∈ T, t.1 ∈ E ∧ t.2.1 ∈ B ∧ t.2.2 ∈ E ∧ r (a t.2.1) t.1=r (a t.2.1) t.2.2

lemma Tracks.sub (u : Tracks E B T n J a r) (s : U ⊆ T) : Tracks E B U n J a r :=
  ⟨u.inj,u.index,u.levels,u.cost,fun _ e => u.ties _ (s e)⟩

def Tracks.groups (u : Tracks E B T n J a r) (mp : 0 < m) : Partition B m where
  group p := a p / m
  slot p := ⟨a p % m,Nat.mod_lt _ mp⟩
  separate := by
    intro p hp z hz q w
    have g : a p % m = a z % m := Fin.val_eq_of_eq w
    apply u.inj hp hz
    exact (Nat.div_add_mod (a p) m).symm.trans
      ((congrArg₂ Nat.add (congrArg (m*·) q) g).trans (Nat.div_add_mod (a z) m))

def slotOf (a : P → ℕ) (m : ℕ) (t : Triple) := a t.2.1 / m

def quiet (T : Finset Triple) (E : Finset P) (a : P → ℕ) (r : ℕ → P → ℕ) (m q j : ℕ) :=
  (part T (slotOf a m) j).filter fun t =>
    t.1 ∉ far E r m q j ∧ t.2.2 ∉ far E r m q j

lemma quiet_sub : quiet T E a r m q j ⊆ T := (filter_subset ..).trans (filter_subset ..)

lemma Tracks.group_mem (u : Tracks E B T n J a r) (m : ℕ) (t : Triple) (h : t ∈ T) :
    slotOf a m t ∈ bins n m :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (u.index _ (u.ties _ h).2.1).le))

lemma Tracks.quiet_close (v : Tracks E B T n J a r) (mp : 0 < m)
    (h : t ∈ quiet T E a r m q j) :
    near E (part B (v.groups mp).group j) (r (j*m)) m q t := by
  obtain ⟨h,x,z⟩ := mem_filter.mp h
  obtain ⟨g,i⟩ := mem_filter.mp h
  obtain ⟨p,b,c,e⟩ := v.ties _ g
  refine ⟨p,mem_filter.mpr ⟨b,i⟩,c,?_⟩
  have l : walk r t.1 m j ≤ q*m := le_of_not_gt (fun y => x (mem_filter.mpr ⟨p,y⟩))
  have w : walk r t.2.2 m j ≤ q*m := le_of_not_gt (fun y => z (mem_filter.mpr ⟨c,y⟩))
  have r1 := trip_bound r t.1 mp (a t.2.1)
  have r2 := trip_bound r t.2.2 mp (a t.2.1)
  unfold slotOf at i
  rw [i,e] at r1
  rw [i] at r2
  unfold Nat.dist at r1 r2
  omega

lemma Tracks.loss (v : Tracks E B T n J a r) (s : T ⊆ L.T) (mp : 0 < m) (q : ℕ) :
    T.card ≤ (∑ j ∈ bins n m, (quiet T E a r m q j).card) +
      2*m*(∑ j ∈ bins n m, (far E r m q j).card) := by
  have e := card_eq_sum_card_fiberwise (s:=T) (t:=bins n m) (f:=slotOf a m) (v.group_mem m)
  rw [e,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  exact remove_sides s (fun _ z => (v.ties _ z).2.1) Subset.rfl (v.groups mp) (far E r m q j) j

end GreenOrders
end

/- # Finding one group that supplies many rectangles -/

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

def radius (C J : ℕ) := 4*C*J+1

lemma Tracks.total (v : Tracks E B T n J a r) (s : T ⊆ L.T)
    (mp : 0 < m) (ml : m ≤ n) (den : n^2 ≤ C*T.card) :
    n^2 ≤ 2*C*∑ j ∈ bins n m, (quiet T E a r m (radius C J) j).card := by
  let q := radius C J
  have b := v.loss s mp q
  have f := (far_cost E r q ml).trans v.cost
  have g : 4*C*J ≤ q := Nat.le_succ _
  apply Nat.le_of_mul_le_mul_left _ (show 0<q by unfold q radius;omega)
  change q*n^2 ≤ q*(2*C*∑ j ∈ bins n m, (quiet T E a r m q j).card)
  linarith only [Nat.mul_le_mul_left (2*q) den,Nat.mul_le_mul_left (2*q*C) b,
    Nat.mul_le_mul_left (4*C) f,Nat.mul_le_mul_right (n^2) g]

lemma Tracks.pick (v : Tracks E B T n J a r) (s : T ⊆ L.T)
    (mp : 0 < m) (ml : m ≤ n) (den : n^2 ≤ C*T.card) :
    ∃ j, m*n ≤ 4*C*(quiet T E a r m (radius C J) j).card := by
  let Z := quiet T E a r m (radius C J)
  have f := bins_count ml
  obtain ⟨j,_,t⟩ := (bins n m).exists_max_image (fun j => (Z j).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have b : (∑ i ∈ bins n m, (Z i).card) ≤ (bins n m).card*(Z j).card :=
    sum_le_card_nsmul _ _ _ t
  have u := (v.total s mp ml den).trans (Nat.mul_le_mul_left _ b)
  refine ⟨j,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (mp.trans_le ml)
  change m*n*n ≤ 4*C*(Z j).card*n
  linarith only [Nat.mul_le_mul_left m u,Nat.mul_le_mul_right (2*C*(Z j).card) f]

def price (C J : ℕ) := bill (4*C) J (radius C J)

lemma price_pos (cp : 0<C) (J : ℕ) : 0<price C J := bill_pos (by positivity) _ _

lemma Tracks.within (v : Tracks E B T n J a r) (o : Planar W k L) (s : T ⊆ L.T)
    (mp : 0 < m) (ml : m ≤ n) (den : n^2 ≤ C*T.card) (wn : W.card ≤ n) :
    ∃ M ⊆ W, M.card ≤ m ∧ ∃ V ⊆ L.T,
      (∀ t ∈ V, t.2.1 ∈ M) ∧ W.card*m^3 ≤ price C J*(rectangles V).card := by
  obtain ⟨j,h⟩ := v.pick s mp ml den
  let H := part B (v.groups mp).group j
  let M := H ∩ W
  let V := quiet T E a r m (radius C J) j
  have z : V ⊆ L.T := quiet_sub.trans s
  have p : H.card ≤ m := (v.groups mp).bound _
  have g : ∀ t ∈ V, near E H (r (j*m)) m (radius C J) t := fun _ q => v.quiet_close mp q
  refine ⟨M,inter_subset_right,(card_le_card inter_subset_left).trans p,V,z,?_,?_⟩
  · intro t ht
    exact mem_inter.mpr ⟨(g t ht).2.1,(valid_all o (z ht)).2.1⟩
  exact (Nat.mul_le_mul_right _ wn).trans (rectangles_in_bins z p (v.levels _) mp ml g h)

end GreenOrders
end

/- # Total rank variation forces a cubic carrying complete triples -/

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

def fee (C J : ℕ) := 4*price C J*C

lemma fee_pos (cp : 0<C) (J : ℕ) : 0<fee C J := by
  have z := price_pos cp J
  unfold fee
  positivity

theorem tracks_core (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A W B E : Finset P} {L : Latin} {a : P → ℕ} {r : ℕ → P → ℕ},
      W ⊆ A → N ≤ W.card → Planar W k L → core W L.T C → A.card^2 ≤ C*L.T.card →
      Tracks E B L.T A.card J a r → richCopy L.T W.card K := by
  obtain ⟨m,v⟩ := rect_curve k (price C J) kp (price_pos cp J)
  obtain ⟨d,p⟩ := v (m+1) (Nat.le_succ _)
  obtain ⟨K,N,z,t⟩ := factor_capture k (fee C J) d kp (fee_pos cp J)
  refine ⟨K,N+m+1,z,?_⟩
  intro A W B E L a r ws big o c den g
  have small := card_le_card ws
  obtain ⟨M,ms,f,U,s,j,h⟩ := g.within o Subset.rfl (Nat.succ_pos m) (by omega) den small
  obtain ⟨F,u,l,b⟩ := p o s j ms f h
  have q : W.card^2 ≤ fee C J*(incident L.T (zerosIn W F)).card := by
    have e := c _ (show zerosIn W F ⊆ W from filter_subset ..)
    unfold fee
    linarith only [Nat.mul_le_mul_right W.card b,Nat.mul_le_mul_left (4*price C J) e]
  obtain ⟨G,ir,_,f⟩ := t (by omega) o Subset.rfl u l q
  exact ⟨G,ir,f⟩

/-- Let the participating endpoints have integer ranks of bounded
multiplicity at each time. If the two ends of each record agree in rank
at the time of its pivot and total rank motion is O(n^2), a fixed
positive proportion of the complete records lie on a single cubic. -/
theorem tracks_capture (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A B E : Finset P} {T : Finset Triple} {a : P → ℕ} {r : ℕ → P → ℕ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      Tracks E B T A.card J a r → richCopy T A.card K := by
  let D := 2*(C*extraction k)
  have dp : 0<D := by
    have u := extraction_pos kp
    unfold D
    positivity
  obtain ⟨K,N,j,t⟩ := tracks_core k D J kp dp
  refine ⟨D^2*K,D*N,by positivity,?_⟩
  intro A B E T a r big cap h den g
  obtain ⟨L,o,s,z⟩ := h.extract cap
  have d : A.card^2 ≤ C*extraction k*L.T.card := by
    rw [mul_assoc]
    exact den.trans (Nat.mul_le_mul_left _ z)
  obtain ⟨W,ws,l,c⟩ := find_core o d
  have b : A.card ≤ D*W.card := spread_core o ws l
  have p := Nat.le_of_mul_le_mul_left (big.trans b) dp
  have sub : (trimTable L W).T ⊆ T := (filter_subset ..).trans s
  exact GreenPrivate.rich_enlarge (t ws p (trim_planar o ws) c l (g.sub sub)) sub b

end GreenOrders
end

/- # Average comparison changes suffice for a cubic -/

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
variable {F : ℕ → P → ℝ} {M : Finset ℕ}

open GreenNear

def rankAt (E : Finset P) (F : ℕ → P → ℝ) (i : ℕ) (x : P) := number E (F i) x

def changes (F : ℕ → P → ℝ) (i : ℕ) (x y : P) :=
  ¬ (F i y < F i x ↔ F (i+1) y < F (i+1) x)

def swaps (F : ℕ → P → ℝ) (n : ℕ) (x y : P) := (range n).filter fun i => changes F i x y

def mass (E : Finset P) (F : ℕ → P → ℝ) (n : ℕ) :=
  ∑ x ∈ E, ∑ y ∈ E, (swaps F n x y).card

lemma cost_one (E : Finset P) (F : ℕ → P → ℝ) (i : ℕ) (x : P) :
    shift (rankAt E F) x i ≤ (E.filter (changes F i x)).card := by
  let S := E.filter fun y => F i y < F i x
  let V := E.filter fun y => F (i+1) y < F (i+1) x
  let Z := E.filter (changes F i x)
  have f : S ⊆ V ∪ Z := by
    intro y h
    simp only [S,V,Z,mem_filter,mem_union,changes] at h ⊢
    tauto
  have g : V ⊆ S ∪ Z := by
    intro y h
    simp only [S,V,Z,mem_filter,mem_union,changes] at h ⊢
    tauto
  have e := (card_le_card f).trans (card_union_le ..)
  have t := (card_le_card g).trans (card_union_le ..)
  change Nat.dist S.card V.card ≤ Z.card
  unfold Nat.dist
  omega

lemma cost_swaps (E : Finset P) (F : ℕ → P → ℝ) (n : ℕ) :
    effort E (rankAt E F) n ≤ mass E F n := by
  apply sum_le_sum
  intro x _
  apply (sum_le_sum (s:=range n) (fun i _ => cost_one E F i x)).trans
  apply le_of_eq
  simp only [swaps,card_filter]
  exact sum_comm

lemma rank_eq (E : Finset P) (e : F i x=F i y) : rankAt E F i x=rankAt E F i y := by
  simp only [rankAt,number,e]

lemma rank_lim (size : E.card ≤ n)
    (b : ∀ c, (part E (F i) c).card ≤ J) : limited E (rankAt E F i) n J := by
  refine ⟨fun _ h => (number_lt _ h).le.trans size,?_⟩
  intro j
  by_cases a : (part E (rankAt E F i) j).Nonempty
  · obtain ⟨x,h⟩ := a
    obtain ⟨g,p⟩ := mem_filter.mp h
    apply le_trans _ (b (F i x))
    apply card_le_card
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    have q : number E (F i) y=number E (F i) x := e.trans p.symm
    exact mem_filter.mpr ⟨m,le_antisymm (le_of_not_gt (fun z => q.not_gt (number_strict g z)))
      (le_of_not_gt (fun z => q.not_lt (number_strict m z)))⟩
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  exact Nat.zero_le _

structure Displays (E B : Finset P) (T : Finset Triple) (n J : ℕ)
    (a : P → ℕ) (F : ℕ → P → ℝ) : Prop where
  size : E.card ≤ n
  inj : Set.InjOn a (↑B : Set P)
  index : ∀ p ∈ B, a p < n
  limited : ∀ i c, (part E (F i) c).card ≤ J
  swaps : mass E F (2*n) ≤ J*n^2
  ties : ∀ t ∈ T, t.1 ∈ E ∧ t.2.1 ∈ B ∧ t.2.2 ∈ E ∧ F (a t.2.1) t.1=F (a t.2.1) t.2.2

lemma Displays.tracks (v : Displays E B T n J a F) : Tracks E B T n J a (rankAt E F) := by
  refine ⟨v.inj,v.index,fun i => rank_lim v.size (v.limited i),
    (cost_swaps ..).trans v.swaps,?_⟩
  intro t h
  obtain ⟨p,q,z,e⟩ := v.ties _ h
  exact ⟨p,q,z,rank_eq E e⟩

theorem order_capture (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A B E : Finset P} {T : Finset Triple} {a : P → ℕ} {F : ℕ → P → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      Displays E B T A.card J a F → richCopy T A.card K := by
  obtain ⟨K,N,z,t⟩ := tracks_capture k C J kp cp
  exact ⟨K,N,z,fun h u f p g => t h u f p g.tracks⟩

end GreenOrders
end
