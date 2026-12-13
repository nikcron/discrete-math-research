import ArithmeticProjection

/-! # Small doubling and incidences on a real product grid

Let X+X be contained in Y and |Y| ≤ C |X|, with 0 < |X| ≤ r⁴.
In X × X a nonlinear irreducible plane curve of degree d has at most
4 r³ d + d² + C⁴ r² d² points. Also at most C⁴ r³ slopes support an
affine graph meeting the grid at 3 r³ + 1 or more points. No shape
or separation condition is imposed on the sets of real numbers.

The proofs use ordered coordinate blocks. Each member of a family of
curves is charged for its occupied rectangles and for pairs of distinct
points lying in a common rectangle. For translates of a nonlinear curve
the second charge is bounded via Bezout. Only vertical shifts are needed
for the affine graphs.
-/

/- # Rank intervals on arbitrary real projections -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}

def index (Y : Finset ℝ) (x : ℝ) := (Y.filter fun w => w < x).card
def bin (Y : Finset ℝ) (m : ℕ) (x : ℝ) := index Y x/m

lemma index_mono (Y : Finset ℝ) (h : a ≤ b) : index Y a ≤ index Y b :=
  card_le_card fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le h⟩

lemma bin_mono (Y : Finset ℝ) (m : ℕ) (h : a ≤ b) : bin Y m a ≤ bin Y m b :=
  Nat.div_le_div_right (index_mono Y h)

lemma index_strict (ha : a ∈ Y) (l : a < b) : index Y a < index Y b := by
  apply card_lt_card
  constructor
  · intro w hw
    obtain ⟨t,u⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨t,u.trans l⟩
  intro sub
  exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨ha,l⟩))).2

lemma index_inj (Y : Finset ℝ) : Set.InjOn (index Y) (↑Y) := by
  intro a ha b hb e
  rcases lt_trichotomy a b with l|l|l
  · exact ((index_strict ha l).ne e).elim
  · exact l
  exact ((index_strict hb l).ne e.symm).elim

lemma bin_size (Y : Finset ℝ) (mp : 0 < m) (i : ℕ) :
    (part Y (bin Y m) i).card ≤ m := by
  conv_rhs => rw [← card_range m]
  apply card_le_card_of_injOn (fun a => index Y a%m)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ mp)
  intro a ha b hb e
  obtain ⟨u,v⟩ := mem_filter.mp ha
  obtain ⟨p,q⟩ := mem_filter.mp hb
  exact index_inj Y u p (GreenGrid.same_residue e (v.trans q.symm))

lemma bin_bound (small : Y.card ≤ l*m) (mp : 0 < m) (ha : a ∈ Y) : bin Y m a < l := by
  apply (Nat.div_lt_iff_lt_mul mp).mpr
  apply lt_of_lt_of_le _ small
  apply card_lt_card
  exact ⟨filter_subset ..,fun h => lt_irrefl _ (mem_filter.mp (h ha)).2⟩

def botVal (Y : Finset ℝ) (m i : ℕ) :=
  if h : (part Y (bin Y m) i).Nonempty then (part Y (bin Y m) i).min' h else 0
def topVal (Y : Finset ℝ) (m i : ℕ) :=
  if h : (part Y (bin Y m) i).Nonempty then (part Y (bin Y m) i).max' h else 0

def interval (Y : Finset ℝ) (m i : ℕ) := Set.Icc (botVal Y m i) (topVal Y m i)

lemma in_interval (m : ℕ) (ha : a ∈ Y) : a ∈ interval Y m (bin Y m a) := by
  have t : a ∈ part Y (bin Y m) (bin Y m a) := mem_filter.mpr ⟨ha,rfl⟩
  have n : (part Y (bin Y m) (bin Y m a)).Nonempty := ⟨a,t⟩
  simp only [interval,botVal,topVal,dif_pos n,Set.mem_Icc]
  exact ⟨min'_le _ _ t,le_max' _ _ t⟩

lemma interval_id (p : (part Y (bin Y m) i).Nonempty) (h : a ∈ interval Y m i) :
    bin Y m a=i := by
  simp only [interval,botVal,topVal,dif_pos p,Set.mem_Icc] at h
  have b := bin_mono Y m h.1
  have c := bin_mono Y m h.2
  exact le_antisymm (c.trans_eq (mem_filter.mp (max'_mem _ p)).2)
    ((mem_filter.mp (min'_mem _ p)).2.symm.trans_le b)

end GreenAxis
end

/- # Rectangles adapted to the sorted coordinates -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}

def tile (Y : Finset ℝ) (m : ℕ) (p : P) : Cell := (bin Y m p.1,bin Y m p.2)

def lower (Y : Finset ℝ) (m : ℕ) (t : Cell) : P := (botVal Y m t.1,botVal Y m t.2)
def upper (Y : Finset ℝ) (m : ℕ) (t : Cell) : P := (topVal Y m t.1,topVal Y m t.2)

lemma tile_size (mp : 0 < m) (t : Cell) :
    (part (Y ×ˢ Y) (tile Y m) t).card ≤ m^2 := by
  let L := part Y (bin Y m) t.1
  let M := part Y (bin Y m) t.2
  have b : part (Y ×ˢ Y) (tile Y m) t ⊆ L ×ˢ M := by
    intro x hx
    obtain ⟨y,e⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_product.mp y
    exact mem_product.mpr ⟨mem_filter.mpr ⟨u,congrArg Prod.fst e⟩,
      mem_filter.mpr ⟨v,congrArg Prod.snd e⟩⟩
  apply (card_le_card b).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (bin_size Y mp _) (bin_size Y mp _)

lemma tile_inside (m : ℕ) (h : x ∈ Y ×ˢ Y) :
    x ∈ rect (lower Y m (tile Y m x)) (upper Y m (tile Y m x)) :=
  ⟨in_interval m (mem_product.mp h).1,in_interval m (mem_product.mp h).2⟩

lemma tile_id {t : Cell} (mem : t ∈ U.image (tile Y m)) (s : U ⊆ Y ×ˢ Y)
    (a : x ∈ rect (lower Y m t) (upper Y m t)) : tile Y m x=t := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
  obtain ⟨l,r⟩ := mem_product.mp (s hp)
  exact Prod.ext (interval_id ⟨p.1,mem_filter.mpr ⟨l,rfl⟩⟩ a.1)
    (interval_id ⟨p.2,mem_filter.mpr ⟨r,rfl⟩⟩ a.2)

lemma tile_range {t : Cell} (mem : t ∈ U.image (tile Y m)) (s : U ⊆ Y ×ˢ Y)
    (small : Y.card ≤ l*m) (mp : 0 < m) : t ∈ range l ×ˢ range l := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
  obtain ⟨a,b⟩ := mem_product.mp (s hp)
  exact mem_product.mpr ⟨mem_range.mpr (bin_bound small mp a),mem_range.mpr (bin_bound small mp b)⟩

def walls (Y : Finset ℝ) (m l : ℕ) :=
  (range l).image (botVal Y m) ∪ (range l).image (topVal Y m)

lemma walls_count (Y : Finset ℝ) (m l : ℕ) : (walls Y m l).card ≤ 2*l := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (card_range _).le)
    (card_image_le.trans (card_range _).le))

end GreenAxis
end

/- # Occupied rectangles along a nonlinear irreducible curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}
open GreenGrid (vertical_bound horizontal_bound critical_count down_ne)

lemma curved_tiles (ir : Irreducible F) (fd : F.totalDegree ≤ d)
    (big : 2 ≤ F.totalDegree) (sub : U ⊆ Y ×ˢ Y) (small : Y.card ≤ l*m) (mp : 0 < m)
    (zeros : ∀ x ∈ U, value F x=0) :
    (U.image (tile Y m)).card ≤ 4*l*d+d*d := by
  let B := U.image (tile Y m)
  change B.card ≤ _
  rcases B.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  have root (t) (ht : t ∈ B) :
      (locus F (lower Y m t) (upper Y m t)).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact ⟨x,tile_inside m (sub hx),zeros _ hx⟩
  choose! p hp how using fun q h => cell_exit (root q h)
  let W := walls Y m l
  have sw : W.card ≤ 2*l := walls_count Y m l
  let V := B.image p
  let X := V.filter (fun x => x.1 ∈ W)
  let H := V.filter (fun x => x.2 ∈ W)
  let Z := V.filter fun x => value (down F) x=0
  have zero (x) (hx : x ∈ V) : value F x=0 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact (hp _ hq).2
  have sx : X.card ≤ 2*l*d := by
    apply le_trans _ (Nat.mul_le_mul_right _ sw)
    apply part_le (f:=Prod.fst) (fun _ z => (mem_filter.mp z).2)
    intro c _
    exact (vertical_bound ir big c (fun _ z => zero _ (mem_filter.mp (mem_filter.mp z).1).1)
      (fun _ z => (mem_filter.mp z).2)).trans fd
  have sy : H.card ≤ 2*l*d := by
    apply le_trans _ (Nat.mul_le_mul_right _ sw)
    apply part_le (f:=Prod.snd) (fun _ z => (mem_filter.mp z).2)
    intro c _
    exact (horizontal_bound ir big c (fun _ z => zero _ (mem_filter.mp (mem_filter.mp z).1).1)
      (fun _ z => (mem_filter.mp z).2)).trans fd
  have sz : Z.card ≤ d*d := critical_count ir fd big (down_ne ir big (hp a ha).2)
    (fun _ h => zero _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have cov : V ⊆ X ∪ H ∪ Z := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    have v : p q ∈ V := mem_image_of_mem _ hq
    have u := mem_product.mp (tile_range hq sub small mp)
    have bot (i) (t : i ∈ range l) : botVal Y m i ∈ W :=
      mem_union_left _ (mem_image_of_mem _ t)
    have top (i) (t : i ∈ range l) : topVal Y m i ∈ W :=
      mem_union_right _ (mem_image_of_mem _ t)
    rcases how q hq with (e|e|e|e)|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨v,e.symm ▸ bot _ u.1⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨v,e.symm ▸ top _ u.1⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨v,e.symm ▸ bot _ u.2⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨v,e.symm ▸ top _ u.2⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨v,e⟩)
  have sv : V.card ≤ 2*l*d+2*l*d+d*d :=
    (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add sx sy)) sz))
  have inj : Set.InjOn p (↑B) := by
    intro q hq t ht e
    rw [← tile_id hq sub (hp q hq).1,← tile_id ht sub (hp t ht).1,e]
  rw [← card_image_of_injOn inj]
  exact sv.trans_eq (by ring)

end GreenAxis
end

/- # Counting rectangles on a monotone affine line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}

def diagonal (α : ℝ) (l : ℕ) (t : Cell) :=
  if 0 ≤ α then t.1+t.2 else t.1+(l-t.2)

lemma diagonal_eq (hx : x ∈ Y ×ˢ Y) (hy : y ∈ Y ×ˢ Y) (small : Y.card ≤ l*m) (mp : 0 < m)
    (fx : x.2=α*x.1+β) (fy : y.2=α*y.1+β) (le : x.1 ≤ y.1)
    (e : diagonal α l (tile Y m x)=diagonal α l (tile Y m y)) :
    tile Y m x=tile Y m y := by
  have b := bin_mono Y m le
  unfold diagonal tile at e
  simp only at e
  unfold tile
  apply Prod.ext <;> simp only
  all_goals
    split at e
    · rename_i h
      have a := bin_mono Y m (show x.2 ≤ y.2 by
        rw [fx,fy]
        exact add_le_add_left (mul_le_mul_of_nonneg_left le h) _)
      omega
    · rename_i h
      have a := bin_mono Y m (show y.2 ≤ x.2 by
        rw [fx,fy]
        exact add_le_add_left (mul_le_mul_of_nonpos_left le (le_of_not_ge h)) _)
      have := bin_bound small mp (mem_product.mp hx).2
      have := bin_bound small mp (mem_product.mp hy).2
      omega

lemma line_tiles (sub : U ⊆ Y ×ˢ Y) (small : Y.card ≤ l*m) (mp : 0 < m)
    (line : ∀ x ∈ U, x.2=α*x.1+β) :
    (U.image (tile Y m)).card ≤ 2*l+1 := by
  conv_rhs => rw [← card_range (2*l+1)]
  apply card_le_card_of_injOn (diagonal α l)
  · intro t h
    obtain ⟨i,j⟩ := mem_product.mp (tile_range h sub small mp)
    have := mem_range.mp i
    have := mem_range.mp j
    apply mem_range.mpr
    unfold diagonal
    split <;> omega
  intro t ht u hu e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  rcases le_total x.1 y.1 with h|h
  · exact diagonal_eq (sub hx) (sub hy) small mp (line _ hx) (line _ hy) h e
  exact (diagonal_eq (sub hy) (sub hx) small mp (line _ hy) (line _ hx) h e.symm).symm

end GreenAxis
end

/- # An elementary incidence inequality from nearby ordered pairs -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}

def withinTiles (Y : Finset ℝ) (m : ℕ) :=
  ((Y ×ˢ Y) ×ˢ (Y ×ˢ Y)).filter fun z => z.1 ≠ z.2 ∧ tile Y m z.1=tile Y m z.2

lemma within_bound (mp : 0 < m) (Y : Finset ℝ) : (withinTiles Y m).card ≤ Y.card^2*m^2 := by
  rw [sq,← card_product]
  apply part_le (f:=Prod.fst) (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  intro x _
  apply le_trans _ (tile_size (Y:=Y) mp (tile Y m x))
  apply card_le_card_of_injOn Prod.snd
  · intro u hu
    obtain ⟨b,e⟩ := mem_filter.mp hu
    obtain ⟨v,_,g⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨(mem_product.mp v).2,g.symm.trans (congrArg (tile Y m) e)⟩
  intro u hu w hw f
  exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm) f

def bothIn (U : Finset P) (w : P × P) := w.1 ∈ U ∧ w.2 ∈ U

lemma tile_charge (s : U ⊆ Y ×ˢ Y) (m : ℕ) :
    U.card ≤ (U.image (tile Y m)).card+((withinTiles Y m).filter (bothIn U)).card := by
  let T := U.image (tile Y m)
  let W := (withinTiles Y m).filter (bothIn U)
  choose! g a b using fun t (ht : t ∈ T) => mem_image.mp ht
  have cov : U ⊆ T.image g ∪ W.image Prod.fst := by
    intro x hx
    have h : tile Y m x ∈ T := mem_image_of_mem _ hx
    by_cases e : x=g (tile Y m x)
    · exact mem_union_left _ (mem_image.mpr ⟨_,h,e.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨(x,g (tile Y m x)),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨s hx,s (a _ h)⟩,e,(b _ h).symm⟩,hx,a _ h⟩,rfl⟩)
  exact (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add
    card_image_le card_image_le))

lemma tile_incidence (T : Finset I) (H : I → Finset P) (mp : 0 < m)
    (sub : ∀ t ∈ T, H t ⊆ Y ×ˢ Y)
    (visit : ∀ t ∈ T, ((H t).image (tile Y m)).card ≤ e)
    (cost : ∀ p q : P, p ≠ q → (T.filter fun t => bothIn (H t) (p,q)).card ≤ D) :
    (∑ t ∈ T, (H t).card) ≤ T.card*e+Y.card^2*m^2*D := by
  let W := withinTiles Y m
  have double : (∑ t ∈ T, (W.filter (bothIn (H t))).card) =
      ∑ w ∈ W, (T.filter fun t => bothIn (H t) w).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun t w => bothIn (H t) w)
  calc
    _ ≤ ∑ t ∈ T, (e+(W.filter (bothIn (H t))).card) :=
      sum_le_sum fun t ht => (tile_charge (sub t ht) m).trans (Nat.add_le_add_right (visit t ht) _)
    _ = T.card*e+∑ w ∈ W, (T.filter fun t => bothIn (H t) w).card := by
      rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,double]
    _ ≤ _ := Nat.add_le_add le_rfl ((show (∑ w ∈ W, (T.filter fun t => bothIn (H t) w).card)
        ≤ W.card*D from sum_le_card_nsmul _ _ _ (fun w h => cost w.1 w.2 (mem_filter.mp h).2.1)).trans
        (Nat.mul_le_mul_right _ (within_bound mp Y)))

end GreenAxis
end

/- # Translations of polynomials and real grids -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}
open GreenGrid (move move_degree move_eval shift_bound)

lemma undo_move (p : P) (F : Curve) : move (-p) (move p F)=F := by
  apply MvPolynomial.funext
  intro x
  let a : P := (x 0,x 1)
  have f : atPt a=x := by funext i;fin_cases i <;> rfl
  have v := move_eval (-p) a (move p F)
  rw [move_eval p _ F,neg_add_cancel_right] at v
  unfold value at v
  rw [f] at v
  exact v

def moveEquiv (p : P) : Curve ≃* Curve where
  toFun := move p
  invFun := move (-p)
  left_inv := undo_move p
  right_inv F := by simpa only [neg_neg] using undo_move (-p) F
  map_mul' F G := map_mul (MvPolynomial.bind₁
    (fun i => MvPolynomial.X i+MvPolynomial.C (atPt p i))) F G

lemma move_same (p : P) (F : Curve) : (move p F).totalDegree=F.totalDegree := by
  apply le_antisymm (move_degree p F)
  exact (congrArg MvPolynomial.totalDegree (undo_move p F)).symm.le.trans (move_degree ..)

def translatePts (U : Finset P) (p : P) := U.image fun x => x+p

lemma translate_size (U : Finset P) (p : P) : (translatePts U p).card=U.card :=
  card_image_of_injOn fun _ _ _ _ a => add_right_cancel a

lemma translate_cover (s : U ⊆ X ×ˢ X) (pX : p ∈ X ×ˢ X)
    (add : ∀ a ∈ X, ∀ b ∈ X, a+b ∈ Y) : translatePts U p ⊆ Y ×ˢ Y := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨a,b⟩ := mem_product.mp (s hx)
  obtain ⟨c,d⟩ := mem_product.mp pX
  exact mem_product.mpr ⟨add _ a _ c,add _ b _ d⟩

lemma translate_sub (h : x ∈ translatePts U p) : x-p ∈ U := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rwa [add_sub_cancel_right]

end GreenAxis
end

/- # Nonlinear curves on one projection of small doubling -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}
open GreenGrid (move move_degree move_eval shift_bound)

structure SumGrid (X Y : Finset ℝ) (C r : ℕ) : Prop where
  pos : 0 < C
  rp : 0 < r
  ne : 0 < X.card
  size : X.card ≤ r^4
  short : Y.card ≤ C*X.card
  add : ∀ a ∈ X, ∀ b ∈ X, a+b ∈ Y

lemma SumGrid.bins (g : SumGrid X Y C r) : Y.card ≤ r^3*(C*r) :=
  g.short.trans ((Nat.mul_le_mul_left _ g.size).trans_eq (by ring))

lemma SumGrid.rooms (g : SumGrid X Y C r) :
    Y.card^2*(C*r)^2 ≤ X.card^2*(C^4*r^2) := by
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g.short 2)).trans_eq (by ring)

lemma curve_multiplicity (ir : Irreducible F) (fd : F.totalDegree ≤ d)
    (big : 2 ≤ F.totalDegree) (zeros : ∀ x ∈ U, value F x=0)
    (X : Finset ℝ) (diff : p ≠ q) :
    ((X ×ˢ X).filter fun t => bothIn (translatePts U t) (p,q)).card ≤ d*d := by
  let T := (X ×ˢ X).filter fun t => bothIn (translatePts U t) (p,q)
  have f : Set.InjOn (fun a : P => p-a) (↑T) := by
    intro x hx y hy e
    exact sub_right_inj.mp e
  change T.card ≤ _
  rw [← card_image_of_injOn f]
  apply shift_bound ir big fd (sub_ne_zero.mpr diff.symm)
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact zeros _ (translate_sub (mem_filter.mp ht).2.1)
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  rw [show p-t+(q-p)=q-t by abel]
  exact zeros _ (translate_sub (mem_filter.mp ht).2.2)

def curveCost (C r d : ℕ) := 4*r^3*d+d*d+C^4*r^2*(d*d)

lemma SumGrid.curve (g : SumGrid X Y C r) (s : U ⊆ X ×ˢ X)
    (ir : Irreducible F) (fd : F.totalDegree ≤ d) (big : 2 ≤ F.totalDegree)
    (zeros : ∀ x ∈ U, value F x=0) :
    U.card ≤ curveCost C r d := by
  have mp := Nat.mul_pos g.pos g.rp
  have sub (t) (ht : t ∈ X ×ˢ X) := translate_cover s ht g.add
  have visit (t) (ht : t ∈ X ×ˢ X) :
      ((translatePts U t).image (tile Y (C*r))).card ≤ 4*r^3*d+d*d := by
    have i : Irreducible (move (-t) F) := (MulEquiv.irreducible_iff (moveEquiv (-t))).mpr ir
    have e := move_same (-t) F
    apply curved_tiles i (e.trans_le fd) (big.trans_eq e.symm) (sub t ht) g.bins mp
    intro p hp
    rw [move_eval,← sub_eq_add_neg]
    exact zeros _ (translate_sub hp)
  have tally := tile_incidence _ (translatePts U) mp sub visit
    (fun p q => curve_multiplicity ir fd big zeros X (p:=p) (q:=q))
  simp only [translate_size,sum_const,Nat.nsmul_eq_mul,card_product,← sq X.card] at tally
  apply Nat.le_of_mul_le_mul_left _ (pow_pos g.ne 2)
  rw [curveCost,mul_add,← mul_assoc (X.card^2) (C^4*r^2)]
  exact tally.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ g.rooms))

end GreenAxis
end

/- # Packing distinct vertically shifted affine graphs -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}

def affinePts (X : Finset ℝ) (α β : ℝ) :=
  (X ×ˢ X).filter fun z => z.2=α*z.1+β

def lineShift (X : Finset ℝ) (b : ℝ → ℝ) (c : ℝ) (t : P) :=
  translatePts (affinePts X t.1 (b t.1)) (c,t.2)

lemma lineShift_point {b : ℝ → ℝ} {t : P} (h : x ∈ lineShift X b c t) :
    x.2=t.1*x.1+(b t.1+t.2-t.1*c) := by
  have a := (mem_filter.mp (translate_sub h)).2
  simp only [Prod.fst_sub,Prod.snd_sub] at a
  linarith only [a]

lemma through_two (ha : p.2=α*p.1+a) (hb : q.2=α*q.1+a) (diff : p ≠ q) :
    (q.2-p.2)/(q.1-p.1)=α := by
  have n : q.1 ≠ p.1 := by
    intro e
    exact diff (Prod.ext e.symm (by rw [ha,hb,e]))
  rw [div_eq_iff (sub_ne_zero.mpr n),ha,hb]
  ring

lemma lineShift_cost (T : Finset P) (X : Finset ℝ) (b : ℝ → ℝ) (c : ℝ) (diff : p ≠ q) :
    (T.filter fun t => bothIn (lineShift X b c t) (p,q)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨_,i,j⟩ := mem_filter.mp hu
  obtain ⟨_,g,h⟩ := mem_filter.mp hv
  have a := lineShift_point i
  have d := lineShift_point g
  have e := (through_two a (lineShift_point j) diff).symm.trans
    (through_two d (lineShift_point h) diff)
  rw [e] at a
  exact Prod.ext e (by linarith only [a,d])

end GreenAxis
end

/- # Few slopes of lines with many points of a sumset grid -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}

def longLine (r : ℕ) := 3*r^3+1

def richDir (X : Finset ℝ) (r : ℕ) (α : ℝ) := ∃ b, longLine r ≤ (affinePts X α b).card

lemma SumGrid.directions (g : SumGrid X Y C r) (Z : Finset ℝ)
    (rich : ∀ a ∈ Z, richDir X r a) : Z.card ≤ C^4*r^3 := by
  choose! b hb using rich
  obtain ⟨c,hc⟩ := card_pos.mp g.ne
  let T := Z ×ˢ X
  let H := lineShift X b c
  have mp := Nat.mul_pos g.pos g.rp
  have sub (t) (ht : t ∈ T) : H t ⊆ Y ×ˢ Y :=
    translate_cover (filter_subset ..) (mem_product.mpr ⟨hc,(mem_product.mp ht).2⟩) g.add
  have visit (t) (ht : t ∈ T) :
      ((H t).image (tile Y (C*r))).card ≤ 2*r^3+1 :=
    line_tiles (sub t ht) g.bins mp (fun _ z => lineShift_point z)
  have f := tile_incidence T H mp sub visit (fun p q => lineShift_cost T X b c (p:=p) (q:=q))
  have lower (t) (ht : t ∈ T) : longLine r ≤ (H t).card := by
    unfold H lineShift
    rw [translate_size]
    exact hb t.1 (mem_product.mp ht).1
  have a := (sum_le_sum lower).trans f
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at a
  have h : T.card*r^3 ≤ X.card^2*(C^4*r^2) := by
    unfold longLine at a
    linarith only [a,g.rooms]
  have z : X.card^2*(C^4*r^2) ≤ X.card*r^4*(C^4*r^2) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g.size)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos g.ne (pow_pos g.rp 3))
  unfold T at h
  rw [card_product] at h
  linarith only [h,z]

end GreenAxis
end

/- # A common nonempty list for all long oblique segments -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenGrid (Cell rect locus cell_exit)
variable {I : Type} {S T : Finset I} {X Y : Finset ℝ} {a b c α β : ℝ} {i j : ℕ}
    {U V A : Finset P} {k d n m r l C D e : ℕ} {x y z p q : P} {F G : Curve}

def candidates (X : Finset ℝ) (r : ℕ) :=
  (((X ×ˢ X) ×ˢ (X ×ˢ X)).image
    fun t => (t.2.2-t.1.2)/(t.2.1-t.1.1)).filter (richDir X r)

def slopeList (X : Finset ℝ) (r : ℕ) := (insert 1 (candidates X r)).erase 0

lemma slopeList_one (X : Finset ℝ) (r : ℕ) : (1:ℝ) ∈ slopeList X r :=
  mem_erase.mpr ⟨one_ne_zero,mem_insert_self ..⟩

lemma slopeList_has (a : α ≠ 0) (rp : 0 < r) (h : richDir X r α) : α ∈ slopeList X r := by
  refine mem_erase.mpr ⟨a,mem_insert_of_mem (mem_filter.mpr ⟨?_,h⟩)⟩
  obtain ⟨b,e⟩ := h
  have two : 1 < (affinePts X α b).card := by
    unfold longLine at e
    have : 0 < r^3 := by positivity
    omega
  obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp two
  obtain ⟨u,i⟩ := mem_filter.mp hp
  obtain ⟨v,j⟩ := mem_filter.mp hq
  exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨u,v⟩,through_two i j diff⟩

lemma SumGrid.slopeList_card (g : SumGrid X Y C r) : (slopeList X r).card ≤ C^4*r^3+1 := by
  apply (card_erase_le ..).trans
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    (g.directions _ (fun _ z => (mem_filter.mp z).2)) _)

end GreenAxis
end
