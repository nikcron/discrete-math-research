import WeightedRelations

/-! # A finite pair-distance argument for inhomogeneous scales

Suppose every two p-element subfamilies of S are simultaneously
represented by at least l members each in some window. In each
window suppose every two l-element subfamilies have at least one
cross distance between its own scale and L times that scale.

Then at most 3 p |S| ordered distances in S fall outside a single
interval from r to (4L+2)r with r positive. The labels can take values
in any metric space. A bound on the total weight of windows meeting
each controlled pair transfers this to the scales of most windows.

The comparison problem comes from sections 11 and 12 of N. Thrubwell,
Collinear triples, cubic curves and visibility Ramsey,
https://hexagonmath.org/pdf/2612.01655v1. The proof here uses one
window with two large subfamilies and an extremal finite ball.
See GreenSpread.spread, usual_scale, one_color and consistent.
-/

/- # A common scale from pairwise overlap of large subfamilies -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSpread

variable {ι Ω : Type} {S P Q : Finset ι} {J : Ω → Finset ι}
    {d : ι → ι → ℝ} {a L r : ℝ} {p l : ℕ} {u : Ω → ℝ}


-- Finite comparison lemma motivated by N. Thrubwell,
-- Collinear triples, cubic curves and visibility Ramsey,
-- Hexagon 2612.01655v1, section 12. No local field hypothesis here.

/-- Each pair of sufficiently large subfamilies is simultaneously
represented by at least l members in one window. -/
def mixing (S : Finset ι) (J : Ω → Finset ι) (p l : ℕ) :=
  ∀ P ⊆ S, ∀ Q ⊆ S, p ≤ P.card → p ≤ Q.card →
    ∃ z, l ≤ (P ∩ J z).card ∧ l ≤ (Q ∩ J z).card

/-- Each window has its own distance scale. In any two substantial
parts, at least one pair has distance on that scale. -/
def local_scale (J : Ω → Finset ι) (d : ι → ι → ℝ) (u : Ω → ℝ) (L : ℝ) (l : ℕ) :=
  ∀ z, 0 < u z ∧ ∀ P ⊆ J z, ∀ Q ⊆ J z, l ≤ P.card → l ≤ Q.card →
    ∃ i ∈ P, ∃ j ∈ Q, u z ≤ d i j ∧ d i j ≤ L*u z

def ball (S : Finset ι) (d : ι → ι → ℝ) (c : ι) (r : ℝ) :=
  S.filter fun i => d c i ≤ r

lemma least_ball (d : ι → ι → ℝ) (pos : 0 < p) (den : p ≤ S.card) :
    ∃ c ∈ S, ∃ r : ℝ, p ≤ (ball S d c r).card ∧
      ∀ a ∈ S, (S.filter fun i => d a i < r).card < p := by
  let D := (S ×ˢ S).image fun t => d t.1 t.2
  let A := D.filter fun r => ∃ c ∈ S, p ≤ (ball S d c r).card
  have n : S.Nonempty := card_pos.mp (pos.trans_le den)
  have covers (c : ι) (x : Finset ι) (s : x ⊆ S) (m : p ≤ x.card)
      (j : ι) (g : ∀ i ∈ x, d c i ≤ d c j) :
      p ≤ (ball S d c (d c j)).card :=
    m.trans (card_le_card fun i hi => mem_filter.mpr ⟨s hi,g i hi⟩)
  have ne : A.Nonempty := by
    obtain ⟨c,hc⟩ := n
    obtain ⟨b,hb,g⟩ := S.exists_max_image (d c) ⟨c,hc⟩
    exact ⟨d c b,mem_filter.mpr ⟨mem_image.mpr
      ⟨(c,b),mem_product.mpr ⟨hc,hb⟩,rfl⟩,c,hc,covers c S Subset.rfl den b g⟩⟩
  let r := A.min' ne
  obtain ⟨c,hc,q⟩ := (mem_filter.mp (A.min'_mem ne)).2
  refine ⟨c,hc,r,q,?_⟩
  intro a ha
  by_contra! h
  let U := S.filter fun i => d a i < r
  obtain ⟨j,hj,e⟩ := U.exists_max_image (d a) (card_pos.mp (pos.trans_le h))
  obtain ⟨v,z⟩ := mem_filter.mp hj
  have w : d a j ∈ A := mem_filter.mpr
    ⟨mem_image.mpr ⟨(a,j),mem_product.mpr ⟨ha,v⟩,rfl⟩,a,ha,covers a U (filter_subset ..) h j e⟩
  exact z.not_ge (min'_le _ _ w)

end GreenSpread
end

/- # Transverse pairs constrain the global diameter -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSpread

variable {ι Ω : Type} {S P Q : Finset ι} {J : Ω → Finset ι}
    {d : ι → ι → ℝ} {a L r : ℝ} {p l : ℕ} {u : Ω → ℝ}


lemma pair_in (a : local_scale J d u L l) (z : Ω)
    (w : l ≤ (P ∩ J z).card) (v : l ≤ (Q ∩ J z).card) :
    ∃ i ∈ P, ∃ j ∈ Q, u z ≤ d i j ∧ d i j ≤ L*u z := by
  obtain ⟨i,x,j,y,b⟩ := (a z).2 _ inter_subset_right _ inter_subset_right w v
  exact ⟨i,(mem_inter.mp x).1,j,(mem_inter.mp y).1,b⟩

lemma diameter {c : ι} (symm : ∀ i j, d i j=d j i)
    (tri : ∀ i j k, d i k ≤ d i j+d j k)
    {i j : ι} (x : i ∈ ball S d c r) (y : j ∈ ball S d c r) :
    d i j ≤ 2*r := by
  have t := tri i c j
  rw [symm i c] at t
  linarith only [t,(mem_filter.mp x).2,(mem_filter.mp y).2]

theorem outside (symm : ∀ i j, d i j=d j i) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (mx : mixing S J p l) (a : local_scale J d u L l) (lp : 0 ≤ L)
    {c : ι} (g : p ≤ (ball S d c r).card) :
    0 < r ∧ (S \ ball S d c ((2*L+1)*r)).card < p := by
  let P := ball S d c r
  let Q := S \ ball S d c ((2*L+1)*r)
  have size (z : Ω) (w : l ≤ (P ∩ J z).card) : u z ≤ 2*r := by
    obtain ⟨i,x,j,y,v,_⟩ := pair_in a z w w
    exact v.trans (diameter symm tri x y)
  constructor
  · obtain ⟨z,x,_⟩ := mx P (filter_subset ..) P (filter_subset ..) g g
    linarith only [size z x,(a z).1]
  by_contra! h
  obtain ⟨z,x,y⟩ := mx P (filter_subset ..) Q sdiff_subset g h
  obtain ⟨i,b,j,f,_,v⟩ := pair_in a z x y
  obtain ⟨m,e⟩ := mem_sdiff.mp f
  apply e
  apply mem_filter.mpr
  refine ⟨m,?_⟩
  have w := mul_le_mul_of_nonneg_left (size z x) lp
  linarith only [tri c i j,v,w,(mem_filter.mp b).2]

end GreenSpread
end

/- # An interval containing most ordered pair distances -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSpread

variable {ι Ω : Type} {S P Q : Finset ι} {J : Ω → Finset ι}
    {d : ι → ι → ℝ} {a L r : ℝ} {p l : ℕ} {u : Ω → ℝ}


def rare (S : Finset ι) (d : ι → ι → ℝ) (r b : ℝ) :=
  (S ×ˢ S).filter fun z => d z.1 z.2 < r ∨ b < d z.1 z.2

lemma rare_count (symm : ∀ i j, d i j=d j i) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (lo : ∀ a ∈ S, (S.filter fun i => d a i < r).card < p)
    {c : ι} (hi : (S \ ball S d c a).card < p) :
    (rare S d r (2*a)).card ≤ 3*p*S.card := by
  let U := S \ ball S d c a
  let V := (S ×ˢ S).filter fun z => d z.1 z.2 < r
  have v : V.card ≤ S.card*p := by
    apply GreenBlocks.part_le (f:=Prod.fst) (fun _ z =>
      (mem_product.mp (mem_filter.mp z).1).1)
    intro x hx
    apply le_trans _ (lo x hx).le
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨m,e⟩ := mem_filter.mp hz
      obtain ⟨b,h⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨(mem_product.mp b).2,e ▸ h⟩
    exact fun _ h _ g e =>
      Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) e
  have cover : rare S d r (2*a) ⊆ V ∪ (U ×ˢ S ∪ S ×ˢ U) := by
    intro z hz
    obtain ⟨b,h⟩ := mem_filter.mp hz
    obtain ⟨x,y⟩ := mem_product.mp b
    rcases h with q|q
    · exact mem_union_left _ (mem_filter.mpr ⟨b,q⟩)
    apply mem_union_right
    by_cases w : z.1 ∈ ball S d c a
    · have off : z.2 ∉ ball S d c a := fun e => q.not_ge (diameter symm tri w e)
      exact mem_union_right _ (mem_product.mpr ⟨x,mem_sdiff.mpr ⟨y,off⟩⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨x,w⟩,y⟩)
  apply ((card_le_card cover).trans (card_union_le ..)).trans
  apply (Nat.add_le_add v (card_union_le ..)).trans
  rw [card_product,card_product]
  have z : U.card ≤ p := hi.le
  apply (Nat.add_le_add (le_refl _) (Nat.add_le_add (Nat.mul_le_mul_right _ z)
    (Nat.mul_le_mul_left _ z))).trans
  exact le_of_eq (by ring)

/-- One interval of bounded ratio contains all but at most 3 p |S|
ordered distances. No topology or compactness on the range is needed. -/
theorem spread (symm : ∀ i j, d i j=d j i) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (mx : mixing S J p l) (a : local_scale J d u L l) (lp : 0 ≤ L)
    (pos : 0 < p) (den : p ≤ S.card) :
    ∃ r : ℝ, 0 < r ∧ (rare S d r (2*((2*L+1)*r))).card ≤ 3*p*S.card := by
  obtain ⟨c,_,r,g,h⟩ := least_ball d pos den
  obtain ⟨k,w⟩ := outside symm tri mx a lp g
  exact ⟨r,k,rare_count symm tri h w⟩

end GreenSpread
end

/- # Summing the overlap of transverse strips -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSpread

variable {ι Ω : Type} {S P Q : Finset ι} {J : Ω → Finset ι}
    {d : ι → ι → ℝ} {a L r : ℝ} {p l : ℕ} {u : Ω → ℝ}
variable {Z : Finset Ω} {F : Ω → Finset (ι × ι)}
    {w : Ω → ℝ} {M k : ℝ}


def cost (Z : Finset Ω) (w : Ω → ℝ) (F : Ω → Finset (ι × ι)) (q : ι × ι) :=
  ∑ z ∈ Z, if q ∈ F z then w z else 0

lemma overlap (wp : ∀ z ∈ Z, 0 ≤ w z) {B : Finset (ι × ι)}
    (cover : ∀ z ∈ Z, F z ⊆ B)
    (many : ∀ z ∈ Z, k ≤ ((F z).card:ℝ))
    (small : ∀ q ∈ B, cost Z w F q ≤ M) :
    k*(∑ z ∈ Z, w z) ≤ B.card*M := by
  have d (z) (hz : z ∈ Z) : k*w z ≤ ∑ q ∈ B, if q ∈ F z then w z else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (cover z hz),sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (many z hz) (wp z hz)
  rw [mul_sum]
  apply (sum_le_sum d).trans
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul,cost] using sum_le_sum small

def outside_scale (Z : Finset Ω) (u : Ω → ℝ) (L r : ℝ) :=
  Z.filter fun z => L*u z < r ∨ 2*((2*L+1)*r) < u z

/-- Each controlled transverse pair belongs to just a small total weight
of windows. This transfers concentration of global distances to local
window scales. -/
theorem usual_scale (symm : ∀ i j, d i j=d j i) (tri : ∀ i j k, d i k ≤ d i j+d j k)
    (mx : mixing S J p l) (a : local_scale J d u L l) (lp : 0 ≤ L)
    (pos : 0 < p) (den : p ≤ S.card)
    (wp : ∀ z ∈ Z, 0 ≤ w z) (mp : 0 ≤ M)
    (showed : ∀ z ∈ Z, ∀ q ∈ F z, q ∈ S ×ˢ S ∧ u z ≤ d q.1 q.2 ∧ d q.1 q.2 ≤ L*u z)
    (many : ∀ z ∈ Z, k ≤ ((F z).card:ℝ))
    (small : ∀ q ∈ S ×ˢ S, cost Z w F q ≤ M) :
    ∃ r : ℝ, 0 < r ∧ k*(∑ z ∈ outside_scale Z u L r, w z) ≤ 3*p*S.card*M := by
  obtain ⟨r,rp,h⟩ := spread symm tri mx a lp pos den
  let R := rare S d r (2*((2*L+1)*r))
  let X := outside_scale Z u L r
  have sub : X ⊆ Z := filter_subset ..
  have c (z) (hz : z ∈ X) : F z ⊆ R := by
    intro q hq
    obtain ⟨p,b,e⟩ := showed z (sub hz) q hq
    apply mem_filter.mpr
    refine ⟨p,?_⟩
    rcases (mem_filter.mp hz).2 with v|v
    · exact .inl (e.trans_lt v)
    exact .inr (v.trans_le b)
  refine ⟨r,rp,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (R.card:ℝ) ≤ 3*p*S.card by exact_mod_cast h) mp)
  apply overlap (fun _ z => wp _ (sub z)) c (fun _ z => many _ (sub z))
  intro q hq
  apply le_trans _ (small q (mem_filter.mp hq).1)
  apply sum_le_sum_of_subset_of_nonneg sub
  intro z hz _
  split
  · exact wp z hz
  exact le_rfl

end GreenSpread
end

/- # Large mixing subfamilies from pair counts -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSpread

variable {ι Ω : Type} {S P Q : Finset ι} {J : Ω → Finset ι}
    {d : ι → ι → ℝ} {a L r : ℝ} {p l : ℕ} {u : Ω → ℝ}
variable {w : Ω → ℝ} {M k : ℝ} {Z : Finset Ω}


lemma enough (wp : ∀ z ∈ Z, 0 ≤ w z) (size : ∀ z ∈ Z, (J z).card ≤ p)
    (many : (l:ℝ)*p*(∑ z ∈ Z, w z) <
      ∑ z ∈ Z, ((P ∩ J z).card:ℝ)*(Q ∩ J z).card*w z) :
    ∃ z, l ≤ (P ∩ J z).card ∧ l ≤ (Q ∩ J z).card := by
  by_contra! h
  apply many.not_ge
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_right _ (wp z hz)
  have x := (card_le_card (inter_subset_right (s₁:=P))).trans (size z hz)
  have y := (card_le_card (inter_subset_right (s₁:=Q))).trans (size z hz)
  have b : (P ∩ J z).card * (Q ∩ J z).card ≤ l*p := by
    rcases lt_or_ge (P ∩ J z).card l with u|u
    · exact Nat.mul_le_mul u.le y
    rw [mul_comm]
    exact Nat.mul_le_mul (h z u).le x
  exact_mod_cast b

lemma local_of_selection
    (up : ∀ z, 0 < u z)
    (good : ∀ z, ∃ E ⊆ J z, (J z \ E).card < l ∧
      ∀ i ∈ E, ∃ D ⊆ J z, (J z \ D).card < l ∧
      ∀ j ∈ D, u z ≤ d i j ∧ d i j ≤ L*u z) :
    local_scale J d u L l := by
  intro z
  refine ⟨up z,?_⟩
  intro P sub Q incl hp hq
  obtain ⟨E,_,e,v⟩ := good z
  have x : ∃ i ∈ P, i ∈ E := by
    by_contra! g
    exact e.not_ge (hp.trans (card_le_card
      (fun i a => mem_sdiff.mpr ⟨sub a,g i a⟩)))
  obtain ⟨i,p,b⟩ := x
  obtain ⟨D,_,f,r⟩ := v i b
  refine ⟨i,p,?_⟩
  by_contra! g
  apply f.not_ge
  apply hq.trans
  apply card_le_card
  intro j hj
  exact mem_sdiff.mpr ⟨incl hj,fun w => (r j w).2.not_gt (g j hj (r j w).1)⟩

/-- If every good window is nearly monochromatic the large set also
has at most one color class with p or more labels. -/
theorem one_color (x : mixing S J p l) (E : Set ι)
    (rare : ∀ z, ((J z).filter (· ∈ E)).card < l ∨ ((J z).filter (· ∉ E)).card < l) :
    (S.filter (· ∈ E)).card < p ∨ (S.filter (· ∉ E)).card < p := by
  by_contra! h
  obtain ⟨z,a,b⟩ := x _ (filter_subset ..) _ (filter_subset ..) h.1 h.2
  rcases rare z with w|w
  · exact w.not_ge (a.trans (card_le_card (fun i c =>
      mem_filter.mpr ⟨(mem_inter.mp c).2,(mem_filter.mp (mem_inter.mp c).1).2⟩)))
  exact w.not_ge (b.trans (card_le_card (fun i c =>
    mem_filter.mpr ⟨(mem_inter.mp c).2,(mem_filter.mp (mem_inter.mp c).1).2⟩)))

end GreenSpread
end

/- # No change of majority along comparable nested windows -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSpread

variable {ι Ω : Type} {S P Q : Finset ι} {J : Ω → Finset ι}
    {d : ι → ι → ℝ} {a L r : ℝ} {p l : ℕ} {u : Ω → ℝ}
variable {E : Set ι} {X Y : ℕ → Finset ι} {b : ℕ → ℕ}


def light (E : Set ι) (S : Finset ι) (p : ℕ) := (S.filter (· ∈ E)).card < p

lemma compatible (s : P ⊆ Q) (w : p+l ≤ P.card)
    (x : light E P p) (y : light Eᶜ Q l) : False := by
  have v : (P.filter (· ∉ E)).card < l :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ s)) (by simpa [light] using y)
  have e := card_filter_add_card_filter_not (s:=P) (fun i => i ∈ E)
  unfold light at x
  omega

lemma persist (s : P ⊆ Q) (w : p+l ≤ P.card)
    (x : light E P p) (y : light E Q l ∨ light Eᶜ Q l) : light E Q l :=
  y.resolve_right (compatible s w x)

lemma carry (s : ∀ i, X i ⊆ X (i+1)) (w : ∀ i, b i+b (i+1) ≤ (X i).card)
    (x : light E (X 0) (b 0)) (y : ∀ i, light E (X i) (b i) ∨ light Eᶜ (X i) (b i)) :
    ∀ i, light E (X i) (b i) := by
  intro i
  induction i with
  | zero => exact x
  | succ i ih => exact persist (s i) (w i) ih (y (i+1))

/-- Along two expanding chains of windows satisfying the same mixing
criterion, opposite majorities at their two roots are impossible. -/
theorem consistent (sx : ∀ i, X i ⊆ X (i+1)) (sy : ∀ i, Y i ⊆ Y (i+1))
    (wx : ∀ i, b i+b (i+1) ≤ (X i).card) (wy : ∀ i, b i+b (i+1) ≤ (Y i).card)
    (xy : ∃ i, X i ⊆ Y (i+1))
    (mx : ∀ i, mixing (X i) J (b i) l) (my : ∀ i, mixing (Y i) J (b i) l)
    (rare : ∀ z, ((J z).filter (· ∈ E)).card < l ∨ ((J z).filter (· ∉ E)).card < l)
    (x : light E (X 0) (b 0)) (y : light Eᶜ (Y 0) (b 0)) : False := by
  obtain ⟨i,u⟩ := xy
  have h := carry sx wx x (fun j => by simpa [light] using one_color (mx j) E rare) i
  have r (j) : light Eᶜ (Y j) (b j) ∨ light Eᶜᶜ (Y j) (b j) := by
    rw [compl_compl]
    simpa [light] using (one_color (my j) E rare).symm
  exact compatible u (wx i) h (carry sy wy y r (i+1))

end GreenSpread
end
