import MutualDirections

/-! # Angular intervals characterize Green 69

On a line meeting an irreducible cubic in three distinct marks the
linear coefficient of the restriction at the geometric middle has
opposite sign to the cubic coefficient. Two marks on a common line
cannot both pass the sign test. At one pivot this is a polynomial
sign test of degree at most six in a common sheared slope coordinate.
Cutting at its real roots and retaining one interval per pivot captures
at least one twenty-first as many records as the cubic, after cyclic
rotation of the original ordered triples.

See GreenSecants.cubic_intervals, angular_equivalent and interval_equivalent.
The latter two are equivalences to the exact original question, using
the earlier removal theorem and the private interval theorem. The
assertions angularCase and intervalCase themselves remain open.
-/

/- # The middle root has a negative derivative times leading coefficient -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSecants

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
open GreenOrders
open GreenSweep (horiz general_view)
variable {A E B S : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s u v w θ : ℝ}
    {F G : Curve} {f g : Polynomial ℝ}

/-- The linear coefficient times the cubic coefficient in the
univariate restriction centered at the current mark. -/
def score (f : Polynomial ℝ) := f.coeff 1 * f.coeff 3

lemma expansion (d : f.natDegree ≤ 3) (t : ℝ) :
    f.eval t=f.coeff 0+f.coeff 1*t+f.coeff 2*t^2+f.coeff 3*t^3 := by
  rw [Polynomial.eval_eq_sum_range' (show f.natDegree < 4 by omega)]
  simp [sum_range_succ]

lemma zero_form (d : f.natDegree ≤ 3) (z : f.eval 0=0) (t : ℝ) :
    f.eval t=t*(f.coeff 1+t*(f.coeff 2+t*f.coeff 3)) := by
  rw [expansion d] at z ⊢
  simp at z
  rw [z]
  ring

lemma translated (a : f.natDegree ≤ 3) (b : g.natDegree ≤ 3)
    (h : ∀ t : ℝ, g.eval t=(Polynomial.eval) (r+t) f) :
    g.coeff 3=f.coeff 3 ∧ g.coeff 1=f.coeff 1+2*r*f.coeff 2+3*r^2*f.coeff 3 := by
  have e (t : ℝ) := h t
  simp only [expansion a,expansion b] at e
  constructor
  · linear_combination (e 2-3*e 1-e (-1)+3*e 0)/6
  linear_combination (6*e 1-e 2-2*e (-1)-3*e 0)/6

lemma two_scores (a : f.natDegree ≤ 3) (b : g.natDegree ≤ 3)
    (h : ∀ t : ℝ, g.eval t=(Polynomial.eval) (r+t) f) (l : r≠0) (y : f.eval 0=0) (z : f.eval r=0) :
    score f + score g = (r*f.coeff 3)^2 := by
  obtain ⟨p,q⟩ := translated a b h
  rw [zero_form a y] at z
  have e := (mul_eq_zero.mp z).resolve_left l
  unfold score
  rw [p,q]
  linear_combination 2*f.coeff 3*e

lemma sorted_roots (d : f.natDegree ≤ 3) (a : f.eval 0=0) (b : f.eval r=0) (c : f.eval s=0)
    (u : r≠0) (v : s≠0) (w : r≠s) :
    (∀ t, f.eval t=f.coeff 3*t*(t-r)*(t-s)) ∧ score f=r*s*(f.coeff 3)^2 := by
  rw [zero_form d a] at b c
  have e := (mul_eq_zero.mp b).resolve_left u
  have g := (mul_eq_zero.mp c).resolve_left v
  have h : f.coeff 2+(r+s)*f.coeff 3=0 := by
    apply (mul_eq_zero.mp (show (r-s)*(f.coeff 2+(r+s)*f.coeff 3)=0 by
      linear_combination e-g)).resolve_left (sub_ne_zero.mpr w)
  constructor
  · intro t
    rw [zero_form d a]
    linear_combination t*e+t*(t-r)*h
  unfold score
  linear_combination f.coeff 3*e-r*f.coeff 3*h

lemma score_negative (d : f.natDegree ≤ 3) (a : f.eval 0=0) (b : f.eval r=0) (c : f.eval s=0)
    (g : r*s<0) (nf : ∃ t, f.eval t ≠ 0) : score f < 0 := by
  have l : r≠s := fun e => g.not_ge (by rw [e];exact mul_self_nonneg _)
  obtain ⟨p,q⟩ := sorted_roots d a b c (left_ne_zero_of_mul g.ne) (right_ne_zero_of_mul g.ne) l
  obtain ⟨t,m⟩ := nf
  have h : f.coeff 3≠0 := by
    intro z
    apply m
    rw [p t,z]
    ring
  rw [q]
  exact mul_neg_of_neg_of_pos g (sq_pos_of_ne_zero h)

end GreenSecants
end

/- # A polynomial of bounded degree in the direction at a mark -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSecants

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
open GreenOrders
open GreenSweep (horiz general_view)
variable {A E B S : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s u v w θ : ℝ}
    {F G : Curve} {f g : Polynomial ℝ}

def family (F : Curve) (p : P) := (has_pencil p (le_refl F.totalDegree)).choose

lemma family_ok (F : Curve) (p : P) : Pencil F p F.totalDegree (family F p) :=
  (has_pencil p (le_refl F.totalDegree)).choose_spec

def dir (θ s : ℝ) : P := (1-θ*s,s)

def coord (p : P) (θ s t : ℝ) := p+t • dir θ s

def restriction (F : Curve) (p : P) (θ s : ℝ) : Polynomial ℝ :=
  GreenBlocks.specialize (family F p) (p+dir θ s)

lemma along (F : Curve) (p : P) (θ s t : ℝ) :
    (restriction F p θ s).eval t=value F (coord p θ s t) := by
  rw [restriction,(family_ok F p).at_point]
  simp [coord,GreenBlocks.ray]

lemma restriction_degree (h : trueCubic F) (p : P) (θ s : ℝ) :
    (restriction F p θ s).natDegree ≤ 3 :=
  ((family_ok F p).degree _).trans_eq h.2

lemma first_column (p : P) (θ s t : ℝ) : horiz θ (coord p θ s t)=horiz θ p+t := by
  simp [coord,dir,horiz]
  ring

lemma coord_inj (p : P) (θ s : ℝ) : Function.Injective (coord p θ s) := by
  intro t u e
  have g := congrArg (horiz θ) e
  rwa [first_column,first_column,add_right_inj] at g

lemma translate (F : Curve) (p : P) (θ s r t : ℝ) :
    (restriction F (coord p θ s r) θ s).eval t =
      (Polynomial.eval) (r+t) (restriction F p θ s) := by
  rw [along,along]
  simp [coord,add_smul,add_assoc]

def coeffLine (F : Curve) (p : P) (θ : ℝ) (i : ℕ) :=
  GreenBlocks.specialize (family ((family F p).coeff i) (p+dir θ 0)) (p+dir θ 1)

lemma coeff_bound (F : Curve) (p : P) (θ : ℝ) (i : ℕ) :
    (coeffLine F p θ i).natDegree ≤ F.totalDegree :=
  ((family_ok ((family F p).coeff i) (p+dir θ 0)).degree _).trans ((family_ok F p).deg _)

lemma coeff_value (F : Curve) (p : P) (θ s : ℝ) (i : ℕ) :
    (coeffLine F p θ i).eval s=(restriction F p θ s).coeff i := by
  rw [coeffLine,(family_ok ..).at_point,restriction,GreenBlocks.specialize,Polynomial.coeff_map]
  have e : GreenBlocks.ray (p+dir θ 0) (p+dir θ 1) s=p+dir θ s := by
    ext <;> simp [GreenBlocks.ray,dir]
    ring
  rw [e]
  rfl

/-- A polynomial in slope at a fixed pivot. Negative values select
the middle root on three-point lines of the cubic. -/
def testPoly (F : Curve) (p : P) (θ : ℝ) := coeffLine F p θ 1*coeffLine F p θ 3

lemma test_degree (h : trueCubic F) (p : P) (θ : ℝ) : (testPoly F p θ).natDegree ≤ 6 :=
  Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (coeff_bound F p θ 1) (coeff_bound F p θ 3)).trans
    (by rw [h.2]))

lemma test_value (F : Curve) (p : P) (θ s : ℝ) :
    (testPoly F p θ).eval s=score (restriction F p θ s) := by
  rw [testPoly,Polynomial.eval_mul,coeff_value,coeff_value,score]

end GreenSecants
end

/- # Only one side of a pair of cubic points can select their line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSecants

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
open GreenOrders
open GreenSweep (horiz general_view)
variable {A E B S : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s u v w θ : ℝ}
    {F G : Curve} {f g : Polynomial ℝ}

lemma not_line (g : trueCubic F) (e : p≠x) : ¬ F ∣ edge p x := by
  rintro ⟨q,h⟩
  have n : F*q ≠ 0 := h ▸ (edge_prime e).ne_zero
  have t := edge_degree e
  rw [h,MvPolynomial.totalDegree_mul_of_isDomain g.1.ne_zero (right_ne_zero_of_mul n),g.2] at t
  omega

lemma line_scores (g : trueCubic F) (p : P) (θ s : ℝ) :
    ∃ t, (restriction F p θ s).eval t ≠ 0 := by
  by_contra! h
  let L := coord p θ s
  have d : p ≠ L 1 := by
    intro e
    have q := congrArg (horiz θ) e
    rw [show horiz θ (L 1)=horiz θ p+1 from first_column ..] at q
    linarith
  have f (x) (y : x ∈ ({0,1,2,3} : Finset ℝ).image L) : value F x=0 := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp y
    exact (along F p θ s t).symm.trans (h t)
  have w (x) (y : x ∈ ({0,1,2,3} : Finset ℝ).image L) : value (edge p (L 1)) x=0 := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp y
    rw [edge_value]
    simp only [L,coord,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have e := GreenRecords.bezout g.1 (not_line g d) f w
  rw [g.2,edge_degree d,card_image_of_injective _ (coord_inj p θ s)] at e
  norm_num at e

def delta (θ : ℝ) (p x : P) := horiz θ x-horiz θ p
def slope (θ : ℝ) (p x : P) := (x.2-p.2)/delta θ p x

lemma delta_ne (a : Set.InjOn (horiz θ) (↑A : Set P)) (e : p∈A) (b : x∈A) (l : p≠x) :
    delta θ p x ≠ 0 := sub_ne_zero.mpr fun t => l (a b e t).symm

lemma slope_symm (θ : ℝ) (p x : P) : slope θ x p=slope θ p x := by
  unfold slope delta
  rw [← neg_sub x.2,← neg_sub (horiz θ x),neg_div_neg_eq]

lemma evaluate_at (a : delta θ p x≠0) : coord p θ (slope θ p x) (delta θ p x)=x := by
  have e : delta θ p x*slope θ p x=x.2-p.2 := mul_div_cancel₀ _ a
  apply Prod.ext
  · have h : delta θ p x=x.1+θ*x.2-(p.1+θ*p.2) := rfl
    simp only [coord,dir,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination h-θ*e
  simp only [coord,dir,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  linarith only [e]

lemma same_slope (u : delta θ p x ≠ 0) (v : delta θ p z ≠ 0) (e : z ∈ line[ℝ,x,p]) :
    slope θ p x=slope θ p z := by
  apply (div_eq_div_iff u v).mpr
  obtain ⟨s,rfl⟩ := of_line e
  simp [GreenBlocks.ray,delta,horiz]
  ring

lemma opposite (h : trueCubic F) (a : value F p=0) (b : value F x=0) (e : delta θ p x≠0) :
    ¬ ((Polynomial.eval) (slope θ p x) (testPoly F p θ)<0 ∧ (Polynomial.eval) (slope θ x p) (testPoly F x θ)<0) := by
  rw [slope_symm θ p x,test_value,test_value]
  let d := slope θ p x
  have tr (t : ℝ) : (restriction F x θ d).eval t=(Polynomial.eval) (delta θ p x + t) (restriction F p θ d) := by
    have l := translate F p θ d (delta θ p x) t
    rw [show coord p θ d (delta θ p x)=x from evaluate_at e] at l
    exact l
  have w : (restriction F p θ d).eval 0=0 := by rw [along];simpa [coord] using a
  have z : (Polynomial.eval) (delta θ p x) (restriction F p θ d)=0 := by
    rw [along,show coord p θ d (delta θ p x)=x from evaluate_at e,b]
  have y := two_scores (restriction_degree h p θ d) (restriction_degree h x θ d) tr e w z
  exact fun q => (add_neg q.1 q.2).not_ge ((sq_nonneg _).trans_eq y.symm)

end GreenSecants
end

/- # Choosing one interval of negative directions at every pivot -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSecants

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
open GreenOrders
open GreenSweep (horiz general_view)
variable {A E B S : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s u v w θ : ℝ}
    {F G : Curve} {f g : Polynomial ℝ}

/-- Number of real roots weakly to the left of the tested slope. -/
def sector (f : Polynomial ℝ) (s : ℝ) := ((realZeros f).filter fun r => r ≤ s).card

lemma sector_bound (f : Polynomial ℝ) (s : ℝ) : sector f s ≤ f.natDegree :=
  (card_filter_le ..).trans (zeros_bound f)

lemma sector_mono (f : Polynomial ℝ) (l : u ≤ v) : sector f u ≤ sector f v :=
  card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans l⟩

lemma sector_neg (h : f.eval u<0) (l : u ≤ v) (q : sector f u=sector f v) : f.eval v<0 := by
  by_contra! p
  have n : f≠0 := by intro e;rw [e,Polynomial.eval_zero] at h;exact h.ne rfl
  obtain ⟨r,⟨a,b⟩,e⟩ := intermediate_value_Icc l f.continuous.continuousOn ⟨h.le,p⟩
  have more : sector f u < sector f v := by
    apply card_lt_card
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans l⟩,?_⟩
    intro w
    have z := (mem_filter.mp (w (mem_filter.mpr ⟨mem_realZeros n e,b⟩))).2
    exact h.ne ((congrArg (fun x => f.eval x) (le_antisymm a z)).trans e)
  exact more.ne q

def chooseDirection (F : Curve) (θ : ℝ) (j : ℕ) (p x : P) :=
  value F p=0 ∧ (Polynomial.eval) (slope θ p x) (testPoly F p θ)<0 ∧
  sector (testPoly F p θ) (slope θ p x)=j

lemma consecutive (F : Curve) (inj : Set.InjOn (horiz θ) (↑A : Set P)) (j : ℕ) :
    Intervals A (fun _ => θ) (chooseDirection F θ j) := by
  refine ⟨fun _ t _ h q => delta_ne inj t h q.symm,?_⟩
  intro p _ a _ b _ x _ _ _ _ q r u v
  obtain ⟨z,f,t⟩ := q
  change slope θ p a ≤ slope θ p x at u
  change slope θ p x ≤ slope θ p b at v
  have l := le_antisymm ((sector_mono (testPoly F p θ) v).trans_eq r.2.2)
    (t.symm.trans_le (sector_mono _ u))
  exact ⟨z,sector_neg f u (t.trans l.symm),l⟩

lemma separated (h : trueCubic F) (inj : Set.InjOn (horiz θ) (↑A : Set P)) (j : ℕ) :
    free (chooseDirection F θ j) A := by
  intro p u x v l a b
  exact opposite h a.1 b.1 (delta_ne inj u v l) ⟨a.2.1,b.2.1⟩

def centered (θ : ℝ) (t : Triple) := delta θ t.2.1 t.1 * delta θ t.2.1 t.2.2 < 0

lemma active_middle (h : trueCubic F) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    (v : triples A T) (g : t ∈ hits T F) (b : centered θ t) :
    (Polynomial.eval) (slope θ t.2.1 t.1) (testPoly F t.2.1 θ)<0 := by
  obtain ⟨e,x,p,z⟩ := mem_filter.mp g
  obtain ⟨a,q,c,l,_,r,w⟩ := v t e
  have d := delta_ne inj q a l.symm
  have f := delta_ne inj q c r
  rw [test_value]
  apply score_negative (restriction_degree h _ _ _) _ _ _ b (line_scores h _ _ _)
  · rw [along];simpa [coord] using p
  · rw [along,evaluate_at d,x]
  rw [along,same_slope d f w,evaluate_at f,z]

lemma select_middle (h : trueCubic F) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    (v : triples A T) (g : t ∈ hits T F) (b : centered θ t) :
    ∃ j ∈ range 7, chooseDirection F θ j t.2.1 t.1 :=
  ⟨_,mem_range.mpr (Nat.lt_succ_of_le ((sector_bound (testPoly F t.2.1 θ)
    (slope θ t.2.1 t.1)).trans (test_degree h _ _))),
    (mem_filter.mp g).2.2.1,active_middle h inj v g b,rfl⟩

end GreenSecants
end

/- # Rotating a record to put its geometric middle in the pivot role -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSecants

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
open GreenOrders
open GreenSweep (horiz general_view)
variable {A E B S : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s u v w θ : ℝ}
    {F G : Curve} {f g : Polynomial ℝ}

def orbit (T : Finset Triple) := T ∪ (spin T ∪ spin (spin T))

lemma turns (t : Triple) : turn (turn (turn t))=t := rfl

lemma spin_valid (h : triples A T) : triples A (spin T) := by
  intro u g
  obtain ⟨i,r,rfl⟩ := mem_image.mp g
  obtain ⟨x,p,z,f,l,m,w⟩ := h _ r
  refine ⟨p,z,x,m,f.symm,l.symm,?_⟩
  have q : line[ℝ,i.2.1,i.2.2]=line[ℝ,i.1,i.2.1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) w m
  change i.1 ∈ line[ℝ,i.2.1,i.2.2]
  rw [q]
  exact left_mem_affineSpan_pair ..

lemma orbit_valid (h : triples A T) : triples A (orbit T) := by
  intro t g
  rcases mem_union.mp g with p|q
  · exact h t p
  rcases mem_union.mp q with r|s
  · exact spin_valid h t r
  exact spin_valid (spin_valid h) t s

lemma orbit_size (T : Finset Triple) : (orbit T).card ≤ 3*T.card := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add_left (card_union_le ..) _).trans
  rw [spin_card,spin_card,spin_card]
  omega

lemma spin_hit (e : t ∈ hits T F) : turn t ∈ hits (spin T) F := by
  obtain ⟨q,a,b,c⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨mem_image_of_mem _ q,b,c,a⟩

lemma middle_exists {a b c : ℝ} (p : a≠b) (q : a≠c) (r : b≠c) :
    (a-b)*(c-b)<0 ∨ (b-c)*(a-c)<0 ∨ (c-a)*(b-a)<0 := by
  simp only [mul_neg_iff,sub_neg,sub_pos]
  grind

lemma middle_turn (inj : Set.InjOn (horiz θ) (↑A : Set P)) (h : triples A T) (e : t ∈ T) :
    centered θ t ∨ centered θ (turn t) ∨ centered θ (turn (turn t)) := by
  obtain ⟨x,p,z,f,l,m,_⟩ := h t e
  exact middle_exists (fun a => f (inj x p a)) (fun a => l (inj x z a)) (fun a => m (inj p z a))

def middleHits (T : Finset Triple) (F : Curve) (θ : ℝ) :=
  (hits (orbit T) F).filter (centered θ)

lemma choose_rotation (inj : Set.InjOn (horiz θ) (↑A : Set P)) (h : triples A T) :
    hits T F ⊆ orbit (middleHits T F θ) := by
  intro t e
  have sub (V : Finset Triple) (s : V ⊆ orbit T) : hits V F ⊆ hits (orbit T) F :=
    filter_subset_filter _ s
  rcases middle_turn inj h (mem_filter.mp e).1 with r|r|r
  · exact mem_union_left _ (mem_filter.mpr ⟨sub _ subset_union_left e,r⟩)
  · have g : turn t ∈ middleHits T F θ := mem_filter.mpr
      ⟨sub _ (subset_union_left.trans subset_union_right) (spin_hit e),r⟩
    exact mem_union_right _ (mem_union_right _ (mem_image_of_mem turn (mem_image_of_mem turn g)))
  have g : turn (turn t) ∈ middleHits T F θ := mem_filter.mpr
    ⟨sub _ (subset_union_right.trans subset_union_right) (spin_hit (spin_hit e)),r⟩
  exact mem_union_right _ (mem_union_left _ (mem_image_of_mem turn g))

end GreenSecants
end

/- # Angular intervals recover one twenty-first of the triples on one cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSecants

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
open GreenOrders
open GreenSweep (horiz general_view)
variable {A E B S : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s u v w θ : ℝ}
    {F G : Curve} {f g : Polynomial ℝ}

def patch (T : Finset Triple) (F : Curve) (θ : ℝ) (i : ℕ) :=
  (middleHits T F θ).filter fun t => chooseDirection F θ i t.2.1 t.1

lemma patch_count (h : trueCubic F) (inj : Set.InjOn (horiz θ) (↑A : Set P)) (v : triples A T) :
    ∃ i, (hits T F).card ≤ 21*(patch T F θ i).card := by
  obtain ⟨i,_,b⟩ := (range 7).exists_max_image (fun j => (patch T F θ j).card)
    ⟨0,mem_range.mpr (by decide)⟩
  have g : middleHits T F θ ⊆ (range 7).biUnion (patch T F θ) := by
    intro t l
    obtain ⟨x,q⟩ := mem_filter.mp l
    obtain ⟨j,f,r⟩ := select_middle h inj (orbit_valid v) x q
    exact mem_biUnion.mpr ⟨j,f,mem_filter.mpr ⟨l,r⟩⟩
  have cost : (middleHits T F θ).card ≤ 7*(patch T F θ i).card := by
    apply ((card_le_card g).trans card_biUnion_le).trans
    simpa only [smul_eq_mul,card_range] using
      sum_le_card_nsmul (range 7) (fun j => (patch T F θ j).card) _ b
  refine ⟨i,?_⟩
  exact ((card_le_card (choose_rotation (F:=F) inj v)).trans (orbit_size _)).trans
    ((Nat.mul_le_mul_left 3 cost).trans_eq (by ring))

/-- The order on the pencil at each pivot may use a common generic
shear. On a given irreducible cubic, one angular interval at each mark
recovers a constant fraction of the triples with no reciprocal pair. -/
theorem cubic_intervals (h : trueCubic F) (inj : Set.InjOn (horiz θ) (↑A : Set P))
    (v : triples A T) :
    ∃ R : P → P → Prop, Intervals A (fun _ => θ) R ∧ free R A ∧
      ∃ U ⊆ orbit T, (hits T F).card ≤ 21*U.card ∧ respects R U ∧
      ∀ t ∈ U, centered θ t := by
  obtain ⟨i,b⟩ := patch_count h inj v
  refine ⟨_,consecutive F inj i,separated h inj i,patch T F θ i,?_,b,
    fun _ e => (mem_filter.mp e).2,fun _ e => (mem_filter.mp (mem_filter.mp e).1).2⟩
  exact (filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..))

def angularCase : Prop :=
  ∀ k C : ℕ, 0<k → 0<C → ∃ D N : ℕ, 0<D ∧ ∀ {A : Finset P} {T : Finset Triple} {θ : ℝ},
    N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
    Set.InjOn (horiz θ) (↑A : Set P) →
    ∃ R : P → P → Prop, Intervals A (fun _ => θ) R ∧ free R A ∧
      ∃ U ⊆ orbit T, A.card^2 ≤ D*U.card ∧ respects R U ∧ ∀ t ∈ U, centered θ t

theorem angular_of_green (g : type_of% @Green69.green_69) : angularCase := by
  intro k C kp _
  obtain ⟨H,N,p,h⟩ := full_from_green g k C kp
  refine ⟨H*21,N,by positivity,?_⟩
  intro A T θ big cap t den v
  obtain ⟨F,z,l⟩ := h big cap t den
  obtain ⟨R,a,b,U,s,u,m,q⟩ := cubic_intervals z v t
  exact ⟨R,a,b,U,s,(l.trans (Nat.mul_le_mul_left H u)).trans_eq (mul_assoc ..).symm,m,q⟩

end GreenSecants
end

/- # Two angular statements equivalent to the full Green 69 question -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSecants

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
open GreenOrders
open GreenSweep (horiz general_view)
variable {A E B S : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {r s u v w θ : ℝ}
    {F G : Curve} {f g : Polynomial ℝ}
variable {R : P → P → Prop}

/-- A weaker purely angular assertion. The triples can be selected
freely from the set, pivots need not be geometric middles, each cut may
vary and a bounded clique of mutual marks is allowed. -/
def intervalCase : Prop :=
  ∀ k C : ℕ, 0<k → 0<C → ∃ D J N : ℕ, 0<D ∧ ∀ {A : Finset P},
    N ≤ A.card → Green69.AtMostOnLine k A → A.card^2 ≤ C*Green69.numPairsWithThird A →
    ∃ (theta : P → ℝ) (R : P → P → Prop), Intervals A theta R ∧ cliques R A J ∧
      ∃ U : Finset Triple, triples A U ∧ A.card^2 ≤ D*U.card ∧ respects R U

lemma all_bound (A : Finset P) :
    Green69.numPairsWithThird A ≤ (GreenNear.Scene.allTriples A).card := by
  let V := (A ×ˢ A).filter fun p : P × P => p.1 ≠ p.2 ∧
    ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2]
  have s : V ⊆ (GreenNear.Scene.allTriples A).image (fun t => (t.1,t.2.1)) := by
    intro w q
    obtain ⟨e,l,z,f,r,u,t⟩ := mem_filter.mp q
    obtain ⟨x,y⟩ := mem_product.mp e
    exact mem_image.mpr ⟨(w.1,w.2,z),mem_filter.mpr
      ⟨mem_product.mpr ⟨x,mem_product.mpr ⟨y,f⟩⟩,l,r.symm,u.symm,t⟩,rfl⟩
  exact (card_le_card s).trans card_image_le

lemma no_clique (h : free R A) : cliques R A 1 := by
  intro S s u
  exact card_le_one.mpr fun x a y b => by
    by_contra v
    exact h x (s a) y (s b) v (u x a y b v) (u y b x a (Ne.symm v))

theorem weaker (u : angularCase) : intervalCase := by
  intro k C kp cp
  obtain ⟨D,N,p,h⟩ := u k C kp cp
  refine ⟨D,1,N,p,?_⟩
  intro A big cap den
  obtain ⟨θ,v⟩ := general_view A
  have t := GreenNear.Scene.all_valid A
  obtain ⟨R,g,f,W,e,x,r,_⟩ := h big cap t (den.trans (Nat.mul_le_mul_left C (all_bound A))) v
  exact ⟨_,R,g,no_clique f,W,(orbit_valid t).sub e,x,r⟩

lemma capture_size (cap : Green69.AtMostOnLine k A) (t : triples A T) (_v : trueCubic F)
    (l : A.card^2 ≤ K*(hits T F).card) (ap : 0<A.card) :
    A.card ≤ K*extraction k*(zerosIn A F).card := by
  let X := zerosIn A F
  have e : X ⊆ A := filter_subset ..
  have f : Green69.AtMostOnLine k X := fun s b => cap s (b.trans e)
  have p : triples X (hits T F) := by
    intro w h
    obtain ⟨i,x,y,z⟩ := mem_filter.mp h
    obtain ⟨a,b,c,q⟩ := t _ i
    exact ⟨mem_filter.mpr ⟨a,x⟩,mem_filter.mpr ⟨b,y⟩,mem_filter.mpr ⟨c,z⟩,q⟩
  apply Nat.le_of_mul_le_mul_right _ ap
  rw [← sq]
  apply (l.trans (Nat.mul_le_mul_left _ (p.bound f))).trans
  rw [sq,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_left _ (card_le_card e)

theorem crossing_of_intervals (u : intervalCase) : crossingCase := by
  intro k C kp cp
  obtain ⟨D,J,N,d,h⟩ := u k C kp cp
  obtain ⟨K,M,z,g⟩ := clique_capture k D J kp d
  let W := K*extraction k+curveBound k 3+N+M+1
  refine ⟨W,?_⟩
  intro A L o _ den _ _
  by_cases b : N+M+1 ≤ A.card
  · obtain ⟨theta,R,t,f,U,v,l,a⟩ := h (by omega) o.cap
      (den.trans (Nat.mul_le_mul_left _ (table_rich o)))
    obtain ⟨F,q,w⟩ := g (by omega) o.cap v l t a f
    have e : zerosIn A F ⊆ A := filter_subset ..
    have cost := capture_size o.cap v q w (by omega)
    have c := curve_partitions (capped_of_green o.cap) e q.1.ne_zero q.2.le
      (fun _ x => (mem_filter.mp x).2)
    exact ⟨_,e,cost.trans (Nat.mul_le_mul_right _ (by unfold W;omega)),
      c.mono Subset.rfl (by unfold W;omega)⟩
  exact ⟨A,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    bounded_small _ (by unfold W;omega)⟩

theorem interval_equivalent : intervalCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => crossing_equivalent.mp (crossing_of_intervals h),fun g => weaker (angular_of_green g)⟩

theorem angular_equivalent : angularCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun h => interval_equivalent.mp (weaker h),angular_of_green⟩

end GreenSecants
end
