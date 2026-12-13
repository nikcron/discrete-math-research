import PopularPrimes

/-! # Common divisors in one short projection

A divisor of the three homogeneous minors of two primitive rays with
coprime denominators divides the difference of the integer abscissae.
The divisor tail and short-relation bounds therefore operate on the
scale of the abscissa interval, however large the other coordinates.

GreenAxis.AxisChart.cover_bound applies to any set B of marks. To cover
two entries of almost every triple by B it suffices to do so for pairs
with a large common prime in their minors. Both covered entries are
actual marks of the given record.
-/

/- # A common minor divisor implies an abscissa congruence -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

def label (a : Ray) := indexX (readPt a)

lemma AxisChart.bound (h : AxisChart V H k N s) (ha : a ∈ V) : label a < N :=
  h.col.bound _ (mem_image_of_mem _ ha)

lemma AxisChart.eq (h : AxisChart V H k N s) (ha : a ∈ V) : a.x = label a*a.z :=
  nat_abscissa (h.pos _ ha) (h.col.coord _ (mem_image_of_mem _ ha))

lemma AxisChart.inject (h : AxisChart V H k N s) : Set.InjOn label (↑V) :=
  fun _ ha _ hb e => h.inj ha hb (h.col.inj (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) e)

lemma AxisChart.card (h : AxisChart V H k N s) : V.card ≤ N := by
  rw [← card_range N]
  exact card_le_card_of_injOn label (fun _ a => mem_range.mpr (h.bound a)) h.inject

lemma unit_base (pb : primitive b) (e : agree d a b) (cp : a.z.Coprime b.z) :
    d.Coprime b.z := by
  obtain ⟨t,_,_,r⟩ := proportional e pb
  apply Nat.coprime_of_dvd'
  intro p _ q h
  have v := (Int.natCast_dvd_natCast.mpr q).trans (Int.modEq_iff_dvd.mp r)
  have w := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) t
  have u := dvd_sub w v
  rw [sub_sub_cancel] at u
  rw [← cp.gcd_eq_one]
  exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp u) h

lemma AxisChart.congr (h : AxisChart V H k N s) (ha : a ∈ V) (hb : b ∈ V)
    (e : agree d a b) (cp : a.z.Coprime b.z) :
    label a ≡ label b [MOD d] := by
  have c := (unit_base (h.prim _ ha) e.flip cp.symm).mul_right (unit_base (h.prim _ hb) e cp)
  apply Nat.ModEq.cancel_right_of_coprime c
  symm
  rw [Nat.modEq_iff_dvd]
  have z := e.2.1
  unfold GreenHeight.wedge at z
  rw [h.eq ha,h.eq hb] at z
  push_cast at z ⊢
  convert z using 1
  ring

lemma AxisChart.near (h : AxisChart V H k N s) (d : ℕ) (y : ↥V) :
    (univ.filter fun x : ↥V => label x.val ≡ label y.val [MOD d]).card ≤ N/d+1 := by
  rw [← card_range (N/d+1)]
  apply card_le_card_of_injOn (fun a : ↥V => label a.val/d)
  · intro a _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h.bound a.property).le))
  intro a ha b hb e
  exact Subtype.ext (h.inject a.property b.property (GreenGrid.same_residue
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e))

end GreenAxis
end

/- # Divisor domination holds on pairs with coprime denominators -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenSmooth (control mult smooth smooth_tail)
open GreenLattice (weight weight_small weight_nonneg smooth_scale reach start)

def clean (V : Finset Ray) :=
  (pairs V).filter fun z => z.1.val.z.Coprime z.2.val.z

lemma AxisChart.multiplicity (h : AxisChart V H k N s) (d : ℕ) :
    (mult (clean V) size d).card ≤ V.card*(N/d+1) := by
  rw [← Fintype.card_coe V,← card_univ]
  apply part_le (f:=Prod.snd) (fun _ _ => mem_univ _)
  intro y _
  apply le_trans _ (h.near d y)
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    obtain ⟨v,e⟩ := mem_filter.mp ht
    rw [← e]
    obtain ⟨u,m⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨mem_univ _,h.congr t.1.property t.2.property (dvd_content.mp m)
      (mem_filter.mp u).2⟩
  exact fun _ h _ g eq => Prod.ext eq ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)

lemma AxisChart.limit (h : AxisChart V H k N s) (hq : q ∈ clean V) (dv : d ∣ size q) :
    d < N := by
  obtain ⟨n,c⟩ := mem_filter.mp hq
  have t := h.congr q.1.property q.2.property (dvd_content.mp dv) c
  by_contra! e
  exact pairs_mem n (h.inject q.1.property q.2.property
    (GreenSmooth.mod_limit (h.bound q.1.property) (h.bound q.2.property) e t))

lemma AxisChart.domination (h : AxisChart V H k N s) :
    control (clean V) size ↑(2*N*V.card) := by
  intro d dp
  apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℝ)<d)).mpr
  suffices v : (mult (clean V) size d).card*d ≤ 2*N*V.card by exact_mod_cast v
  by_cases t : d ≤ N
  · have m : (N/d+1)*d ≤ 2*N := by
      rw [add_mul,one_mul,two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) t
    apply (Nat.mul_le_mul_right d (h.multiplicity d)).trans
    rw [mul_assoc,mul_comm (2*N)]
    exact Nat.mul_le_mul_left _ m
  have v : mult (clean V) size d=∅ := by
    ext p
    simp only [notMem_empty,iff_false]
    intro hp
    obtain ⟨z,w⟩ := mem_filter.mp hp
    exact t (h.limit z w).le
  simp [v]

def regular (V : Finset Ray) (W Q : ℕ) :=
  (bigPairs V (log (Q+1:ℝ)) ∩ clean V) \ primePairs V W

def gigantic (V : Finset Ray) (W : ℕ) := primePairs V W ∩ clean V

theorem AxisChart.regular_bound (h : AxisChart V H k N s) (hj : 0 < j) :
    2^j*(regular V ((2^j)^100) (reach j)).card ≤ 54*N*V.card := by
  let W := (2^j)^100
  let B := regular V W (reach j)
  have cond (p) (hp : p ∈ B) :
      smooth W (size p) ∧ log (reach j+1:ℝ) ≤ log (size p) := by
    obtain ⟨z,v⟩ := mem_sdiff.mp hp
    obtain ⟨x,y⟩ := mem_filter.mp (mem_inter.mp z).1
    exact ⟨smooth_residual x v,y⟩
  have sub : B ⊆ clean V := sdiff_subset.trans inter_subset_right
  have tail := smooth_tail (fun _ q => h.toChart.pairs_nz (mem_filter.mp q).1)
    (Nat.cast_nonneg _) h.domination (show 0 < W by unfold W;positivity)
    (weight_nonneg j) (weight_small hj) sub cond
  have a := mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg (2^j))
  have b := mul_le_mul_of_nonneg_left (smooth_scale hj)
    (by positivity : (0:ℝ) ≤ (2:ℝ)*N*V.card)
  have v : ((2^j:ℕ):ℝ)*B.card ≤ (54:ℝ)*N*V.card := by
    push_cast at a b ⊢
    linarith only [a,b]
  exact_mod_cast v

end GreenAxis
end

/- # Short relations and content exceptions on the abscissa scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenSmooth (control mult smooth smooth_tail)
open GreenLattice (weight weight_small weight_nonneg smooth_scale reach start)

open OrchardRoots.Energy (lineOf)
open GreenLattice (save energy_start width_bound menu_bound)
variable {B : Finset P} {t : Triple}

def moderate (V : Finset Ray) (W Q : ℕ) :=
  bigPairs V (log (Q+1:ℝ)) \ gigantic V W

lemma moderate_count (V : Finset Ray) (W Q : ℕ) :
    (moderate V W Q).card ≤ (regular V W Q).card+(spoiled V Ray.z).card := by
  let B := moderate V W Q
  have b : B ∩ clean V ⊆ regular V W Q := by
    intro q hq
    obtain ⟨m,c⟩ := mem_inter.mp hq
    obtain ⟨a,t⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,c⟩,fun p => t (mem_inter.mpr ⟨p,c⟩)⟩
  have g : (B \ clean V).card ≤ (spoiled V Ray.z).card := by
    apply card_le_card_of_injOn (fun p : ↥V × ↥V => (p.1.val,p.2.val))
    · intro p hp
      obtain ⟨a,r⟩ := mem_sdiff.mp hp
      have c := (mem_filter.mp (mem_sdiff.mp a).1).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.property,p.2.property⟩,
        fun u => r (mem_filter.mpr ⟨c,u⟩)⟩
    exact fun _ _ _ _ e => Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)
  exact (card_sdiff_add_card_inter B (clean V)).symm.le.trans
    ((Nat.add_le_add g (card_le_card b)).trans (add_comm _ _).le)

theorem AxisChart.moderate_bound (h : AxisChart V H k N s) (hj : 0 < j) (sp : 0 < s)
    (le : s ≤ 2^j) :
    s*(moderate V ((2^j)^100) (reach j)).card ≤ 55*N*V.card := by
  apply (Nat.mul_le_mul_left _ (moderate_count ..)).trans
  rw [mul_add]
  have z := (Nat.mul_le_mul_right _ le).trans (h.regular_bound hj)
  have f := (h.toRare.exceptions sp).trans (show V.card^2 ≤ N*V.card from by
    rw [sq];exact Nat.mul_le_mul_right _ h.card)
  exact (Nat.add_le_add z f).trans (by ring_nf;exact le_rfl)

lemma short_energy (h : generic V v) (s : Chart V H k) (hk : 1 ≤ k)
    (hj : 0 < j) (big : start k j ≤ N) (many : N < 2^j*V.card) :
    2^j*(small V v (reach j)).card ≤ V.card^2 := by
  have e := (energy_start k j).trans_lt (big.trans_lt many)
  have f : 2^(520*(GreenLattice.width k*j^2)^5) < (V.image (shadow v)).card := by
    rw [card_image_of_injOn (h.inj s)]
    exact Nat.lt_of_mul_lt_mul_left e
  have q := GreenPeriods.energy_drop (h.cap s hk) (width_bound k hj) f
  rw [card_image_of_injOn (h.inj s)] at q
  have m : (2^j)^2*(2*reach j+1)^6 ≤ 2^save j := by
    apply le_trans _ (menu_bound hj)
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by positivity : 0 < 2^j)
      (by decide : 2 ≤ 8)).trans (Nat.le_mul_of_pos_right _ (by decide)))
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (small_mass V v (reach j))).trans
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ m).trans
  linarith only [Nat.mul_le_mul_left V.card q.le]


end GreenAxis
end

/- # A bound for records with fewer than two marks in the chosen set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple)
open GreenBlocks GreenRecords
open GreenHeight
variable {V M : Finset Ray} {H N k s p d j W Q : ℕ} {a b : Ray}
    {T U : Finset Triple} {A : Finset P} {v : P} {q : ↥V × ↥V}

open GreenSmooth (control mult smooth smooth_tail)
open GreenLattice (weight weight_small weight_nonneg smooth_scale reach start)

open OrchardRoots.Energy (lineOf)
open GreenLattice (save energy_start width_bound menu_bound)
variable {B : Finset P} {t : Triple}

def few (B : Finset P) (t : Triple) :=
  ¬ (t.1 ∈ B ∧ t.2.1 ∈ B) ∧ ¬ (t.2.1 ∈ B ∧ t.2.2 ∈ B) ∧ ¬ (t.2.2 ∈ B ∧ t.1 ∈ B)

def miss (B : Finset P) (D : Finset (↥V × ↥V)) :=
  D.filter fun q => ¬ (readPt q.1.val ∈ B ∧ readPt q.2.val ∈ B)

lemma pair_missed (x : a ∈ V) (y : b ∈ V) (ne : a ≠ b) (lt : Q < content a b)
    (hm : ¬ (readPt a ∈ B ∧ readPt b ∈ B)) :
    line[ℝ,readPt a,readPt b] ∈ (miss B (bigPairs V (log (Q+1:ℝ)))).image GreenHeight.carrier := by
  let p : ↥V × ↥V := (⟨a,x⟩,⟨b,y⟩)
  have w : p ∈ pairs V := mem_offDiag.mpr
    ⟨mem_univ _,mem_univ _,fun e => ne (congrArg Subtype.val e)⟩
  have v : Q+1 ≤ size p := lt
  exact mem_image.mpr ⟨p,mem_filter.mpr
    ⟨mem_filter.mpr ⟨w,Real.log_le_log (by positivity) (by exact_mod_cast v)⟩,hm⟩,rfl⟩

lemma missed_line (h : generic V v) (s : Chart V H k)
    (g : triples (V.image readPt) T) (ht : t ∈ T) (avoid : few B t) (e : t ∉ small V v Q) :
    lineOf t ∈ (miss B (bigPairs V (log (Q+1:ℝ)))).image GreenHeight.carrier := by
  obtain ⟨x,y,z,xy,xz,yz,col⟩ := g _ ht
  obtain ⟨a,ha,ax⟩ := mem_image.mp x
  obtain ⟨b,hb,by'⟩ := mem_image.mp y
  obtain ⟨c,hc,cz⟩ := mem_image.mp z
  have ab : a ≠ b := by rintro rfl;exact xy (ax.symm.trans by')
  have ac : a ≠ c := by rintro rfl;exact xz (ax.symm.trans cz)
  have bc : b ≠ c := by rintro rfl;exact yz (by'.symm.trans cz)
  by_cases u : Q < content a b
  · have m := pair_missed (B:=B) ha hb ab u (by rw [ax,by'];exact avoid.1)
    rw [ax,by'] at m
    exact m
  by_cases w : Q < content b c
  · have m := pair_missed (B:=B) hb hc bc w (by rw [by',cz];exact avoid.2.1)
    rw [by',cz,affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..)
      col yz] at m
    exact m
  by_cases f : Q < content c a
  · have m := pair_missed (B:=B) hc ha ac.symm f (by rw [cz,ax];exact avoid.2.2)
    rw [cz,ax,affineSpan_pair_eq_of_mem_of_mem_of_ne col (left_mem_affineSpan_pair ..)
      xz.symm] at m
    exact m
  obtain ⟨i,j,l,_,cp,r⟩ := has_relation (s.pos _ ha) (s.pos _ hb) (s.pos _ hc)
    (by rwa [ax,by']) (by rwa [ax,by',cz])
  have si := in_choice (cp.size s hb hc bc r (le_of_not_gt w))
  have sj := in_choice (cp.next.size s hc ha ac.symm r.next (le_of_not_gt f))
  have sl := in_choice (cp.next.next.size s ha hb ab r.next.next (le_of_not_gt u))
  have y := in_allowed h s ha hb hc r
  rw [ax,by',cz] at y
  exact (e (mem_biUnion.mpr ⟨(i,j,l),mem_product.mpr ⟨si,mem_product.mpr ⟨sj,sl⟩⟩,y⟩)).elim

lemma missed_count (h : generic V v) (s : Chart V H k)
    (g : triples (V.image readPt) T) (Q : ℕ) (u : ∀ t ∈ T, few B t) :
    T.card ≤ (small V v Q).card + (miss B (bigPairs V (log (Q+1:ℝ)))).card*k^3 := by
  let D := T \ small V v Q
  have sub : D ⊆ T := sdiff_subset
  have img : D.image lineOf ⊆ (miss B (bigPairs V (log (Q+1:ℝ)))).image GreenHeight.carrier :=
    image_subset_iff.mpr (fun _ q => missed_line h s g (sub q) (u _ (sub q)) (mem_sdiff.mp q).2)
  have b := (triples.lines s.cap (g.sub sub)).trans
    (Nat.mul_le_mul_right _ ((card_le_card img).trans card_image_le))
  exact (show T.card ≤ (small V v Q).card+D.card from by
    unfold D
    have := card_le_card (show T ∩ small V v Q ⊆ small V v Q from inter_subset_right)
    have := card_sdiff_add_card_inter T (small V v Q)
    omega).trans (Nat.add_le_add_left b _)

lemma separate_miss (V : Finset Ray) (W Q : ℕ) (B : Finset P) :
    (miss B (bigPairs V (log (Q+1:ℝ)))).card ≤
      (moderate V W Q).card + (miss B (gigantic V W)).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro t ht
  obtain ⟨b,a⟩ := mem_filter.mp ht
  by_cases h : t ∈ gigantic V W
  · exact mem_union_right _ (mem_filter.mpr ⟨h,a⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨b,h⟩)

theorem AxisChart.cover_bound (h : AxisChart V H k N s) (hk : 0 < k)
    (hj : 0 < j) (sp : 0 < s) (le : s ≤ 2^j) (big : start k j ≤ N)
    (many : N < 2^j*V.card) (g : triples (V.image readPt) T)
    (u : ∀ t ∈ T, few B t) :
    s*T.card ≤ (1+55*k^3)*N*V.card + s*(miss B (gigantic V ((2^j)^100))).card*k^3 := by
  obtain ⟨v,a⟩ := choose_generic V
  have sm := (Nat.mul_le_mul_right _ le).trans
    (short_energy a h.toChart hk hj big many)
  have f : V.card^2 ≤ N*V.card := by rw [sq];exact Nat.mul_le_mul_right _ h.card
  have e := (Nat.mul_le_mul_left s (separate_miss V ((2^j)^100) (reach j) B))
  have z := h.moderate_bound hj sp le
  apply (Nat.mul_le_mul_left s (missed_count a h.toChart g (reach j) u)).trans
  linarith only [sm,f,Nat.mul_le_mul_right (k^3) e,Nat.mul_le_mul_right (k^3) z]

end GreenAxis
end
