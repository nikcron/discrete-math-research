import MarkedPartition

/-! # Counting distinct labels under a projection of simple real roots

Suppose a bounded family of simple roots with bounded fiber sizes carries
labels locally constant off a plane polynomial of degree D. Over a region
where the polynomial is nonzero, assume the admissibility of a root is
also locally constant. The number of labels is O((D+1)²) in the plane
and O(e(D+e+1)) on a nonlinear irreducible curve of degree e, with the
fiber size as a factor. We use maxima over compact superlevel sets and
the planar Bézout inequality. See Branch.open_bound and
Branch.restricted_bound for the two finite forms.
-/

/- # Persistence of a simple real root with extra open conditions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}

lemma crosses_zero {h : ℝ → ℝ} (p : HasDerivAt h v t) (nv : v ≠ 0) (e : h t=0)
    {l u : ℝ} (ht : t ∈ Ioo l u) :
    (∃ i ∈ Ioo l u, h i<0) ∧ (∃ j ∈ Ioo l u, 0<h j) := by
  constructor
  · by_contra! a
    have g : IsLocalMin h t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
      change h t ≤ h z
      rw [e]
      exact a _ hz
    exact nv (g.hasDerivAt_eq_zero p)
  by_contra! a
  have g : IsLocalMax h t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    change h z ≤ h t
    rw [e]
    exact a _ hz
  exact nv (g.hasDerivAt_eq_zero p)

lemma nearby_root {Z : Type} [TopologicalSpace Z] {x : Z}
    {f : Z × ℝ → ℝ} (cont : Continuous f) (zero : f (x,t)=0)
    (der : HasDerivAt (fun r => f (x,r)) v t) (nv : v ≠ 0)
    {M : Z × ℝ → Prop} (localM : ∀ᶠ u in 𝓝 (x,t), M u) :
    ∀ᶠ y in 𝓝 x, ∃ r : ℝ, f (y,r)=0 ∧ M (y,r) := by
  rw [nhds_prod_eq,eventually_prod_iff] at localM
  obtain ⟨p,hp,q,hq,k⟩ := localM
  obtain ⟨l,u,b,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {r | q r} ∈ 𝓝 t from hq)
  obtain ⟨⟨i,hi,neg⟩,j,hj,pos⟩ := crosses_zero der nv zero b
  have lo : ∀ᶠ y in 𝓝 x, f (y,i)<0 :=
    (cont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually (gt_mem_nhds neg)
  have up : ∀ᶠ y in 𝓝 x, 0<f (y,j) :=
    (cont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually (lt_mem_nhds pos)
  filter_upwards [hp,lo,up] with y yp a b
  have cf : Continuous (fun r => f (y,r)) := cont.comp (continuous_const.prodMk continuous_id)
  rcases le_total i j with ij|ji
  · obtain ⟨r,hr,v⟩ := intermediate_value_Icc ij cf.continuousOn ⟨a.le,b.le⟩
    exact ⟨r,v,k yp (s ⟨hi.1.trans_le hr.1,hr.2.trans_lt hj.2⟩)⟩
  obtain ⟨r,hr,v⟩ := intermediate_value_Icc' ji cf.continuousOn ⟨a.le,b.le⟩
  exact ⟨r,v,k yp (s ⟨hj.1.trans_le hr.1,hr.2.trans_lt hi.2⟩)⟩

lemma critical (hx : value F x=0)
    (stop : ∀ᶠ y in 𝓝 x, value F y=0 → y.1 ≤ x.1) : value (down F) x=0 := by
  by_contra n
  have e := nearby_root (x:=x.1) (t:=x.2) (value_cont F) hx (heightAt_deriv ..) n stop
  have q : ∀ᶠ t in 𝓝[>] x.1, x.1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,u,h,z⟩ := (q.and (e.filter_mono nhdsWithin_le_nhds)).exists
  exact ht.not_ge (z h)

end GreenTrace
end

/- # Compact positive levels of a polynomial vanishing at all excluded positions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}

def score (F : Curve) (r : ℝ) :=
  F^2 * (C r - (X 0)^2 - (X 1)^2)

lemma score_value (F : Curve) (r : ℝ) (x : P) :
    value (score F r) x = value F x ^ 2 * (r-x.1^2-x.2^2) := by
  simp [score,value,atPt]

lemma score_bound (F : Curve) (r : ℝ) :
    (score F r).totalDegree ≤ 2*F.totalDegree+2 := by
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add (totalDegree_pow ..)
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_sub ..).trans (by simp)) (by simp)

lemma score_pos {r : ℝ} (a : value F x ≠ 0) (b : x.1^2+x.2^2 < r) :
    0 < value (score F r) x := by
  rw [score_value]
  exact mul_pos (sq_pos_of_ne_zero a) (by linarith)

lemma score_inside {r : ℝ} (p : 0 < value (score F r) x) :
    value F x ≠ 0 ∧ x.1^2+x.2^2 < r := by
  rw [score_value] at p
  have a : value F x ≠ 0 := by intro e;rw [e] at p;norm_num at p
  exact ⟨a,by linarith only [pos_of_mul_pos_right p (sq_nonneg _)]⟩

lemma compact_level (F : Curve) (r : ℝ) (pos : 0 < e) :
    IsCompact {x | e ≤ value (score F r) x} := by
  let b := r+1
  apply (isCompact_Icc (a:=(-b,-b)) (b:=(b,b))).of_isClosed_subset
    (isClosed_le continuous_const (value_cont _))
  intro x hx
  have u := (score_inside (pos.trans_le hx)).2
  have p := sq_nonneg x.1
  have q := sq_nonneg x.2
  have a : -b ≤ x.1 ∧ x.1 ≤ b := by unfold b;constructor <;> nlinarith
  have g : -b ≤ x.2 ∧ x.2 ≤ b := by unfold b;constructor <;> nlinarith
  exact ⟨⟨a.1,g.1⟩,a.2,g.2⟩

lemma score_derivative {r : ℝ} (p : 0 < value (score F r) x) :
    down (score F r) ≠ 0 := by
  intro e
  have diff : Differentiable ℝ (fun t => value (score F r) (x.1,t)) :=
    fun t => (heightAt_deriv ..).differentiableAt
  have der (t) : deriv (fun s => value (score F r) (x.1,s)) t=0 := by
    rw [(heightAt_deriv ..).deriv,e]
    simp [value]
  have eq := is_const_of_deriv_eq_zero diff der (r+1) x.2
  have q : 0 < value (score F r) (x.1,r+1) := eq.symm ▸ p
  have f : x.1^2+(r+1)^2 < r := (score_inside q).2
  nlinarith [sq_nonneg x.1,sq_nonneg (r+1/2)]

end GreenTrace
end

/- # Choosing regular levels without a common polynomial factor -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a b x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}

lemma level_unique (ir : Irreducible G) (a : G ∣ F-C e) (b : G ∣ F-C c) : e=c := by
  by_contra v
  have d : G ∣ C (e-c) := by
    rw [map_sub]
    convert dvd_sub b a using 1
    ring
  exact ir.not_dvd_isUnit ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr v)).map C) d

lemma small_level {W : Finset Curve} (f : ∀ G ∈ W, Irreducible G)
    (F : Curve) (p : 0 < t) :
    ∃ e : ℝ, 0 < e ∧ e < t ∧ ∀ G ∈ W, ¬G ∣ F-C e := by
  let u (G : Curve) : ℝ := if h : ∃ c : ℝ, G ∣ F-C c then h.choose else 0
  obtain ⟨e,he,ne⟩ := (Set.Ioo_infinite p).exists_notMem_finset (W.image u)
  refine ⟨e,he.1,he.2,?_⟩
  intro G g d
  have q : ∃ c : ℝ, G ∣ F-C c := ⟨e,d⟩
  apply ne
  refine mem_image.mpr ⟨G,g,?_⟩
  rw [show u G=q.choose by unfold u;rw [dif_pos q]]
  exact level_unique (f G g) q.choose_spec d

lemma critical_budget {W : Finset Curve} (w : Cover F W)
    (sep : ∀ Q ∈ W, ¬Q ∣ G) (s : ∀ x ∈ S, value F x=0) (v : ∀ x ∈ S, value G x=0) :
    S.card ≤ F.totalDegree*G.totalDegree := by
  have sub : S ⊆ W.biUnion (fun Q => S.filter fun x => value Q x=0) := by
    intro x h
    obtain ⟨Q,q,e⟩ := (w.locus _).mp (s _ h)
    exact mem_biUnion.mpr ⟨Q,q,mem_filter.mpr ⟨h,e⟩⟩
  apply ((card_le_card sub).trans (card_biUnion_le ..)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ w.cost)
  rw [sum_mul]
  apply sum_le_sum
  intro Q q
  exact bezout (w.ir _ q) (sep _ q) (fun _ z => (mem_filter.mp z).2)
    (fun _ z => v _ (mem_filter.mp z).1)

lemma level_degree (F : Curve) (e : ℝ) : (F-C e).totalDegree ≤ F.totalDegree :=
  (totalDegree_sub ..).trans (by simp)

lemma level_value (F : Curve) (e : ℝ) (x : P) : value (F-C e) x=0 ↔ value F x=e := by
  simp [value,sub_eq_zero]

end GreenTrace
end

/- # Bounded overlap of relatively open and relatively closed label sets -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}
variable {V : Finset Y} {p : Y} {r : ℝ}

/-- The support is {G=0, F≠0}. Use G=0 for the two-dimensional case. -/
structure Regions (F G : Curve) (L : Y → Set P) (d : ℕ) : Prop where
  valid : ∀ p x, x ∈ L p → value F x ≠ 0 ∧ value G x = 0
  local_in : ∀ p x, x ∈ L p → ∀ᶠ y in 𝓝 x, value G y=0 → y ∈ L p
  limit : ∀ p x, x ∈ closure (L p) → value F x ≠ 0 → x ∈ L p
  overlap : ∀ x : P, ∀ T : Finset Y, (∀ p ∈ T, x ∈ L p) → T.card ≤ d

variable (b : Regions F G L d)

include b in
lemma shared_level (ne : V.Nonempty) (use : ∀ p ∈ V, (L p).Nonempty) :
    ∃ r t : ℝ, 0 < t ∧ ∀ p ∈ V, ∃ x ∈ L p, t ≤ value (score F r) x := by
  choose! w hw using use
  obtain ⟨i,hi,mx⟩ := exists_max_image V (fun p => (w p).1^2+(w p).2^2) ne
  let r := (w i).1^2+(w i).2^2+1
  have good (p) (hp : p ∈ V) : 0 < value (score F r) (w p) :=
    score_pos (b.valid _ _ (hw _ hp)).1 ((mx _ hp).trans_lt (lt_add_one _))
  obtain ⟨j,hj,mn⟩ := exists_min_image V (fun p => value (score F r) (w p)) ne
  exact ⟨r,_,good _ hj,fun p hp => ⟨_,hw _ hp,mn _ hp⟩⟩

include b in
lemma rightmost (pos : 0 < e) (h : ∃ x ∈ L p, e ≤ value (score F r) x) :
    ∃ x ∈ L p, e ≤ value (score F r) x ∧
      ∀ᶠ y in 𝓝 x, value G y=0 → e ≤ value (score F r) y → y.1 ≤ x.1 := by
  let K := {x | e ≤ value (score F r) x} ∩ closure (L p)
  have compact : IsCompact K := (compact_level F r pos).inter_right isClosed_closure
  obtain ⟨z,hz,a⟩ := h
  have ne : K.Nonempty := ⟨z,a,subset_closure hz⟩
  obtain ⟨x,hx,maximal⟩ := compact.exists_isMaxOn ne continuous_fst.continuousOn
  have t := b.limit _ x hx.2 (score_inside (pos.trans_le hx.1)).1
  refine ⟨x,t,hx.1,?_⟩
  filter_upwards [b.local_in _ _ t] with y hy u v
  exact maximal (show y ∈ K from ⟨v,subset_closure (hy u)⟩)

include b in
lemma count_fibers (u : ∀ p ∈ V, ∃ x ∈ S, x ∈ L p) : V.card ≤ S.card*d := by
  choose! w hw h using u
  apply part_le (f:=w) hw
  intro x _
  apply b.overlap x
  intro p hp
  obtain ⟨v,e⟩ := mem_filter.mp hp
  exact e ▸ h p v

end GreenTrace
end

/- # Bounding the number of labels away from a plane curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}
variable {V : Finset Y} {p : Y} {r : ℝ}

lemma plane_crit (le : e ≤ value F x)
    (stop : ∀ᶠ y in 𝓝 x, e ≤ value F y → y.1 ≤ x.1) :
    value F x=e ∧ value (down F) x=0 := by
  have eq : value F x=e := by
    apply le_antisymm _ le
    by_contra! p
    have q : ∀ᶠ y in 𝓝 x, e<value F y :=
      (value_cont F).continuousAt.eventually (lt_mem_nhds p)
    have h : ∀ᶠ a in 𝓝 x.1, a ≤ x.1 := by
      have f : Continuous (fun t : ℝ => (t,x.2)) := continuous_id.prodMk continuous_const
      filter_upwards [f.continuousAt.eventually (stop.and q)] with a ha
      exact ha.1 ha.2.le
    have z : ∀ᶠ a in 𝓝[>] x.1, x.1<a := self_mem_nhdsWithin
    obtain ⟨a,u,v⟩ := (z.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact u.not_ge v
  refine ⟨eq,?_⟩
  have q : value (down (F-C e)) x=0 := by
    apply critical ((level_value ..).mpr eq)
    filter_upwards [stop] with y hy v
    exact hy ((level_value ..).mp v).ge
  simpa [down] using q

theorem plane_count (b : Regions F 0 L d) (use : ∀ p ∈ V, (L p).Nonempty) :
    V.card ≤ (2*F.totalDegree+2)^2*d := by
  rcases V.eq_empty_or_nonempty with h|ne
  · simp [h]
  obtain ⟨r,t,pos,h⟩ := shared_level b ne use
  obtain ⟨p,hp⟩ := ne
  obtain ⟨x,_,u⟩ := h p hp
  let J := score F r
  have nz : down J ≠ 0 := score_derivative (pos.trans_le u)
  obtain ⟨W,w⟩ := cover nz
  obtain ⟨e,pe,le,good⟩ := small_level w.ir J pos
  obtain ⟨S,bd,test⟩ := finite_budget (fun x => value (down J) x=0 ∧ value (J-C e) x=0)
    ((down J).totalDegree*(J-C e).totalDegree) (fun _ q => critical_budget w good
      (fun _ hx => (q _ hx).1) (fun _ hx => (q _ hx).2))
  have sz : S.card ≤ (2*F.totalDegree+2)^2 := by
    rw [sq]
    exact bd.trans (Nat.mul_le_mul (((down_small (F:=J) le_rfl).trans (Nat.sub_le ..)).trans
      (score_bound ..)) ((level_degree ..).trans (score_bound ..)))
  apply le_trans _ (Nat.mul_le_mul_right d sz)
  apply count_fibers b
  intro p hp
  obtain ⟨x,hx,k⟩ := h _ hp
  obtain ⟨y,hy,a,o⟩ := rightmost (p:=p) (r:=r) b pe ⟨x,hx,le.le.trans k⟩
  obtain ⟨i,j⟩ := plane_crit a (o.mono (fun _ q => q (by simp [value])))
  exact ⟨y,(test y).mp ⟨j,(level_value ..).mpr i⟩,hy⟩

end GreenTrace
end

/- # A degree-product bound for labels on an irreducible curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}
variable {V : Finset Y} {p : Y} {r : ℝ}

lemma curve_crit (le : e ≤ value F x) (onG : value G x=0)
    (stop : ∀ᶠ y in 𝓝 x, value G y=0 → e ≤ value F y → y.1 ≤ x.1) :
    value F x=e ∨ value (down G) x=0 := by
  rcases le.eq_or_lt with q|q
  · exact .inl q.symm
  right
  apply critical onG
  have h : ∀ᶠ y in 𝓝 x, e<value F y :=
    (value_cont F).continuousAt.eventually (lt_mem_nhds q)
  filter_upwards [h,stop] with y hy s v
  exact s v hy.le

theorem curve_count (b : Regions F G L d) (ir : Irreducible G) (high : 2 ≤ G.totalDegree)
    (use : ∀ p ∈ V, (L p).Nonempty) :
    V.card ≤ (G.totalDegree*(2*F.totalDegree+2) + G.totalDegree^2)*d := by
  rcases V.eq_empty_or_nonempty with h|ne
  · simp [h]
  obtain ⟨r,t,pos,h⟩ := shared_level b ne use
  obtain ⟨p,hp⟩ := ne
  obtain ⟨x,hx,_⟩ := h p hp
  let J := score F r
  have nz := down_ne ir high (b.valid _ _ hx).2
  have nd : ¬G ∣ down G := by
    intro w
    have := low_dvd ir.ne_zero nz w
    have := down_small (F:=G) le_rfl
    omega
  obtain ⟨e,pe,le,good⟩ := small_level (W:={G}) (by simpa using ir) J pos
  obtain ⟨B,bd,test⟩ := intersections ir (good _ (mem_singleton_self G))
  obtain ⟨C,cost,crit⟩ := intersections ir nd
  have size : (B ∪ C).card ≤ G.totalDegree*(2*F.totalDegree+2)+G.totalDegree^2 := by
    apply (card_union_le ..).trans
    rw [sq]
    exact Nat.add_le_add (bd.trans (Nat.mul_le_mul_left _
      ((level_degree ..).trans (score_bound ..)))) (cost.trans (Nat.mul_le_mul_left _
        ((down_small (F:=G) le_rfl).trans (Nat.sub_le ..))))
  apply le_trans _ (Nat.mul_le_mul_right d size)
  apply count_fibers b
  intro p hp
  obtain ⟨x,hx,k⟩ := h _ hp
  obtain ⟨y,hy,a,o⟩ := rightmost (p:=p) (r:=r) b pe ⟨x,hx,le.le.trans k⟩
  have onG := (b.valid _ _ hy).2
  refine ⟨y,?_,hy⟩
  rcases curve_crit a onG o with v|v
  · exact mem_union_left _ ((test y).mp ⟨onG,(level_value ..).mpr v⟩)
  exact mem_union_right _ ((crit y).mp ⟨onG,v⟩)


end GreenTrace
end

/- # Projecting a bounded family of simple roots with labels -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}
variable {V : Finset Y} {p : Y} {r : ℝ}
variable {f : P × ℝ → ℝ} {valid : P × ℝ → Prop} {key : P × ℝ → Y} {s : P × ℝ}

def traceSet (F G : Curve) (f : P × ℝ → ℝ) (valid : P × ℝ → Prop)
    (key : P × ℝ → Y) (p : Y) :=
  {x | value F x ≠ 0 ∧ value G x=0 ∧ ∃ t, f (x,t)=0 ∧ valid (x,t) ∧ key (x,t)=p}

def consistent (F G : Curve) (f : P × ℝ → ℝ) (valid : P × ℝ → Prop)
    (key : P × ℝ → Y) :=
  ∀ s : P × ℝ, value G s.1=0 → value F s.1 ≠ 0 → f s=0 →
    ∀ᶠ u in 𝓝 s, value G u.1=0 → f u=0 →
      (valid u ↔ valid s) ∧ (valid s → key u=key s)

structure Branch (F G : Curve) (f : P × ℝ → ℝ) (valid : P × ℝ → Prop)
    (key : P × ℝ → Y) (d : ℕ) : Prop where
  cont : Continuous f
  simple : ∀ s, f s=0 → valid s → ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t => f (s.1,t)) v s.2
  bounded : ∃ r : ℝ, ∀ s, valid s → s.2 ∈ Icc (-r) r
  stable : consistent F G f valid key
  vertical : ∀ x : P, ∀ S : Finset ℝ, (∀ t ∈ S, f (x,t)=0 ∧ valid (x,t)) → S.card ≤ d

variable (b : Branch F G f valid key d)

include b in
lemma Branch.open_trace (hx : x ∈ traceSet F G f valid key p) :
    ∀ᶠ y in 𝓝 x, value G y=0 → y ∈ traceSet F G f valid key p := by
  obtain ⟨nz,g,t,z,u,e⟩ := hx
  obtain ⟨v,nv,hv⟩ := b.simple _ z u
  have a := nearby_root (x:=x) (t:=t) b.cont z hv nv (b.stable _ g nz z)
  filter_upwards [a,(value_cont F).continuousAt.eventually_ne nz] with y q r gy
  obtain ⟨w,zw,l⟩ := q
  exact ⟨r,gy,w,zw,(l gy zw).1.mpr u,((l gy zw).2 u).trans e⟩

include b in
lemma Branch.closed_guard (p : Y) :
    IsClosed {s : P × ℝ | value G s.1=0 ∧ f s=0 ∧
      (value F s.1=0 ∨ valid s ∧ key s=p)} := by
  apply isClosed_iff_frequently.mpr
  intro s h
  have gz : value G s.1=0 :=
    isClosed_iff_frequently.mp
      (isClosed_eq ((value_cont G).comp continuous_fst) continuous_const) _
      (h.mono (fun _ q => q.1))
  have z : f s=0 :=
    isClosed_iff_frequently.mp (isClosed_eq b.cont continuous_const) _
      (h.mono (fun _ q => q.2.1))
  refine ⟨gz,z,or_iff_not_imp_left.mpr ?_⟩
  intro nz
  have t : ∀ᶠ u : P × ℝ in 𝓝 s, value F u.1 ≠ 0 :=
    ((value_cont F).comp continuous_fst).continuousAt.eventually_ne nz
  obtain ⟨u,⟨a,c,l⟩,m,n⟩ := (h.and_eventually (t.and (b.stable s gz nz z))).exists
  obtain ⟨v,e⟩ := l.resolve_left m
  have g := (n a c).1.mp v
  exact ⟨g,((n a c).2 g).symm.trans e⟩

end GreenTrace
end

/- # Closing each projected label set away from the zero locus -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}
variable {V : Finset Y} {p : Y} {r : ℝ}
variable {f : P × ℝ → ℝ} {valid : P × ℝ → Prop} {key : P × ℝ → Y} {s : P × ℝ}

lemma closed_projection {T : Set (P × ℝ)} (h : IsClosed T) (r : ℝ) :
    IsClosed {x | ∃ t ∈ Icc (-r) r, (x,t) ∈ T} := by
  let ψ : P × ↥(Icc (-r) r) → P × ℝ := fun q => (q.1,q.2.val)
  have c : Continuous ψ := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have e : {x | ∃ t ∈ Icc (-r) r, (x,t) ∈ T} = Prod.fst '' (ψ ⁻¹' T) := by
    ext x
    constructor
    · rintro ⟨t,ht,v⟩
      exact ⟨(x,⟨t,ht⟩),v,rfl⟩
    rintro ⟨⟨z,t⟩,v,rfl⟩
    exact ⟨t.val,t.property,v⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (h.preimage c)

variable (b : Branch F G f valid key d)

include b in
lemma Branch.limit (hx : x ∈ closure (traceSet F G f valid key p)) (nz : value F x ≠ 0) :
    x ∈ traceSet F G f valid key p := by
  obtain ⟨r,h⟩ := b.bounded
  have v := closed_projection (b.closed_guard p) r
  have sub : traceSet F G f valid key p ⊆ {x | ∃ t ∈ Icc (-r) r, value G x=0 ∧
      f (x,t)=0 ∧ (value F x=0 ∨ valid (x,t) ∧ key (x,t)=p)} := by
    rintro y ⟨_,q,s,a,u,e⟩
    exact ⟨s,h _ u,q,a,.inr ⟨u,e⟩⟩
  obtain ⟨t,_,g,m,a⟩ := closure_minimal sub v hx
  exact ⟨nz,g,t,m,a.resolve_left nz⟩

include b in
lemma Branch.overlap (x : P) (V : Finset Y) (h : ∀ p ∈ V, x ∈ traceSet F G f valid key p) :
    V.card ≤ d := by
  have q (p) (hp : p ∈ V) := (h _ hp).2.2
  choose! w z v e using q
  have inj : Set.InjOn w (↑V : Set Y) := by
    intro p hp a ha u
    rw [← e _ hp,← e _ ha,u]
  rw [← card_image_of_injOn inj]
  apply b.vertical x
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  exact ⟨z p hp,v p hp⟩

include b in
theorem Branch.regions : Regions F G (traceSet F G f valid key) d :=
  ⟨fun _ _ h => ⟨h.1,h.2.1⟩,fun _ _ => b.open_trace,fun _ _ => b.limit,b.overlap⟩

end GreenTrace
end

/- # Moving a witness off an auxiliary algebraic set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}
variable {V : Finset Y} {p : Y} {r : ℝ}
variable {f : P × ℝ → ℝ} {valid : P × ℝ → Prop} {key : P × ℝ → Y} {s : P × ℝ}

lemma infinite_near {U : Set ℝ} (h : U ∈ 𝓝 t) : U.Infinite := by
  obtain ⟨l,u,b,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact (Set.Ioo_infinite (b.1.trans b.2)).mono s

lemma nearby_nonzero {p : P → Prop} (n : F ≠ 0) (h : ∀ᶠ z in 𝓝 x, p z) :
    ∃ z, p z ∧ value F z ≠ 0 := by
  by_contra v
  obtain ⟨i,j⟩ := x
  rw [nhds_prod_eq,eventually_prod_iff] at h
  obtain ⟨a,ha,b,hb,w⟩ := h
  let S : Fin 2 → Set ℝ := ![{u | a u},{u | b u}]
  have all_inf (u : Fin 2) : (S u).Infinite := by
    fin_cases u
    · exact infinite_near (t:=i) ha
    exact infinite_near (t:=j) hb
  apply n
  apply MvPolynomial.funext_set S all_inf
  intro u hu
  rw [map_zero]
  have z : value F (u 0,u 1)=0 := by
    by_contra g
    exact v ⟨_,w (show a (u 0) from hu 0 (Set.mem_univ _))
      (show b (u 1) from hu 1 (Set.mem_univ _)),g⟩
  have eq : atPt (u 0,u 1)=u := by funext i;fin_cases i <;> rfl
  rwa [value,eq] at z

lemma Branch.perturb (b : Branch F 0 f valid key d) (n : F ≠ 0)
    (z : f s=0) (a : valid s)
    (c : ∀ᶠ w in 𝓝 s, f w=0 → valid w ∧ key w=key s) :
    (traceSet F 0 f valid key (key s)).Nonempty := by
  obtain ⟨v,nv,hv⟩ := b.simple _ z a
  obtain ⟨x,⟨t,h,g⟩,e⟩ := nearby_nonzero n
    (nearby_root (x:=s.1) (t:=s.2) b.cont z hv nv c)
  exact ⟨x,e,by simp [value],t,h,g h⟩

theorem Branch.open_bound (b : Branch F 0 f valid key d) (n : F ≠ 0)
    (S : Finset (P × ℝ)) (h : ∀ s ∈ S, f s=0 ∧ valid s ∧
      ∀ᶠ w in 𝓝 s, f w=0 → valid w ∧ key w=key s) :
    (S.image key).card ≤ (2*F.totalDegree+2)^2*d := by
  apply plane_count b.regions
  intro p hp
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  obtain ⟨z,a,c⟩ := h _ hs
  exact b.perturb n z a c

end GreenTrace
end

/- # Counting a finite matching above one wall component -/

noncomputable section
open scoped Classical
open Finset

namespace GreenTrace

open GreenDivide

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open MvPolynomial
open Filter Topology
open GreenGrid
open Set (Icc Ioo)
variable {A M S : Finset P} {k d r m q n j l u w : ℕ} {a x y z : P}
    {F G H : Curve} {i : Fin 2}
variable {c e t v : ℝ} {Y : Type} {L : Y → Set P}
variable {V : Finset Y} {p : Y} {r : ℝ}
variable {f : P × ℝ → ℝ} {valid : P × ℝ → Prop} {key : P × ℝ → Y} {s : P × ℝ}

theorem Branch.restricted_bound (b : Branch F G f valid key d)
    (ir : Irreducible G) (high : 2 ≤ G.totalDegree) (nd : ¬G ∣ F)
    (S : Finset (P × ℝ)) (inj : Set.InjOn Prod.fst (↑S : Set (P × ℝ)))
    (h : ∀ s ∈ S, value G s.1=0 ∧ f s=0 ∧ valid s) :
    (S.image key).card ≤ (G.totalDegree*(2*F.totalDegree+2)+G.totalDegree^2)*d +
      G.totalDegree*F.totalDegree := by
  let T := S.filter fun s => value F s.1=0
  let U := S.filter fun s => ¬value F s.1=0
  have sm : T.card ≤ G.totalDegree*F.totalDegree := by
    have ts : T ⊆ S := filter_subset ..
    rw [← card_image_of_injOn (inj.mono (show (↑T : Set (P × ℝ)) ⊆ ↑S from ts))]
    apply bezout ir nd
    · intro x hx
      obtain ⟨s,a,rfl⟩ := mem_image.mp hx
      exact (h s (ts a)).1
    intro x hx
    obtain ⟨s,a,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp a).2
  have le : (U.image key).card ≤ (G.totalDegree*(2*F.totalDegree+2)+G.totalDegree^2)*d := by
    apply GreenTrace.curve_count b.regions ir high
    intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨a,u⟩ := mem_filter.mp hs
    obtain ⟨g,z,v⟩ := h _ a
    exact ⟨s.1,u,g,s.2,z,v,rfl⟩
  have sub : S.image key ⊆ U.image key ∪ T.image key := by
    intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    by_cases v : value F s.1=0
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hs,v⟩))
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hs,v⟩))
  exact (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add le (card_image_le.trans sm)))


end GreenTrace
end
