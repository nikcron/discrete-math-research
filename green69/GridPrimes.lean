import TwoStars

/-! # Large common prime divisors for pairs of capped grid marks

Use after TwoStars and the preceding files, retaining their credits.
In an N by N integer grid with at most k selected marks per line,
estimate the number of ordered pairs of distinct selected marks whose
two coordinate differences share some prime factor greater than W.
This is one part of a bound on rich triples in the lattice case of
the inverse orchard problem. See prime_pairs for the finite inequality.

First bound the number of capped integer marks on an arbitrary curve,
by counting occupied squares and multiplicities of short displacements.
Second, sample a square array of monomial evaluations. A singular sample
contains a redundant row and is rare by the first bound. Every prime
color occurring on two sampled marks divides the determinant. If a
color can occur on few pairs through a mark, repeat colors are scarce.
-/

/- # Critical points in cells cut off from the boundary -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
open Filter Topology
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}

lemma value_cont (F : Curve) : Continuous (value F) := by
  apply (MvPolynomial.continuous_eval F).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  exact continuous_snd

def rect (a b : P) := Icc a.1 b.1 ×ˢ Icc a.2 b.2

def edges (a b : P) (x : P) :=
  x.1=a.1 ∨ x.1=b.1 ∨ x.2=a.2 ∨ x.2=b.2

def locus (F : Curve) (a b : P) := rect a b ∩ {x | value F x=0}

lemma last_root (ne : (locus F a b).Nonempty) :
    ∃ x ∈ locus F a b, ∀ y ∈ locus F a b, y.1 ≤ x.1 := by
  exact ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (value_cont F) continuous_const)).exists_isMaxOn ne continuous_fst.continuousOn

lemma no_opposite {u v : ℝ} (hu : u ∈ Icc a.2 b.2) (hv : v ∈ Icc a.2 b.2)
    (hx : x.1 ∈ Icc a.1 b.1) (xb : x.1 < b.1)
    (last : ∀ y ∈ locus F a b, y.1 ≤ x.1)
    (neg : value F (x.1,u) < 0) : 0 ≤ value F (x.1,v) → value F (x.1,v)=0 := by
  intro p
  apply le_antisymm _ p
  by_contra! pos
  have lower : ∀ᶠ t in 𝓝[>] x.1, value F (t,u)<0 :=
    ((show Continuous (fun t => value F (t,u)) from
      (value_cont F).comp (continuous_id.prodMk continuous_const)).continuousWithinAt).eventually
        (gt_mem_nhds neg)
  have upper : ∀ᶠ t in 𝓝[>] x.1, 0<value F (t,v) := by
    have d : Continuous (fun t => value F (t,v)) :=
      (value_cont F).comp (continuous_id.prodMk continuous_const)
    exact (d.continuousWithinAt).eventually (lt_mem_nhds pos)
  obtain ⟨t,l,h,z,w⟩ := (lower.and (upper.and
    ((show ∀ᶠ t in 𝓝[>] x.1, x.1 < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds xb).filter_mono nhdsWithin_le_nhds)))).exists
  have c : Continuous (fun s => value F (t,s)) :=
    (value_cont F).comp (continuous_const.prodMk continuous_id)
  have ex : ∃ s ∈ Icc a.2 b.2, value F (t,s)=0 := by
    rcases le_total u v with e|e
    · obtain ⟨s,hs,g⟩ := intermediate_value_Icc e c.continuousOn ⟨l.le,h.le⟩
      exact ⟨s,⟨hu.1.trans hs.1,hs.2.trans hv.2⟩,g⟩
    obtain ⟨s,hs,g⟩ := intermediate_value_Icc' e c.continuousOn ⟨l.le,h.le⟩
    exact ⟨s,⟨hv.1.trans hs.1,hs.2.trans hu.2⟩,g⟩
  obtain ⟨s,hs,g⟩ := ex
  have e : x.1<t := z
  exact e.not_ge (last (t,s) ⟨⟨⟨hx.1.trans e.le,w.le⟩,hs⟩,g⟩)

end GreenGrid
end

/- # Each occupied cell meets a grid line or has a vertical critical point -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
open Filter Topology
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}

lemma cell_exit (ne : (locus F a b).Nonempty) :
    ∃ x ∈ locus F a b, edges a b x ∨ value (down F) x=0 := by
  obtain ⟨x,hx,maximal⟩ := last_root ne
  refine ⟨x,hx,?_⟩
  apply or_iff_not_imp_left.mpr
  intro off
  obtain ⟨⟨u,v⟩,h⟩ := hx
  change value F x=0 at h
  have xb : x.1 < b.1 := u.2.lt_of_ne (fun e => off (.inr (.inl e)))
  have l : a.2 < x.2 := v.1.lt_of_ne (fun e => off (.inr (.inr (.inl e.symm))))
  have r : x.2 < b.2 := v.2.lt_of_ne (fun e => off (.inr (.inr (.inr e))))
  have m := Icc_mem_nhds l r
  by_cases neg : ∃ t ∈ Icc a.2 b.2, value F (x.1,t)<0
  · obtain ⟨t,ht,n⟩ := neg
    have e : IsLocalMax (fun y => value F (x.1,y)) x.2 := by
      filter_upwards [m] with y hy
      change value F (x.1,y) ≤ value F x
      rw [h]
      exact le_of_not_gt fun p => p.ne' (no_opposite ht hy u xb maximal n p.le)
    exact e.hasDerivAt_eq_zero (heightAt_deriv ..)
  push Not at neg
  have e : IsLocalMin (fun y => value F (x.1,y)) x.2 := by
    filter_upwards [m] with y hy
    change value F x ≤ value F (x.1,y)
    rw [h]
    exact neg _ hy
  exact e.hasDerivAt_eq_zero (heightAt_deriv ..)

lemma low_dvd (nf : F ≠ 0) (ng : G ≠ 0) (d : F ∣ G) : F.totalDegree ≤ G.totalDegree := by
  obtain ⟨H,rfl⟩ := d
  rw [MvPolynomial.totalDegree_mul_of_isDomain nf (right_ne_zero_of_mul ng)]
  exact Nat.le_add_right ..

lemma critical_count (ir : Irreducible F) (fd : F.totalDegree ≤ d)
    (hi : 2 ≤ F.totalDegree) (nz : down F ≠ 0)
    (a : ∀ x ∈ U, value F x=0) (b : ∀ x ∈ U, value (down F) x=0) :
    U.card ≤ d*d := by
  have le := down_small (F:=F) le_rfl
  have nd : ¬ F ∣ down F := fun w => by
    have := low_dvd ir.ne_zero nz w
    omega
  exact (bezout ir nd a b).trans (Nat.mul_le_mul fd (by omega))

end GreenGrid
end

/- # A nonlinear irreducible curve cannot repeat along a translation -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}

lemma along_bound (ir : Irreducible F) (hi : 2 ≤ F.totalDegree) (ne : x ≠ y)
    (a : ∀ p ∈ U, value F p=0) (b : ∀ p ∈ U, value (edge x y) p=0) :
    U.card ≤ F.totalDegree := by
  have nd : ¬ F ∣ edge x y := by
    intro w
    have := low_dvd ir.ne_zero (edge_prime ne).ne_zero w
    rw [edge_degree ne] at this
    omega
  simpa only [edge_degree ne,mul_one] using bezout ir nd a b

def step (x v : P) (t : ℕ) := x+(t:ℝ) • v

lemma no_ray (ir : Irreducible F) (hi : 2 ≤ F.totalDegree)
    {v : P} (nv : v ≠ 0) (x : P) (zero : ∀ t, value F (step x v t)=0) : False := by
  have inj : Function.Injective (step x v) := by
    intro i j e
    have m := add_left_cancel (show x+(i:ℝ) • v=x+(j:ℝ) • v from e)
    have h : (i:ℝ)=j := smul_left_injective ℝ nv m
    exact_mod_cast h
  have nz : x ≠ x+v := by simpa using nv
  let Y := (range (F.totalDegree+1)).image (step x v)
  have size : Y.card=F.totalDegree+1 := by unfold Y; rw [card_image_of_injective _ inj,card_range]
  have z (p) (hp : p ∈ Y) : value F p=0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact zero i
  have g (p) (hp : p ∈ Y) : value (edge x (x+v)) p=0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [edge_value]
    simp only [step,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    ring
  have := along_bound ir hi nz z g
  omega

lemma down_ne (ir : Irreducible F) (hi : 2 ≤ F.totalDegree) (hx : value F x=0) :
    down F ≠ 0 := by
  intro e
  have diff : Differentiable ℝ (fun t => value F (x.1,t)) :=
    fun t => (heightAt_deriv ..).differentiableAt
  have der (t) : deriv (fun s => value F (x.1,s)) t=0 := by
    rw [(heightAt_deriv ..).deriv,e]
    simp [value]
  apply no_ray ir hi (v:=(0,1)) (by simp) x
  intro t
  have q := is_const_of_deriv_eq_zero diff der (x.2+t) x.2
  rw [show step x (0,1) t=(x.1,x.2+t) from Prod.ext (by simp [step]) (by simp [step])]
  exact q.trans hx

lemma vertical_bound (ir : Irreducible F) (hi : 2 ≤ F.totalDegree) (c : ℝ)
    (a : ∀ p ∈ U, value F p=0) (b : ∀ p ∈ U, p.1=c) : U.card ≤ F.totalDegree := by
  apply along_bound ir hi (x:=(c,0)) (y:=(c,1)) (by simp) a
  intro p hp
  simp [edge_value,wedge,b p hp]

lemma horizontal_bound (ir : Irreducible F) (hi : 2 ≤ F.totalDegree) (c : ℝ)
    (a : ∀ p ∈ U, value F p=0) (b : ∀ p ∈ U, p.2=c) : U.card ≤ F.totalDegree := by
  apply along_bound ir hi (x:=(0,c)) (y:=(1,c)) (by simp) a
  intro p hp
  simp [edge_value,wedge,b p hp]

end GreenGrid
end

/- # Bounding the multiplicity of each nonzero displacement -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
open MvPolynomial
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}

def move (v : P) (F : Curve) : Curve :=
  bind₁ (fun i => X i+C (atPt v i)) F

lemma move_degree (v : P) (F : Curve) : (move v F).totalDegree ≤ F.totalDegree := by
  let f (i : Fin 2) : Curve := X i+C (atPt v i)
  have s (i) : (f i).totalDegree ≤ 1 := by
    exact (totalDegree_add ..).trans (by simp)
  unfold move
  conv_lhs => rw [F.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro u hu
  rw [bind₁_monomial]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (le_totalDegree hu)
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (u i) (s i))

lemma move_eval (v x : P) (F : Curve) : value (move v F) x=value F (x+v) := by
  unfold move value
  rw [eval,eval₂Hom_bind₁]
  change ((MvPolynomial.eval) (fun i => (MvPolynomial.eval) (atPt x)
    (X i+C (atPt v i))) F) = _
  congr 1
  apply congrArg MvPolynomial.eval
  funext i
  fin_cases i <;> simp [atPt]

lemma shift_bound (ir : Irreducible F) (hi : 2 ≤ F.totalDegree) (fd : F.totalDegree ≤ d)
    {v : P} (nv : v ≠ 0) (a : ∀ x ∈ U, value F x=0) (b : ∀ x ∈ U, value F (x+v)=0) :
    U.card ≤ d*d := by
  rcases U.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have nd : ¬ F ∣ move v F := by
    intro w
    apply no_ray ir hi nv x
    intro t
    induction t with
    | zero => simpa [step] using a x hx
    | succ t ih =>
      have e : step x v (t+1)=step x v t+v := by simp [step,add_smul,add_assoc]
      rw [e,← move_eval]
      exact value_of_dvd w ih
  apply le_trans _ (Nat.mul_le_mul fd ((move_degree v F).trans fd))
  exact bezout ir nd a (fun x hx => by rw [move_eval]; exact b x hx)

lemma pair_bound (ir : Irreducible F) (hi : 2 ≤ F.totalDegree) (fd : F.totalDegree ≤ d)
    (a : ∀ x ∈ U, value F x=0) (B : Finset (P × P)) (sub : B ⊆ U ×ˢ U)
    (ne : ∀ q ∈ B, q.1 ≠ q.2) (V : Finset P) (v : ∀ q ∈ B, q.2-q.1 ∈ V) :
    B.card ≤ V.card*(d*d) := by
  let f (q : P × P) := q.2-q.1
  apply part_le (f:=f) v
  intro w _
  let M := part B f w
  have prop (q) (hq : q ∈ M) : q.1 ∈ U ∧ q.2 ∈ U ∧ q.1+w=q.2 ∧ q.1 ≠ q.2 := by
    obtain ⟨hb,e⟩ := mem_filter.mp hq
    obtain ⟨x,y⟩ := mem_product.mp (sub hb)
    exact ⟨x,y,by rw [← e];exact add_sub_cancel ..,ne _ hb⟩
  have inj : Set.InjOn Prod.fst (↑M : Set (P × P)) := by
    intro p hp q hq h
    exact Prod.ext h (by rw [← (prop _ hp).2.2.1,← (prop _ hq).2.2.1,h])
  change M.card ≤ d*d
  rcases M.eq_empty_or_nonempty with e|⟨t,ht⟩
  · rw [e,card_empty]
    exact Nat.zero_le _
  have nz : w ≠ 0 := by
    intro e
    exact (prop _ ht).2.2.2 (by simpa [e] using (prop _ ht).2.2.1)
  rw [← card_image_of_injOn inj]
  refine shift_bound ir hi fd nz ?_ ?_
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact a _ (prop q hq).1
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  rw [(prop q hq).2.2.1]
  exact a _ (prop q hq).2.1

end GreenGrid
end

/- # Counting occupied squares by grid boundaries and critical values -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}
abbrev Cell := ℕ × ℕ
variable {B : Finset Cell} {q : Cell} {l : ℕ}

def mark (r i : ℕ) : ℝ := (r*i:ℕ)
def lo (r : ℕ) (q : Cell) : P := (mark r q.1,mark r q.2)
def hi (r : ℕ) (q : Cell) : P := (mark r (q.1+1),mark r (q.2+1))

lemma two_bins (hr : 0 < r) (S : Finset ℕ) (w : ℝ)
    (h : ∀ i ∈ S, w ∈ Icc (mark r i) (mark r (i+1))) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]
  let i := S.max' ne
  have a : i ∈ S := S.max'_mem ne
  have sub : S ⊆ {i,i-1} := by
    intro j hj
    have m : j ≤ i := le_max' S j hj
    have le : mark r i ≤ mark r (j+1) := (h i a).1.trans (h j hj).2
    have b : i ≤ j+1 := Nat.le_of_mul_le_mul_left (by unfold mark at le; exact_mod_cast le) hr
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card sub).trans (card_le_two)

lemma overlaps (hr : 0 < r) (e : ∀ q ∈ B, x ∈ rect (lo r q) (hi r q)) : B.card ≤ 4 := by
  have a : (B.image Prod.fst).card ≤ 2 := by
    apply two_bins hr _ x.1
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact (e _ hq).1
  have b : (B.image Prod.snd).card ≤ 2 := by
    apply two_bins hr _ x.2
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact (e _ hq).2
  have s : B ⊆ B.image Prod.fst ×ˢ B.image Prod.snd :=
    fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  apply (card_le_card s).trans
  rw [card_product]
  exact Nat.mul_le_mul a b

def exitCost (d l : ℕ) := 4*((l+1)*d+(l+1)*d+d*d)

lemma count_cells (ir : Irreducible F) (fd : F.totalDegree ≤ d)
    (big : 2 ≤ F.totalDegree) (hr : 0 < r) (size : B ⊆ range l ×ˢ range l)
    (root : ∀ q ∈ B, (locus F (lo r q) (hi r q)).Nonempty) :
    B.card ≤ exitCost d l := by
  rcases B.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  choose! p hp how using fun q h => cell_exit (root q h)
  let W := (range (l+1)).image (mark r)
  have sw : W.card ≤ l+1 := card_image_le.trans (card_range _).le
  let V := B.image p
  let X := V.filter (fun x => x.1 ∈ W)
  let Y := V.filter (fun x => x.2 ∈ W)
  let Z := V.filter fun x => value (down F) x=0
  have zero (x) (hx : x ∈ V) : value F x=0 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact (hp _ hq).2
  have sx : X.card ≤ (l+1)*d := by
    apply le_trans _ (Nat.mul_le_mul_right _ sw)
    apply part_le (f:=Prod.fst) (fun _ z => (mem_filter.mp z).2)
    intro c _
    exact (vertical_bound ir big c (fun _ z => zero _ (mem_filter.mp (mem_filter.mp z).1).1)
      (fun _ z => (mem_filter.mp z).2)).trans fd
  have sy : Y.card ≤ (l+1)*d := by
    apply le_trans _ (Nat.mul_le_mul_right _ sw)
    apply part_le (f:=Prod.snd) (fun _ z => (mem_filter.mp z).2)
    intro c _
    exact (horizontal_bound ir big c (fun _ z => zero _ (mem_filter.mp (mem_filter.mp z).1).1)
      (fun _ z => (mem_filter.mp z).2)).trans fd
  have sz : Z.card ≤ d*d := critical_count ir fd big (down_ne ir big (hp a ha).2)
    (fun _ h => zero _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have cov : V ⊆ X ∪ Y ∪ Z := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    have v : p q ∈ V := mem_image_of_mem _ hq
    have u := mem_product.mp (size hq)
    have mk (j i) (h : j < l) (d : i ≤ j+1) : mark r i ∈ W :=
      mem_image_of_mem _ (mem_range.mpr (by omega))
    have s := mem_range.mp u.1
    have t := mem_range.mp u.2
    rcases how q hq with (e|e|e|e)|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨v,e.symm ▸ mk _ q.1 s (by omega)⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨v,e.symm ▸ mk _ _ s le_rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨v,e.symm ▸ mk _ q.2 t (by omega)⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨v,e.symm ▸ mk _ _ t le_rfl⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨v,e⟩)
  have sv : V.card ≤ (l+1)*d+(l+1)*d+d*d :=
    (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add sx sy)) sz))
  rw [exitCost,mul_comm]
  apply le_trans _ (Nat.mul_le_mul_right _ sv)
  apply part_le_image (f:=p)
  intro q _
  apply overlaps (x:=p q) hr
  intro u hu
  obtain ⟨a,b⟩ := mem_filter.mp hu
  rw [← b]
  exact (hp u a).1

end GreenGrid
end

/- # Integer coordinates and the set of short displacements -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}
variable {l N : ℕ} {S M : Finset Cell}

def pt (i : Cell) : P := (i.1,i.2)

lemma pt_inj : Function.Injective pt := by
  intro i j e
  apply Prod.ext
  · exact_mod_cast (show (i.1:ℝ)=j.1 from congrArg Prod.fst e)
  exact_mod_cast (show (i.2:ℝ)=j.2 from congrArg Prod.snd e)

def cell (r : ℕ) (p : P) : Cell :=
  let v := Function.invFun pt p
  (v.1/r,v.2/r)

lemma cell_pt (r : ℕ) (q : Cell) : cell r (pt q)=(q.1/r,q.2/r) := by
  simp only [cell,Function.leftInverse_invFun pt_inj _]

def grid (N : ℕ) := (range N ×ˢ range N).image pt

lemma cell_size (h : x ∈ grid N) :
    cell r x ∈ range (N/r+1) ×ˢ range (N/r+1) := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  obtain ⟨i,j⟩ := mem_product.mp hq
  rw [cell_pt]
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_range.mp i).le)),mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_range.mp j).le))⟩

lemma grid_interval (hr : 0 < r) (i : ℕ) :
    (i:ℝ) ∈ Icc (mark r (i/r)) (mark r (i/r+1)) := by
  unfold mark
  constructor
  · exact_mod_cast Nat.mul_div_le i r
  have v := Nat.mod_add_div i r
  have m := Nat.mod_lt i hr
  have e : i ≤ r*(i/r+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  exact_mod_cast e

lemma in_cell (h : x ∈ grid N) (hr : 0 < r) :
    x ∈ rect (lo r (cell r x)) (hi r (cell r x)) := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp h
  rw [cell_pt]
  exact ⟨grid_interval hr q.1,grid_interval hr q.2⟩

def signs (r : ℕ) := (range r).image (fun i : ℕ => (i:ℝ)) ∪ (range r).image (fun i : ℕ => -(i:ℝ))

lemma signs_count (r : ℕ) : (signs r).card ≤ 2*r := by
  apply (card_union_le ..).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le)

lemma same_interval {i j : ℕ} (hr : 0 < r) (e : i/r=j/r) :
    (j:ℝ)-i ∈ signs r := by
  have z := Nat.mod_add_div i r
  rw [e] at z
  have p := Nat.mod_add_div j r
  have u := Nat.mod_lt i hr
  have v := Nat.mod_lt j hr
  rcases le_total i j with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨j-i,mem_range.mpr (by omega),Nat.cast_sub h⟩)
  exact mem_union_right _ (mem_image.mpr ⟨i-j,mem_range.mpr (by omega),by rw [Nat.cast_sub h];ring⟩)

lemma displacement (a : x ∈ grid N) (b : y ∈ grid N) (hr : 0 < r)
    (e : cell r x=cell r y) : y-x ∈ signs r ×ˢ signs r := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,rfl⟩ := mem_image.mp b
  rw [cell_pt,cell_pt] at e
  exact mem_product.mpr ⟨same_interval hr (Prod.mk.inj e).1,same_interval hr (Prod.mk.inj e).2⟩

end GreenGrid
end

/- # Counting lattice points on an irreducible plane curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}
variable {l N : ℕ} {S M : Finset Cell}

lemma extra_pairs (U : Finset P) (r : ℕ) :
    ∃ B : Finset (P × P), B ⊆ U ×ˢ U ∧ (∀ t ∈ B, t.1 ≠ t.2 ∧ cell r t.1=cell r t.2) ∧
      U.card ≤ (U.image (cell r)).card+B.card := by
  let V := U.image (cell r)
  have ex (i) (hi : i ∈ V) : ∃ p ∈ U, cell r p=i := mem_image.mp hi
  choose! f hf e using ex
  let S := U \ V.image f
  let g (x : P) := (x,f (cell r x))
  refine ⟨S.image g,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have q := (mem_sdiff.mp hx).1
    exact mem_product.mpr ⟨q,hf _ (mem_image_of_mem _ q)⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨q,n⟩ := mem_sdiff.mp hx
    have v : cell r x ∈ V := mem_image_of_mem _ q
    exact ⟨fun h => n (mem_image.mpr ⟨_,v,h.symm⟩),(e _ v).symm⟩
  have inj : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  rw [card_image_of_injective _ inj]
  have z : U ⊆ V.image f ∪ S := by
    intro x hx
    by_cases q : x ∈ V.image f
    · exact mem_union_left _ q
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,q⟩)
  exact (card_le_card z).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))

def arcCost (N r d : ℕ) := exitCost d (N/r+1)+(2*r)^2*(d*d)

lemma arc_count (ir : Irreducible F) (fd : F.totalDegree ≤ d) (big : 2 ≤ F.totalDegree)
    (hr : 0 < r) (s : U ⊆ grid N) (z : ∀ p ∈ U, value F p=0) :
    U.card ≤ arcCost N r d := by
  let M := U.image (cell r)
  have size : M ⊆ range (N/r+1) ×ˢ range (N/r+1) :=
    image_subset_iff.mpr (fun _ q => cell_size (s q))
  have ok (q) (hq : q ∈ M) : (locus F (lo r q) (hi r q)).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨x,in_cell (s hx) hr,z _ hx⟩
  obtain ⟨B,hb,v,c⟩ := extra_pairs U r
  have w (p) (hp : p ∈ B) : p.2-p.1 ∈ signs r ×ˢ signs r := by
    obtain ⟨x,y⟩ := mem_product.mp (hb hp)
    exact displacement (s x) (s y) hr (v _ hp).2
  have num := pair_bound ir big fd z B hb (fun _ h => (v _ h).1) _ w
  rw [card_product,← sq] at num
  exact c.trans (Nat.add_le_add (count_cells ir fd big hr size ok)
    (num.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (signs_count r) 2))))


end GreenGrid
end

/- # A polynomial bound for lattice marks on curves of arbitrary degree -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
open GreenRect
open MvPolynomial
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}
variable {l N : ℕ} {S M : Finset Cell}

def polyCost (k N r d : ℕ) := d*(2*k+arcCost N r d)

lemma zero_product (A : Finset P) (F G : Curve) :
    zerosIn A (F*G) ⊆ zerosIn A F ∪ zerosIn A G := by
  intro p hp
  obtain ⟨a,b⟩ := mem_filter.mp hp
  rw [value,map_mul,mul_eq_zero] at b
  exact mem_union.mpr (b.imp (fun q => mem_filter.mpr ⟨a,q⟩) (fun q => mem_filter.mpr ⟨a,q⟩))

lemma grid_degree (cap : Capped A k) (s : A ⊆ grid N) (hr : 0 < r)
    (nf : F ≠ 0) (fd : F.totalDegree ≤ d) :
    (zerosIn A F).card ≤ F.totalDegree*(2*k+arcCost N r d) := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit F u =>
    have eq : zerosIn A F=∅ := by
      ext p
      simp only [notMem_empty,iff_false]
      exact fun q => (u.map ((MvPolynomial.eval) (atPt p))).ne_zero (mem_filter.mp q).2
    simp [eq]
  | mul G F ng ir ih =>
    have f := ir.ne_zero
    have z := totalDegree_mul_of_isDomain f ng
    rw [z] at fd ⊢
    rw [Nat.add_mul]
    apply (card_le_card (zero_product A F G)).trans
    apply (card_union_le ..).trans
    apply Nat.add_le_add _ (ih ng (by omega))
    apply le_trans _ (Nat.le_mul_of_pos_left _ (degree_pos f ir.not_isUnit))
    by_cases small : F.totalDegree ≤ 1
    · exact (line_cost cap f small).trans (Nat.le_add_right ..)
    exact (arc_count ir (by omega) (by omega) hr ((filter_subset ..).trans s)
      (fun _ q => (mem_filter.mp q).2)).trans (Nat.le_add_left ..)

/-- A finite form with square side r, usable also for a slowly growing degree. -/
theorem curve_count (cap : Capped A k) (s : A ⊆ grid N) (hr : 0 < r)
    (nf : F ≠ 0) (fd : F.totalDegree ≤ d) :
    (zerosIn A F).card ≤ polyCost k N r d :=
  (grid_degree cap s hr nf fd).trans (Nat.mul_le_mul_right _ fd)


end GreenGrid
end

/- # Single and double resampling on the space of ordered samples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open Function
variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq I] [DecidableEq α]
    {i j : I} {S : Finset (I → α)} {B : Finset (α × α)} {H Z R : ℕ}

def switch {I α : Type} [DecidableEq I] (i : I) (w : (I → α) × α) :=
  (update w.1 i w.2,w.1 i)

lemma switch_twice {I α : Type} [DecidableEq I] (i : I) :
    Involutive (switch (α:=α) i) := by
  rintro ⟨f,x⟩
  simp [switch]

lemma slice_bound (i : I) (S : Finset (I → α))
    (h : ∀ f : I → α, (univ.filter fun a => update f i a ∈ S).card ≤ H) :
    S.card*Fintype.card α ≤ Fintype.card (I → α)*H := by
  let V (f : I → α) := univ.filter fun a => update f i a ∈ S
  have b : (S ×ˢ (univ : Finset α)).card ≤ (bundle univ V).card := by
    refine card_le_card_of_injOn (switch i) ?_ (switch_twice i).injective.injOn
    intro w hw
    apply mem_bundle.mpr
    refine ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact (show (switch i (switch i w)).1 ∈ S from by
      rw [switch_twice i w]
      exact (mem_product.mp hw).1)
  rw [card_product,card_univ,bundle_size] at b
  apply b.trans
  simpa only [smul_eq_mul,card_univ] using sum_le_card_nsmul univ (fun f => (V f).card) H
    (fun f _ => h f)

def changePair {I α : Type} [DecidableEq I] (i j : I) (w : (I → α) × α × α) :=
  (update (update w.1 i w.2.1) j w.2.2,w.1 i,w.1 j)

lemma change_twice {I α : Type} [DecidableEq I] {i j : I} (ne : i ≠ j) :
    Involutive (changePair (α:=α) i j) := by
  rintro ⟨f,x,y⟩
  apply Prod.ext
  · funext a
    by_cases h : a=j
    · simp [changePair,h]
    by_cases g : a=i
    · simp [changePair,g,ne]
    simp [changePair,h,g]
  simp [changePair,ne]

def realized (B : Finset (α × α)) (q : I × I) :=
  univ.filter fun f : I → α => (f q.1,f q.2) ∈ B

lemma pair_average (B : Finset (α × α)) (ne : i ≠ j) :
    Fintype.card (I → α)*B.card ≤ (realized B (i,j)).card*(Fintype.card α)^2 := by
  have v : ((univ : Finset (I → α)) ×ˢ B).card ≤
      (realized B (i,j) ×ˢ (univ : Finset (α × α))).card := by
    refine card_le_card_of_injOn (changePair i j) ?_ (change_twice ne).injective.injOn
    rintro ⟨f,x,y⟩ h
    have m : (x,y) ∈ B := (mem_product.mp h).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [changePair,ne] using m⟩,mem_univ _⟩
  simpa only [card_product,card_univ,Fintype.card_prod,sq] using v

end GreenGrid
end

/- # Collision control when each fixed color has few neighbors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open Function
variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq I] [DecidableEq α]
    {i j : I} {S : Finset (I → α)} {B : Finset (α × α)} {H Z R : ℕ}
    {key : α → α → ℕ} {meet : ℕ → α → α → Prop}

def windows (I : Type) [Fintype I] [DecidableEq I] := (univ : Finset I).offDiag

def markPair {I α : Type} (key : α → α → ℕ) (f : I → α) (q : I × I) := key (f q.1) (f q.2)

def collide (key : α → α → ℕ) (meet : ℕ → α → α → Prop) (q p : I × I) :=
  univ.filter fun f : I → α =>
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.1 ≠ p.2 ∧ markPair key f q ≠ 0 ∧
      meet (markPair key f q) (f p.1) (f p.2)

def collisions (I : Type) [Fintype I] [DecidableEq I] (key : α → α → ℕ)
    (meet : ℕ → α → α → Prop) :=
  (univ : Finset ((I × I) × I × I)).biUnion fun w => collide key meet w.1 w.2

def neighborBound (α : Type) [Fintype α] (meet : ℕ → α → α → Prop) (H : ℕ) :=
  ∀ c, c ≠ 0 → ∀ y, (univ.filter fun x => meet c x y).card ≤ H

lemma single_collision (key : α → α → ℕ) (u : neighborBound α meet H) (q p : I × I) :
    (collide key meet q p).card*Fintype.card α ≤ Fintype.card (I → α)*H := by
  apply slice_bound p.1
  intro f
  let W := univ.filter fun a => update f p.1 a ∈ collide key meet q p
  rcases W.eq_empty_or_nonempty with e|⟨a,ha⟩
  · exact (show W.card ≤ H by simp [e])
  have g (a) (ha : a ∈ W) :
      markPair key f q ≠ 0 ∧ meet (markPair key f q) a (f p.2) := by
    obtain ⟨x,y,z,m,n⟩ := (mem_filter.mp (mem_filter.mp ha).2).2
    simpa only [markPair,update_of_ne x.symm,update_of_ne y.symm,update_self,
      update_of_ne z.symm] using And.intro m n
  exact (card_le_card (show W ⊆ univ.filter (fun x => meet (markPair key f q) x (f p.2))
    from fun b hb => mem_filter.mpr ⟨mem_univ _,(g b hb).2⟩)).trans
      (u _ (g a ha).1 _)

lemma collision_bound (key : α → α → ℕ) (u : neighborBound α meet H) (I : Type)
    [Fintype I] [DecidableEq I] :
    (collisions I key meet).card*Fintype.card α ≤
      (Fintype.card I)^4*(Fintype.card (I → α)*H) := by
  unfold collisions
  apply (Nat.mul_le_mul_right _ (card_biUnion_le ..)).trans
  rw [sum_mul]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun w _ => single_collision key u w.1 w.2))
  rw [card_univ,smul_eq_mul]
  simp only [Fintype.card_prod]
  exact le_of_eq (by ring)

end GreenGrid
end

/- # Injective colors up to reversal outside the collision event -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq I] [DecidableEq α]
    {i j : I} {S : Finset (I → α)} {B : Finset (α × α)} {H Z R : ℕ}
    {key : α → α → ℕ} {meet : ℕ → α → α → Prop}
    {f : I → α} {p q : I × I}

def positive (key : α → α → ℕ) := (univ : Finset (α × α)).filter fun v => key v.1 v.2 ≠ 0

def seen (key : α → α → ℕ) (f : I → α) :=
  (windows I).filter fun q => (f q.1,f q.2) ∈ positive key

def colors (key : α → α → ℕ) (f : I → α) := (seen key f).image (markPair key f)

lemma seen_mem (v : q ∈ seen key f) : q.1 ≠ q.2 ∧ markPair key f q ≠ 0 :=
  ⟨(mem_offDiag.mp (mem_filter.mp v).1).2.2,(mem_filter.mp (mem_filter.mp v).2).2⟩

lemma reversed_pair {I : Type} {q p : I × I} (ne : p.1 ≠ p.2)
    (a : p.1=q.1 ∨ p.1=q.2) (b : p.2=q.1 ∨ p.2=q.2) :
    p=q ∨ p=q.swap := by
  rcases a with x|x <;> rcases b with y|y
  · exact (ne (x.trans y.symm)).elim
  · exact .inl (Prod.ext x y)
  · exact .inr (Prod.ext x y)
  exact (ne (x.trans y.symm)).elim

def respect {α : Type} (key : α → α → ℕ) (meet : ℕ → α → α → Prop) :=
  ∀ a b, key a b ≠ 0 → meet (key a b) a b ∧ meet (key a b) b a

lemma unique_color (rule : respect key meet) (safe : f ∉ collisions I key meet)
    (v : q ∈ seen key f) (w : p ∈ seen key f) (e : markPair key f p=markPair key f q) :
    p=q ∨ p=q.swap := by
  obtain ⟨a,b⟩ := seen_mem w
  have g : meet (markPair key f q) (f p.1) (f p.2) ∧ meet (markPair key f q) (f p.2) (f p.1) := by
    rw [← e]
    exact rule _ _ b
  apply reversed_pair a
  · by_contra! h
    exact safe (mem_biUnion.mpr ⟨(q,p),mem_univ _,mem_filter.mpr
      ⟨mem_univ _,h.1,h.2,a,(seen_mem v).2,g.1⟩⟩)
  by_contra! h
  exact safe (mem_biUnion.mpr ⟨(q,p.swap),mem_univ _,mem_filter.mpr
    ⟨mem_univ _,h.1,h.2,a.symm,(seen_mem v).2,g.2⟩⟩)

lemma seen_bound (rule : respect key meet) (safe : f ∉ collisions I key meet) :
    (seen key f).card ≤ (colors key f).card * 2 := by
  apply part_le_image (f:=markPair key f)
  intro q hq
  apply le_trans _ (card_le_two (a:=q) (b:=q.swap))
  apply card_le_card
  intro p hp
  obtain ⟨v,e⟩ := mem_filter.mp hp
  simpa only [mem_insert,mem_singleton] using unique_color rule safe hq v e

lemma all_seen (key : α → α → ℕ) (f : I → α) : (seen key f).card ≤ (Fintype.card I)^2 := by
  apply (card_le_univ (seen key f)).trans
  rw [Fintype.card_prod,sq]

lemma sum_seen (key : α → α → ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (I → α)*(windows I).card*(positive key).card ≤
      (∑ f : I → α, (seen key f).card)*(Fintype.card α)^2 := by
  have s (q : I × I) (hq : q ∈ windows I) : Fintype.card (I → α)*(positive key).card ≤
      (realized (positive key) q).card*(Fintype.card α)^2 :=
    pair_average (positive key) (mem_offDiag.mp hq).2.2
  have w := sum_le_sum s
  rw [sum_const,smul_eq_mul,← sum_mul] at w
  have a : ∑ q ∈ windows I, (realized (positive key) q).card =
      ∑ f : I → α, (seen key f).card :=
    by
      simp only [realized,seen,card_filter]
      rw [Finset.sum_comm]
  rw [a,← mul_assoc,mul_comm (windows I).card] at w
  exact w

end GreenGrid
end

/- # A finite estimate for the number of colored pairs -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq I] [DecidableEq α]
    {i j : I} {S : Finset (I → α)} {B : Finset (α × α)} {H Z R : ℕ}
    {key : α → α → ℕ} {meet : ℕ → α → α → Prop}

lemma seen_outside (key : α → α → ℕ) (S : Finset (I → α))
    (ok : ∀ f ∉ S, (seen key f).card ≤ R) :
    ∑ f : I → α, (seen key f).card ≤
      S.card*(Fintype.card I)^2+Fintype.card (I → α)*R := by
  have a : ∑ f ∈ S, (seen key f).card ≤ S.card*(Fintype.card I)^2 := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul S (fun f => (seen key f).card)
      ((Fintype.card I)^2) (fun f _ => all_seen key f)
  have b : ∑ f ∈ Sᶜ, (seen key f).card ≤ Fintype.card (I → α)*R := by
    apply le_trans _ (Nat.mul_le_mul_right _ (card_le_univ Sᶜ))
    simpa only [smul_eq_mul] using sum_le_card_nsmul Sᶜ (fun f => (seen key f).card)
      R (fun f h => ok f (mem_compl.mp h))
  rw [← sum_add_sum_compl S]
  exact Nat.add_le_add a b

def loss (m H Z : ℕ) := m*Z + m^4*H

lemma plain_sample {n m a u b z r : ℕ} (p : 0 < a) (q : 2 ≤ m)
    (lo : a*(m*m-m)*b ≤ u*n^2)
    (hi : u*n ≤ a*z*m^2 + a*(m*r)*n) (hn : 0 < n) :
    m*b ≤ 2*z*m*n + 2*r*n^2 := by
  have den : m^2 ≤ 2*(m*m-m) := by
    have e : 2*m ≤ m*m := Nat.mul_le_mul_right _ q
    rw [sq]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos p (show 0 < m by omega)) hn)
  calc
    _ = a*m^2*b*n := by ring
    _ ≤ a*(2*(m*m-m))*b*n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ den))
    _ = 2*(a*(m*m-m)*b)*n := by ring
    _ ≤ 2*(u*n^2)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
    _ = 2*(u*n)*n^2 := by ring
    _ ≤ 2*(a*z*m^2 + a*(m*r)*n)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
    _ = _ := by ring

theorem sampling [Nonempty α] (size : 2 ≤ Fintype.card I)
    (rule : respect key meet) (nearby : neighborBound α meet H)
    (rare : S.card*Fintype.card α ≤ Fintype.card I*(Fintype.card (I → α)*Z))
    (u : ∀ f ∉ S, (colors key f).card ≤ Fintype.card I*R) :
    Fintype.card I*(positive key).card ≤
      2*loss (Fintype.card I) H Z * Fintype.card I * Fintype.card α +
        2*(R*2)*(Fintype.card α)^2 := by
  have low := sum_seen key I
  rw [windows,offDiag_card,card_univ] at low
  let V := S ∪ collisions I key meet
  have take (f) (hf : f ∉ V) : (seen key f).card ≤ Fintype.card I*(R*2) := by
    rw [← mul_assoc]
    exact (seen_bound rule (fun e => hf (mem_union_right _ e))).trans
      (Nat.mul_le_mul_right _ (u _ (fun e => hf (mem_union_left _ e))))
  have v : V.card*Fintype.card α ≤ Fintype.card (I → α)*loss (Fintype.card I) H Z := by
    apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
    rw [add_mul]
    exact (Nat.add_le_add rare (collision_bound key nearby I)).trans (le_of_eq (by unfold loss;ring))
  apply plain_sample Fintype.card_pos size low _ Fintype.card_pos
  apply (Nat.mul_le_mul_right _ (seen_outside key V take)).trans
  rw [add_mul,mul_right_comm V.card]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ v) _

end GreenGrid
end

/- # A singular sample has a redundant row -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open Matrix Function
variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq I] [DecidableEq α]
    {i j : I} {S : Finset (I → α)} {B : Finset (α × α)} {H Z R : ℕ}

def sampleMatrix {I α : Type} (P : α → I → ℝ) (f : I → α) : Matrix I I ℝ :=
  Matrix.of fun i => P (f i)

def redundant (P : α → I → ℝ) (i : I) :=
  univ.filter fun f : I → α =>
    ∃ v : I → ℝ, v i ≠ 0 ∧ (sampleMatrix P f).transpose.mulVec v=0

def defective (P : α → I → ℝ) :=
  univ.filter fun f : I → α => (sampleMatrix P f).det=0

lemma defective_sub (P : α → I → ℝ) :
    defective P ⊆ univ.biUnion (redundant P) := by
  intro f hf
  have g : (sampleMatrix P f).transpose.det=0 :=
    (det_transpose _).trans (mem_filter.mp hf).2
  obtain ⟨v,nz,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr g
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,v,hi,h⟩⟩

omit [Fintype α] [DecidableEq α] in
lemma cut_row (P : α → I → ℝ) (f : I → α) (i : I) :
    ∃ c : I → ℝ, c ≠ 0 ∧ ∀ j, j ≠ i → P (f j) ⬝ᵥ c=0 := by
  let M : Matrix I I ℝ := Matrix.of fun j => if j=i then 0 else P (f j)
  have z : M.det=0 := det_eq_zero_of_row_eq_zero i (by simp [M])
  obtain ⟨c,nz,u⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  refine ⟨c,nz,?_⟩
  intro j ne
  have k := congrFun u j
  simpa only [M,mulVec,of_apply,if_neg ne,Pi.zero_apply] using k

omit [DecidableEq α] in
lemma must_zero (P : α → I → ℝ) (f : I → α) (i : I) (c : I → ℝ)
    (bound : ∀ j, j ≠ i → P (f j) ⬝ᵥ c=0) (a : α) (m : update f i a ∈ redundant P i) :
    P a ⬝ᵥ c=0 := by
  obtain ⟨v,nz,e⟩ := (mem_filter.mp m).2
  let M := sampleMatrix P (update f i a)
  have kill : v ⬝ᵥ (M.mulVec c)=0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,e,zero_dotProduct]
  rw [dotProduct,sum_eq_single i] at kill
  · have u := (mul_eq_zero.mp kill).resolve_left nz
    simpa only [M,mulVec,sampleMatrix,of_apply,update_self] using u
  · intro j _ ne
    simp only [M,mulVec,sampleMatrix,of_apply,update_of_ne ne,bound j ne,mul_zero]
  simp

end GreenGrid
end

/- # Bounding the exceptional samples by hyperplane concentration -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open Matrix Function
variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq I] [DecidableEq α]
    {i j : I} {S : Finset (I → α)} {B : Finset (α × α)} {H Z R : ℕ}

def thin (P : α → I → ℝ) (Z : ℕ) :=
  ∀ c : I → ℝ, c ≠ 0 → (univ.filter fun a : α => P a ⬝ᵥ c=0).card ≤ Z

lemma redundant_bound {P : α → I → ℝ} (p : thin P Z) (i : I) :
    (redundant P i).card * Fintype.card α ≤ Fintype.card (I → α)*Z := by
  apply slice_bound i
  intro f
  obtain ⟨c,nz,v⟩ := cut_row P f i
  apply le_trans _ (p c nz)
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,must_zero P f i c v a (mem_filter.mp ha).2⟩

lemma singular_bound {P : α → I → ℝ} (p : thin P Z) :
    (defective P).card * Fintype.card α ≤ Fintype.card I*(Fintype.card (I → α)*Z) := by
  apply (Nat.mul_le_mul_right _ ((card_le_card (defective_sub P)).trans
    (card_biUnion_le ..))).trans
  rw [sum_mul]
  simpa only [smul_eq_mul,card_univ] using
    sum_le_card_nsmul univ (fun i => (redundant P i).card * Fintype.card α)
      (Fintype.card (I → α)*Z) (fun i _ => redundant_bound p i)


end GreenGrid
end

/- # Monomial evaluation on the integer grid -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks GreenRecords
open OrchardRoots OrchardRoots.Motion
open Set (Icc Ioo)
open MvPolynomial Matrix
variable {A U : Finset P} {F G : Curve} {k d n m r : ℕ} {a b x y : P}
variable {l N : ℕ} {S M : Finset Cell}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos101.erdos_101.R6.H2.R2.H1.R2.H1.R1.H3.lean#L78-L93 (via LTS Wiki)
noncomputable def gridMon {s : ℕ} (j : Fin s × Fin s) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) j.1.val + Finsupp.single (1 : Fin 2) j.2.val

lemma gridMon_apply_zero {s : ℕ} (j : Fin s × Fin s) : gridMon j 0 = j.1.val := by
  simp [gridMon]

lemma gridMon_apply_one {s : ℕ} (j : Fin s × Fin s) : gridMon j 1 = j.2.val := by
  simp [gridMon]

lemma gridMon_injective {s : ℕ} : Function.Injective (gridMon (s := s)) := by
  intro j1 j2 h
  have h0 : j1.1.val = j2.1.val := by
    simpa [gridMon_apply_zero] using congrFun (congrArg DFunLike.coe h) 0
  have h1 : j1.2.val = j2.2.val := by
    simpa [gridMon_apply_one] using congrFun (congrArg DFunLike.coe h) 1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

abbrev Index (d : ℕ) := Fin d × Fin d

def combo (c : Index d → ℝ) : Curve := ∑ j, monomial (gridMon j) (c j)

lemma combo_ne {c : Index d → ℝ} (nz : c ≠ 0) : combo c ≠ 0 := by
  intro e
  apply nz
  funext j
  have g := congrArg (coeff (gridMon j)) e
  simpa only [combo,coeff_sum,coeff_monomial,gridMon_injective.eq_iff,sum_ite_eq',
    mem_univ,if_true,coeff_zero,Pi.zero_apply] using g

lemma combo_degree (c : Index d → ℝ) : (combo c).totalDegree ≤ 2*d := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_monomial_le ..).trans
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two,gridMon_apply_zero,gridMon_apply_one,id_eq,id_eq]
  omega

def powers (d : ℕ) (u : Cell) (j : Index d) : ℤ := (u.1:ℤ)^j.1.val*(u.2:ℤ)^j.2.val

def row (S : Finset Cell) (d : ℕ) (u : ↥S) (j : Index d) : ℝ := powers d u.val j

lemma combo_eval (c : Index d → ℝ) (u : ↥S) :
    value (combo c) (pt u.val)=row S d u ⬝ᵥ c := by
  rw [value,combo,map_sum,dotProduct]
  apply sum_congr rfl
  intro j _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
    gridMon_apply_zero,gridMon_apply_one]
  simp [row,powers,pt,atPt,mul_comm]

lemma row_thin (s : S ⊆ range N ×ˢ range N) (cap : Capped (S.image pt) k)
    (hr : 0 < r) (d : ℕ) : thin (row S d) (polyCost k N r (2*d)) := by
  intro c nz
  have m : S.image pt ⊆ grid N := image_mono _ s
  apply le_trans _ (curve_count cap m hr (combo_ne nz) (combo_degree c))
  apply card_le_card_of_injOn (fun u : ↥S => pt u.val)
  · intro u hu
    exact mem_filter.mpr ⟨mem_image_of_mem pt u.property,
      (combo_eval c u).trans (mem_filter.mp hu).2⟩
  exact (pt_inj.comp Subtype.val_injective).injOn


end GreenGrid
end

/- # Prime divisors of a bounded integer evaluation determinant -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {D d k N r m W H : ℕ}
    {M : Matrix I I ℤ} {S : Finset Cell}

lemma det_size (h : ∀ i j, |M i j| ≤ (D:ℤ)) :
    M.det.natAbs ≤ (Fintype.card I).factorial*D^Fintype.card I := by
  let m := Fintype.card I
  have b : |M.det| ≤ (m.factorial:ℤ)*(D:ℤ)^m := by
    rw [Matrix.det_apply']
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ _ : Equiv.Perm I, (D:ℤ)^m)
    · apply sum_le_sum
      intro σ _
      have u : |(↑(Equiv.Perm.sign σ) : ℤ)|=1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with z|z <;> simp [z]
      rw [abs_mul,abs_prod]
      norm_cast
      rw [u,one_mul]
      apply le_trans (b:=∏ _ : I, (D:ℤ))
      · exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => h _ _)
      rw [prod_const,card_univ,Nat.cast_pow]
    rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
  exact_mod_cast (show (M.det.natAbs:ℤ) ≤ _ by rw [Int.natCast_natAbs];exact b :
    (M.det.natAbs:ℤ) ≤ (m.factorial:ℤ)*(D:ℤ)^m)

lemma factor_bound (N : ℕ) (nz : 0 < N) : 2^N.primeFactors.card ≤ N :=
  (pow_card_le_prod _ (fun x => x) 2
    (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
      (Nat.le_of_dvd nz (Nat.prod_primeFactors_dvd N))

def bits (m D : ℕ) := Nat.clog 2 m + Nat.clog 2 D

lemma exponent (m D : ℕ) : m.factorial*D^m ≤ 2^(m*bits m D) := by
  rw [bits,mul_comm m (_+_),pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow _).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) m) _))
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) D) _)

lemma determinant_colors (h : ∀ i j, |M i j| ≤ (D:ℤ)) (nz : M.det ≠ 0)
    (Q : Finset ℕ) (rule : ∀ p ∈ Q, Nat.Prime p ∧ (p:ℤ) ∣ M.det) :
    Q.card ≤ Fintype.card I * bits (Fintype.card I) D := by
  have z : M.det.natAbs ≠ 0 := by simpa using nz
  have s : Q ⊆ M.det.natAbs.primeFactors := by
    intro p hp
    obtain ⟨a,b⟩ := rule _ hp
    exact Nat.mem_primeFactors.mpr ⟨a,Int.natCast_dvd.mp b,z⟩
  apply (card_le_card s).trans
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((factor_bound _ (Nat.pos_of_ne_zero z)).trans ((det_size h).trans (exponent ..)))

end GreenGrid
end

/- # Every prime collision produces a determinant factor -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open Matrix OrchardRoots
variable {S : Finset Cell} {d N r k W m : ℕ} {u v : Cell}
    {key : ↥S → ↥S → ℕ} {f : Index d → ↥S}

def residues (p : ℕ) (u v : Cell) :=
  u.1 ≡ v.1 [MOD p] ∧ u.2 ≡ v.2 [MOD p]

def tags (S : Finset Cell) (W : ℕ) (key : ↥S → ↥S → ℕ) :=
  ∀ a b, key a b ≠ 0 → Nat.Prime (key a b) ∧ W < key a b ∧ residues (key a b) a.val b.val

def evalMatrix (f : Index d → ↥S) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of (fun i j => powers d (f i).val j)

lemma eval_nonsingular (ok : f ∉ defective (row S d)) : (evalMatrix f).det ≠ 0 := by
  intro e
  apply ok
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have v := congrArg (Int.castRingHom ℝ) e
  rw [RingHom.map_det,map_zero] at v
  exact v

lemma eval_small (s : S ⊆ range N ×ˢ range N) (f : Index d → ↥S) (i j) :
    |evalMatrix f i j| ≤ ((N+1:ℕ)^(2*d) : ℕ) := by
  obtain ⟨a,b⟩ := mem_product.mp (s (f i).property)
  have u : (f i).val.1 ≤ N+1 := by have := mem_range.mp a;omega
  have v : (f i).val.2 ≤ N+1 := by have := mem_range.mp b;omega
  have a' : (f i).val.1^j.1.val ≤ (N+1)^d :=
    (Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right (by omega) j.1.isLt.le)
  have b' : (f i).val.2^j.2.val ≤ (N+1)^d :=
    (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right (by omega) j.2.isLt.le)
  have z : (f i).val.1^j.1.val*(f i).val.2^j.2.val ≤ (N+1)^(2*d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul a' b'
  change |((f i).val.1:ℤ)^j.1.val*((f i).val.2:ℤ)^j.2.val| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast z

lemma residue_dvd {p : ℕ} {i j : Index d} (ne : i ≠ j)
    (a : residues p (f i).val (f j).val) : (p:ℤ) ∣ (evalMatrix f).det := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  change (Int.castRingHom (ZMod p)) (evalMatrix f).det=0
  rw [RingHom.map_det]
  apply Matrix.det_zero_of_row_eq ne
  funext t
  change (powers d (f i).val t : ZMod p) = (powers d (f j).val t : ZMod p)
  unfold powers
  push_cast
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr a.1,(ZMod.natCast_eq_natCast_iff ..).mpr a.2]

lemma colors_bound (h : tags S W key) (s : S ⊆ range N ×ˢ range N)
    (ok : f ∉ defective (row S d)) :
    (colors key f).card ≤ Fintype.card (Index d)*bits (Fintype.card (Index d)) ((N+1)^(2*d)) := by
  apply determinant_colors (eval_small s f) (eval_nonsingular ok)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨ne,nz⟩ := seen_mem hq
  obtain ⟨pr,_,m⟩ := h (f q.1) (f q.2) nz
  exact ⟨pr,residue_dvd ne m⟩

end GreenGrid
end

/- # Neighborhood sizes modulo a common prime -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open OrchardRoots
variable {S : Finset Cell} {d N r k W m : ℕ} {u v : Cell}
    {key : ↥S → ↥S → ℕ} {f : Index d → ↥S}

def close (S : Finset Cell) (W p : ℕ) (u v : ↥S) :=
  W < p ∧ residues p u.val v.val

lemma tags.respects (h : tags S W key) : respect key (close S W) := by
  intro a b nz
  obtain ⟨_,lt,e,v⟩ := h a b nz
  exact ⟨⟨lt,e,v⟩,lt,e.symm,v.symm⟩

lemma column_size {U : Finset ↥S} (cap : Capped (S.image pt) k)
    (same : ∀ a ∈ U, ∀ b ∈ U, a.val.1=b.val.1) : U.card ≤ k := by
  let f (a : ↥S) := pt a.val
  have inj : Function.Injective f := pt_inj.comp Subtype.val_injective
  rw [← card_image_of_injective U inj]
  refine same_x cap (image_subset_iff.mpr (fun a _ => mem_image_of_mem pt a.property)) ?_
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact congrArg (fun t : ℕ => (t:ℝ)) (same _ ha _ hb)

lemma same_residue {p a b : ℕ} (e : a ≡ b [MOD p]) (q : a/p=b/p) : a=b := by
  have u := Nat.mod_add_div a p
  rw [q,show a%p=b%p from e] at u
  exact u.symm.trans (Nat.mod_add_div b p)

lemma residue_size {p : ℕ} (s : S ⊆ range N ×ˢ range N) (cap : Capped (S.image pt) k)
    (y : ↥S) :
    (univ.filter fun x : ↥S => residues p x.val y.val).card ≤ (N/p+1)*k := by
  rw [← card_range (N/p+1)]
  apply part_le (f:=fun a : ↥S => a.val.1/p)
  · intro a _
    have lt := mem_range.mp (mem_product.mp (s a.property)).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le))
  intro i _
  apply column_size cap
  intro a ha b hb
  obtain ⟨u,v⟩ := mem_filter.mp ha
  obtain ⟨w,z⟩ := mem_filter.mp hb
  exact same_residue ((mem_filter.mp u).2.1.trans (mem_filter.mp w).2.1.symm) (v.trans z.symm)

lemma near_count (s : S ⊆ range N ×ˢ range N) (cap : Capped (S.image pt) k) (W : ℕ) :
    neighborBound ↥S (close S W) ((N/(W+1)+1)*k) := by
  intro p _ y
  by_cases a : W < p
  · have u := residue_size (p:=p) s cap y
    apply le_trans _ (Nat.mul_le_mul_right k (Nat.add_le_add_right
      (Nat.div_le_div_left a (Nat.succ_pos W)) 1))
    exact (card_le_card (show (univ.filter fun x => close S W p x y) ⊆
      (univ.filter fun x : ↥S => residues p x.val y.val) from
        fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩)).trans u
  have e : (univ.filter fun x => close S W p x y)=∅ := by
    ext x
    simp [close,a]
  rw [e,card_empty]
  exact Nat.zero_le _

end GreenGrid
end

/- # A determinant estimate for pairs agreeing modulo any large prime -/

noncomputable section
open scoped Classical
open Finset

namespace GreenGrid

open GreenBlocks
open OrchardRoots
variable {S : Finset Cell} {d N r k W m : ℕ} {u v : Cell}
    {key : ↥S → ↥S → ℕ} {f : Index d → ↥S}

def hasLarge (W : ℕ) (u v : Cell) :=
  u ≠ v ∧ ∃ p : ℕ, Nat.Prime p ∧ W < p ∧ residues p u v

def primePairs (S : Finset Cell) (W : ℕ) :=
  (univ : Finset (↥S × ↥S)).filter fun q => hasLarge W q.1.val q.2.val

lemma assigned (S : Finset Cell) (W : ℕ) :
    ∃ key : ↥S → ↥S → ℕ, tags S W key ∧ positive key = primePairs S W := by
  let k (a b : ↥S) := if h : hasLarge W a.val b.val then h.2.choose else 0
  refine ⟨k,?_,?_⟩
  · intro a b nz
    by_cases h : hasLarge W a.val b.val
    · simp only [k,dif_pos h]
      exact h.2.choose_spec
    exact (nz (dif_neg h)).elim
  ext q
  simp only [positive,primePairs,mem_filter,mem_univ,true_and]
  by_cases h : hasLarge W q.1.val q.2.val
  · rw [iff_true_intro h]
    simp only [k,dif_pos h,iff_true]
    exact h.2.choose_spec.1.ne_zero
  simp [k,h]

def primeCost (k N r d W : ℕ) :=
  loss (d^2) ((N/(W+1)+1)*k) (polyCost k N r (2*d))

def bitCost (N d : ℕ) := bits (d^2) ((N+1)^(2*d))

/-- The left side counts ordered pairs sharing both residues for some
prime strictly above W. The prime is allowed to vary with the pair. -/
theorem prime_pairs (s : S ⊆ range N ×ˢ range N) (cap : Capped (S.image pt) k)
    (hr : 0 < r) (hd : 2 ≤ d) (W : ℕ) :
    d^2 * (primePairs S W).card ≤
      2*primeCost k N r d W*d^2*S.card + 2*(bitCost N d*2)*S.card^2 := by
  rcases S.eq_empty_or_nonempty with h|ne
  · have e : primePairs S W = ∅ := by
      ext t
      exact iff_of_false (fun _ => ((Finset.nonempty_iff_ne_empty.mp ⟨_,t.1.property⟩) h)) (notMem_empty _)
    simp [e]
  have _ : Nonempty ↥S := ne.to_subtype
  obtain ⟨q,h,e⟩ := assigned S W
  have count : Fintype.card (Index d)=d^2 := by simp [Index,sq]
  have b : 2 ≤ Fintype.card (Index d) := by rw [count]; nlinarith
  have z := sampling b h.respects (near_count s cap W) (singular_bound (row_thin s cap hr d))
    (fun f hf => colors_bound h s hf)
  rw [count,e,Fintype.card_coe] at z
  exact z


end GreenGrid
end
