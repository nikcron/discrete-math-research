import HilbertCriterion

/-! # Algebraic correspondences between arbitrary labels in the orchard problem

Choose arbitrary injective labels of a fixed dimension on the second
and third marks. At each center and in either direction, cover the
records by boundedly many pieces. On each piece suppose each coordinate
of one label satisfies a univariate equation with polynomial
coefficients in the other label. Assume bounded degrees and leading
coefficients nonvanishing throughout that piece. The pieces and
coefficients need not agree between directions or between centers.

See GreenBox.both and finite_capture. At fixed line cap and positive
density, one irreducible cubic contains a positive proportion of the
complete records. The proof reduces powers with uniform denominators
and then applies the evaluation rank criterion.
-/

/- # Reduction of powers with a single leading coefficient -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenChanges GreenRecords GreenRect
variable {I ι : Type} [Fintype ι] {A : Finset P} {B S T : Finset I}
    {X Y : P → ι → ℝ} {a b : P} {x y : I → P} {f g : P → ℝ}
    {d m n i j r k J s C : ℕ} {W : Finset Triple}
variable {v : I → ℝ} {l : P → ℝ}

/-- A polynomial of degree r in a scalar with bounded-degree coefficients
in a label. Its leading coefficient is nonzero throughout the sample. -/
def relation (X : P → ι → ℝ) (x : I → P) (v : I → ℝ) (T : Finset I)
    (r d : ℕ) (l : P → ℝ) :=
  l ∈ box X d ∧ (∀ b ∈ T, l (x b) ≠ 0) ∧
  ∃ c : Fin r → P → ℝ, (∀ j, c j ∈ box X d) ∧
    ∀ b ∈ T, l (x b)*v b^r=∑ j : Fin r, c j (x b)*v b^j.val

lemma reduced (hl : l ∈ box X d) (v : I → ℝ) (x : I → P) (T : Finset I)
    (m : ℕ) (h : i < r) :
    ∃ c : Fin r → P → ℝ, (∀ j, c j ∈ box X (m*d)) ∧
      ∀ b ∈ T, l (x b)^m*v b^i=∑ j : Fin r, c j (x b)*v b^j.val := by
  refine ⟨fun j => if j.val=i then l^m else 0,?_,?_⟩
  · intro j
    dsimp only
    split
    · exact pow_mem hl _
    exact Submodule.zero_mem _
  intro b _
  rw [sum_eq_single (⟨i,h⟩ : Fin r)]
  · simp
  · intro j _ n
    simp [show j.val ≠ i from fun p => n (Fin.ext p)]
  simp

lemma relation.powers (rp : 0 < r) (q : relation X x v T r d l) (e : i ≤ m) :
    ∃ c : Fin r → P → ℝ, (∀ j, c j ∈ box X (m*d)) ∧
      ∀ b ∈ T, l (x b)^m*v b^i=∑ j : Fin r, c j (x b)*v b^j.val := by
  obtain ⟨hl,_,f,z,t⟩ := q
  induction m generalizing i with
  | zero => exact reduced hl v x T _ (by omega)
  | succ m ih =>
    by_cases h : i < r
    · exact reduced hl v x T _ h
    have b (j : Fin r) := ih (i:=i-r+j.val) (by omega)
    choose p w g using b
    refine ⟨fun a => ∑ j : Fin r, f j*p j a,?_,?_⟩
    · intro a
      rw [Nat.succ_mul,add_comm]
      exact Submodule.sum_mem _ (fun j _ => mul_mem (z j) (w j a))
    intro a u
    calc
      _ = l (x a)^m * v a^(i-r) * (l (x a)*v a^r) := by
        rw [pow_succ,show v a^i=v a^(i-r)*v a^r from
          by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
        ring
      _ = ∑ j : Fin r, f j (x a)*(l (x a)^m*v a^(i-r+j.val)) := by
        rw [t a u,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      _ = _ := by
        simp only [fun j => g j a u,mul_sum,Finset.sum_apply,Pi.mul_apply,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro k _
        ring

end GreenBox
end

/- # One denominator and a bounded list of monomials for a vector -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenChanges GreenRecords GreenRect
variable {I ι : Type} [Fintype ι] {A : Finset P} {B S T : Finset I}
    {X Y : P → ι → ℝ} {a b : P} {x y : I → P} {f g : P → ℝ}
    {d m n i j r k J s C : ℕ} {W : Finset Triple}
variable {v : I → ℝ} {l : P → ℝ}

def algebraic (X Y : P → ι → ℝ) (x y : I → P) (T : Finset I) (r d : ℕ) :=
  ∀ j, ∃ l, relation X x (fun i => Y (y i) j) T r d l

lemma product_mem {β : Type} (U : Finset β) {p : β → P → ℝ}
    (h : ∀ i, p i ∈ box X m) :
    (∏ i ∈ U, p i) ∈ box X (U.card*m) := by
  induction U using Finset.induction_on with
  | empty => rw [prod_empty]; exact one_mem X _
  | @insert a U g ih =>
    rw [prod_insert g,card_insert_of_notMem g,Nat.succ_mul,add_comm]
    exact mul_mem (h a) ih

def short (Y : P → ι → ℝ) (y : I → P) (u : ι → Fin r) (b : I) :=
  mon Y (fun j => (u j).val) (y b)

lemma algebraic.reduce (rp : 0 < r) (q : algebraic X Y x y T r d) (m : ℕ) :
    ∃ z : I → ℝ, (∀ a ∈ T, z a ≠ 0) ∧
      ∀ e : ι → ℕ, (∀ j, e j ≤ m) →
        ∃ c : (ι → Fin r) → P → ℝ, (∀ j, c j ∈ box X (Fintype.card ι*(m*d))) ∧
          ∀ b ∈ T, z b*mon Y e (y b)=
            ∑ u : ι → Fin r, c u (x b)*short Y y u b := by
  choose L g using q
  refine ⟨fun b => ∏ i, L i (x b)^m,fun b h => prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero m ((g i).2.1 b h)),?_⟩
  intro e h
  have v (j) := (g j).powers rp (h j)
  choose p b t using v
  refine ⟨fun u => ∏ j, p j (u j),?_,?_⟩
  · intro u
    exact product_mem univ (fun j => b j (u j))
  intro i hi
  simp only [mon,← prod_mul_distrib]
  calc
    _ = ∏ j, ∑ k : Fin r, p j k (x i)*Y (y i) j^k.val := by
      exact prod_congr rfl fun j _ => t j i hi
    _ = _ := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro u _
      simp only [short,mon,Finset.prod_apply,prod_mul_distrib]

end GreenBox
end

/- # Changing parameter spaces without increasing the rank -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenChanges GreenRecords GreenRect
variable {I ι : Type} [Fintype ι] {A : Finset P} {B S T : Finset I}
    {X Y : P → ι → ℝ} {a b : P} {x y : I → P} {f g : P → ℝ}
    {d m n i j r k J s C : ℕ} {W : Finset Triple}
variable {v : I → ℝ} {l : P → ℝ}

def pre (x : I → P) : (P → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f i := f (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def expand (X : P → ι → ℝ) (x : I → P) (d : ℕ) :=
  (box X d).map (pre x)

lemma expand_le (X : P → ι → ℝ) (x : I → P) (d : ℕ) (T : Finset I) :
    cost (expand X x d) T ≤ cost (box X d) (T.image x) := by
  let L : (↥(T.image x) → ℝ) →ₗ[ℝ] (↥T → ℝ) :=
    { toFun := fun f i => f ⟨x i,mem_image_of_mem _ i.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have m : onSample (expand X x d) T ≤ (onSample (box X d) (T.image x)).map L := by
    rintro _ ⟨_,⟨g,b,rfl⟩,rfl⟩
    exact ⟨GreenEval.restrict (T.image x) g,⟨g,b,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono m).trans (Submodule.finrank_map_le ..)

lemma scale_rank {V F : Submodule ℝ (I → ℝ)} (u : ∀ a ∈ T, v a ≠ 0)
    (b : S ⊆ T) (h : V ≤ factors F v T) : cost V S ≤ cost F S := by
  obtain ⟨B,w,z,c⟩ := exists_basis V S
  have t : free F B := by
    apply triangular (l:=fun _ => 0) z
    intro i g
    refine ⟨v,u _ (b (w g)),?_⟩
    intro f a
    obtain ⟨r,m,y⟩ := h a
    exact ⟨r,m,fun i t => y _ (b (w (mem_filter.mp t).1))⟩
  exact (c.card w).trans (t.eq.ge.trans (cost_mono le_rfl w))

end GreenBox
end

/- # Bounding joint rank by a constant times one projection rank -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenChanges GreenRecords GreenRect
variable {I ι : Type} [Fintype ι] {A : Finset P} {B S T : Finset I}
    {X Y : P → ι → ℝ} {a b : P} {x y : I → P} {f g : P → ℝ}
    {d m n i j r k J s C : ℕ} {W : Finset Triple}
variable {v : I → ℝ} {l : P → ℝ}

def width (n d m : ℕ) := m+n*(m*d)
def factor (n r d : ℕ) := r^n * (1+n*d)^n

lemma algebraic.bound (q : algebraic X Y x y T r d) (rp : 0 < r) (m : ℕ) :
    ∃ z : I → ℝ, (∀ a ∈ T, z a ≠ 0) ∧
      joint X Y x y m ≤ factors
        (copies (expand X x (width (Fintype.card ι) d m)) (short (r:=r) Y y)) z T := by
  obtain ⟨z,u,h⟩ := q.reduce rp m
  refine ⟨z,u,?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨f,w,g,a,rfl⟩
  let V := expand X x (width (Fintype.card ι) d m)
  let F := factors (copies V (short (r:=r) Y y)) z T
  change (fun i => f (x i)*g (y i)) ∈ F
  induction a using Submodule.span_induction with
  | mem g p =>
    obtain ⟨e,b,rfl⟩ := p
    obtain ⟨c,t,s⟩ := h e b
    let W (j : ι → Fin r) := pre x (f*c j)
    have l (j) : W j ∈ V := ⟨_,mul_mem w (t j),rfl⟩
    refine ⟨∑ j, short Y y j * W j,Submodule.sum_mem _ (fun j _ => mem_copies _ j (l j)),?_⟩
    intro i hi
    rw [mul_left_comm,s i hi,mul_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    change short Y y j i * (f (x i) * c j (x i)) = _
    ring
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact F.zero_mem
  | add g g' _ _ p t =>
    simp only [Pi.add_apply,mul_add]
    exact F.add_mem p t
  | smul a g _ p =>
    simp only [Pi.smul_apply,mul_smul_comm]
    exact F.smul_mem a p

theorem algebraic.distort (q : algebraic X Y x y T r d) (rp : 0 < r) :
    distortion X Y x y T (factor (Fintype.card ι) r d) := by
  intro m _ B b
  obtain ⟨z,n,h⟩ := q.bound rp m
  apply (scale_rank n b h).trans
  apply (copies_le ..).trans
  rw [Fintype.card_fun,Fintype.card_fin,factor,mul_assoc]
  apply Nat.mul_le_mul_left
  apply (expand_le ..).trans
  apply dilate
  unfold width
  linarith only [Nat.zero_le (Fintype.card ι*d)]

end GreenBox
end

/- # Allowing bounded lists of algebraic descriptions at every center -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenChanges GreenRecords GreenRect
variable {I ι : Type} [Fintype ι] {A : Finset P} {B S T : Finset I}
    {X Y : P → ι → ℝ} {a b : P} {x y : I → P} {f g : P → ℝ}
    {d m n i j r k J s C : ℕ} {W : Finset Triple}
variable {v : I → ℝ} {l : P → ℝ}

lemma cost_cover {K : Type} {L : Finset K} (V : Submodule ℝ (I → ℝ)) {Z : K → Finset I}
    (b : S ⊆ L.biUnion Z) (c : ∀ i ∈ L, cost V (Z i) ≤ m) : cost V S ≤ L.card*m := by
  apply (cost_mono le_rfl b).trans
  clear b
  induction L using Finset.induction_on with
  | empty => simp [cost_empty]
  | @insert a L h ih =>
    rw [biUnion_insert,card_insert_of_notMem h,Nat.succ_mul,add_comm,incremental]
    exact Nat.add_le_add (c _ (mem_insert_self ..))
      ((cost_mono (vanish_le ..) Subset.rfl).trans (ih (fun _ q => c _ (mem_insert_of_mem q))))

def pieces (X Y : P → ι → ℝ) (x y : I → P) (T : Finset I) (J r d : ℕ) :=
  ∃ Z : Fin J → Finset I, T ⊆ univ.biUnion Z ∧ ∀ j, algebraic X Y x y (Z j) r d

lemma pieces.distort (q : pieces X Y x y T J r d) (rp : 0 < r) :
    distortion X Y x y T (J*factor (Fintype.card ι) r d) := by
  intro m mp B b
  obtain ⟨Z,h,w⟩ := q
  let R (j) := (Z j) ∩ B
  have v : B ⊆ univ.biUnion R := by
    intro x g
    obtain ⟨j,t,a⟩ := mem_biUnion.mp (h (b g))
    exact mem_biUnion.mpr ⟨j,t,mem_inter.mpr ⟨a,g⟩⟩
  have z (j) (_ : j ∈ (univ : Finset (Fin J))) :
      cost (joint X Y x y m) (R j) ≤ factor (Fintype.card ι) r d * cost (box X m) (B.image x) := by
    apply ((w j).distort rp m mp (R j) inter_subset_left).trans
    exact Nat.mul_le_mul_left _ (cost_mono le_rfl (image_mono _ inter_subset_right))
  simpa only [card_univ,Fintype.card_fin,mul_assoc] using cost_cover _ v z

def both (A : Finset P) (W : Finset Triple) (X Y : P → ι → ℝ) (J r d : ℕ) :=
  Set.InjOn X (↑A : Set P) ∧ Set.InjOn Y (↑A : Set P) ∧
  ∀ a, pieces X Y middle last (leftStar W a) J r d ∧
    pieces Y X last middle (leftStar W a) J r d

theorem finite_capture (k C J r d n : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J)
    (rp : 0 < r) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {W : Finset Triple}
      {ι : Type} [Fintype ι] {X Y : P → ι → ℝ},
      Fintype.card ι=n → N ≤ A.card → Green69.AtMostOnLine k A → triples A W →
      A.card^2 ≤ C*W.card → both A W X Y J r d → richCopy W A.card K := by
  obtain ⟨K,N,z,a⟩ := rank_capture k C (J*factor n r d) n hk hc (by unfold factor;positivity)
  refine ⟨K,N,z,?_⟩
  intro A W ι u X Y e big cap t den h
  subst n
  exact a rfl big cap t den (X:=X) (Y:=Y)
    ⟨h.1,h.2.1,fun v => ⟨(h.2.2 v).1.distort rp,(h.2.2 v).2.distort rp⟩⟩


end GreenBox
end
