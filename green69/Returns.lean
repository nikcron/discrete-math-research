import Layers

/-! # Two algebraic endpoints and arbitrary changes of coordinates

This extends GreenBlocks in Layers.lean. Main results appear as
two_curves, one_scale, moves_cubic, quiet_alternative and quiet_equivalent.
The latter reduces the original Green 69 target to a case with arbitrarily
few nonidentity returns in its three orientations. No proof of quietCase
is asserted.
-/

/- # Vertical derivative data over plane curves -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

def down (F : Curve) : Curve := pderiv 1 F

-- The support step follows the private degree lemma of @julianibarz as adapted in OrchardRoots.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8190-L8215
lemma down_small {F : Curve} {n : ℕ} (h : F.totalDegree ≤ n) :
    (down F).totalDegree ≤ n-1 := by
  apply Finset.sup_le_iff.mpr
  intro m hm
  have e := mem_support_iff.mp hm
  unfold down at e
  rw [coeff_pderiv] at e
  have b : m+Finsupp.single 1 1 ∈ F.support :=
    mem_support_iff.mpr (fun z => e (by rw [z,zero_mul]))
  have t := (MvPolynomial.le_totalDegree b).trans h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at t
  simp at t
  exact Nat.le_sub_one_of_lt t

def jet (F : Curve) : ℕ → Curve
  | 0 => F
  | i+1 => jet (down F) i

lemma jet_small {F : Curve} {d : ℕ} (hd : F.totalDegree ≤ d) (i : ℕ) :
    (jet F i).totalDegree ≤ d := by
  induction i generalizing F with
  | zero => exact hd
  | succ i ih => exact ih ((down_small hd).trans (Nat.sub_le ..))

def heightAt (F : Curve) (x : ℝ) : ℝ → ℝ := fun y => value F (x,y)

lemma heightAt_deriv (F : Curve) (x y : ℝ) :
    HasDerivAt (fun t => value F (x,t)) (value (down F) (x,y)) y := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simpa [value,down] using hasDerivAt_const y a
  | add p q hp hq =>
    simpa [value,down,Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have hv : HasDerivAt (fun t => value (X i) (x,t)) (value (down (X i)) (x,y)) y := by
      fin_cases i
      · simpa [value,atPt,down,pderiv_X,Pi.single_apply] using hasDerivAt_const y x
      · simpa [value,atPt,down,pderiv_X,Pi.single_apply] using hasDerivAt_id' y
    simpa [value,down,Derivation.leibniz,Pi.mul_def,smul_eq_mul,add_comm,mul_comm]
      using hp.mul hv

abbrev Signature (d : ℕ) := Fin (d+1) → SignType

def signature (F : Curve) (d : ℕ) (p : P) : Signature d :=
  fun i => SignType.sign (value (jet F i.val) p)

lemma signature_down {F : Curve} {d : ℕ} {p q : P}
    (h : signature F (d+1) p = signature F (d+1) q) :
    signature (down F) d p = signature (down F) d q := by
  funext i
  exact congrFun h i.succ

lemma signature_top {F : Curve} {d : ℕ} {p q : P}
    (h : signature F d p = signature F d q) :
    SignType.sign (value F p) = SignType.sign (value F q) :=
  congrFun h 0

end GreenBlocks
end

/- # Thom sign data cannot reverse a strict comparison at a root -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

variable {F : Curve} {n : ℕ} {u v a b c d : ℝ}

def ss (F : Curve) (x y : ℝ) := SignType.sign (heightAt F x y)

lemma ss_mono {r : SignType} (hr : 0 ≤ r) (s : ∀ t ∈ Icc a b, ss (down F) u t=r) :
    MonotoneOn (ss F u) (Icc a b) := by
  have der (t : ℝ) : HasDerivAt (heightAt F u) (heightAt (down F) u t) t :=
    heightAt_deriv ..
  have h : MonotoneOn (heightAt F u) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(der x).deriv]
    exact sign_nonneg_iff.mp (hr.trans (s x (interior_subset hx)).ge)
  exact fun _ hx _ hy e => SignType.sign.monotone (h hx hy e)

lemma ss_anti {r : SignType} (hr : r ≤ 0) (s : ∀ t ∈ Icc a b, ss (down F) u t=r) :
    AntitoneOn (ss F u) (Icc a b) := by
  have der (t : ℝ) : HasDerivAt (heightAt F u) (heightAt (down F) u t) t :=
    heightAt_deriv ..
  have h : AntitoneOn (heightAt F u) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(der x).deriv]
    exact sign_nonpos_iff.mp ((s x (interior_subset hx)).le.trans hr)
  exact fun _ hx _ hy e => SignType.sign.monotone (h hx hy e)

lemma same_interval {f : ℝ → SignType} (e : a ≤ b) (h : f a=f b)
    (m : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    ∀ x ∈ Icc a b, f x=f a := by
  intro x hx
  rcases m with i|i
  · exact le_antisymm ((i hx ⟨e,le_rfl⟩ hx.2).trans h.ge) (i ⟨le_rfl,e⟩ hx hx.1)
  exact le_antisymm (i ⟨le_rfl,e⟩ hx hx.1) (h.le.trans (i hx ⟨e,le_rfl⟩ hx.2))

theorem reverse_signs (hd : F.totalDegree ≤ n) (ab : a ≤ b) (ord : c ≤ d)
    (ad : signature F n (u,a)=signature F n (v,d))
    (bc : signature F n (u,b)=signature F n (v,c)) :
    ∃ r : SignType, (∀ t ∈ Icc a b, ss F u t=r) ∧ (∀ t ∈ Icc c d, ss F v t=r) := by
  induction n generalizing F with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)]
    exact ⟨SignType.sign (F.coeff 0),by simp [ss,heightAt,value],by simp [ss,heightAt,value]⟩
  | succ n ih =>
    have da : (down F).totalDegree ≤ n := down_small hd
    obtain ⟨r,h,g⟩ := ih da (signature_down ad) (signature_down bc)
    have l : ss F u a=ss F v d := signature_top ad
    have m : ss F u b=ss F v c := signature_top bc
    rcases le_total 0 r with pos|neg
    · have h₁ := ss_mono pos h
      have h₂ := ss_mono pos g
      have e : ss F u a=ss F u b := le_antisymm (h₁ ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab)
        (m.le.trans ((h₂ ⟨le_rfl,ord⟩ ⟨ord,le_rfl⟩ ord).trans l.ge))
      exact ⟨_,same_interval ab e (.inl h₁),fun t ht =>
        (same_interval ord (m.symm.trans (e.symm.trans l)) (.inl h₂) t ht).trans
          (m.symm.trans e.symm)⟩
    have h₁ := ss_anti neg h
    have h₂ := ss_anti neg g
    have e : ss F u a=ss F u b := le_antisymm
      (l.le.trans ((h₂ ⟨le_rfl,ord⟩ ⟨ord,le_rfl⟩ ord).trans m.ge))
      (h₁ ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab)
    exact ⟨_,same_interval ab e (.inr h₁),fun t ht =>
      (same_interval ord (m.symm.trans (e.symm.trans l)) (.inr h₂) t ht).trans
        (m.symm.trans e.symm)⟩

end GreenBlocks
end

/- # Restricting to vertical fibers and comparison lines -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

variable {F : Curve} {n : ℕ}

lemma along_graph (h : F.totalDegree ≤ n) (a b : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ x, p.eval x=value F (x,a*x+b) := by
  obtain ⟨g,hg⟩ := has_pencil (0,b) h
  refine ⟨specialize g (1,a+b),hg.degree _,?_⟩
  intro x
  rw [hg.at_point]
  congr 1
  ext <;> simp [ray]
  ring

lemma vertical_constant (F : Curve) (x : ℝ) {a b : ℝ} (ab : a < b)
    (h : ∀ t ∈ Icc a b, ss F x t=0) (c : ℝ) : value F (x,c)=0 := by
  obtain ⟨g,e⟩ := has_pencil (x,0) (le_refl F.totalDegree)
  let p := specialize g (x,1)
  have f (t : ℝ) : p.eval t=value F (x,t) := by
    unfold p
    rw [e.at_point]
    simp [ray]
  have z : p=0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite ab).mono
    intro t ht
    change p.eval t=(0 : Polynomial ℝ).eval t
    rw [f t,Polynomial.eval_zero]
    exact sign_eq_zero_iff.mp (h t ht)
  rw [← f c,z,Polynomial.eval_zero]

lemma root_order {x y : P} (d : F.totalDegree ≤ n)
    (sx : value F x=0) {h : ℝ} (good : value F (x.1,h) ≠ 0)
    (s : signature F n x=signature F n y) {a b : ℝ} (l : x.2 < a) (r : b ≤ y.2) :
    signature F n (x.1,a) ≠ signature F n (y.1,b) := by
  intro e
  obtain ⟨i,u,_⟩ := reverse_signs d l.le r s e
  have z : i=0 := (u _ ⟨le_rfl,l.le⟩).symm.trans (sign_eq_zero_iff.mpr sx)
  exact good (vertical_constant F x.1 l (fun t ht => (u t ht).trans z) h)

def floorY (u : Cut) (x : ℝ) := (-u.a/u.b)*x+(-u.c/u.b)

lemma floorY_spec {u : Cut} (nz : u.b ≠ 0) (x : P) :
    side u x = u.b*(x.2-floorY u x.1) := by
  unfold side floorY
  field_simp
  ring

lemma swap_order {X : Finset P} (d : F.totalDegree ≤ n) {h : ℝ}
    (zero : ∀ x ∈ X, value F x=0) (good : ∀ x ∈ X, value F (x.1,h) ≠ 0)
    (same : ∀ x ∈ X, ∀ y ∈ X, signature F n x=signature F n y)
    {x y : P} (hx : x ∈ X) (hy : y ∈ X)
    {u : Cut} (nz : u.b ≠ 0) (a : side u x < 0) (b : 0 < side u y) :
    signature F n (x.1,floorY u x.1) ≠ signature F n (y.1,floorY u y.1) := by
  rw [floorY_spec nz] at a b
  rcases lt_or_gt_of_ne nz with hn|hp
  · have l : y.2 < floorY u y.1 := sub_neg.mp (neg_of_mul_pos_right b hn.le)
    have r : floorY u x.1 < x.2 := sub_pos.mp (pos_of_mul_neg_right a hn.le)
    exact (root_order d (zero _ hy) (good _ hy) (same y hy x hx) l r.le).symm
  have l : x.2 < floorY u x.1 := sub_neg.mp (neg_of_mul_neg_right a hp.le)
  have r : floorY u y.1 < y.2 := sub_pos.mp (pos_of_mul_pos_right b hp.le)
  exact root_order d (zero _ hx) (good _ hx) (same x hx y hy) l r.le

end GreenBlocks
end

/- # Finitely many changes of vertical sign data along a comparison line -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/mo-60168.lean#L298-L314 (via LTS Wiki)
private theorem sign_eq_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hz : ∀ z ∈ Icc a b, f z ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have hnot : ¬(f a ≤ 0 ∧ 0 ≤ f b) := by
    intro h
    obtain ⟨z, hz', he⟩ := intermediate_value_Icc hab hf h
    exact hz z hz' he
  have hnot' : ¬(f b ≤ 0 ∧ 0 ≤ f a) := by
    intro h
    obtain ⟨z, hz', he⟩ := intermediate_value_Icc' hab hf h
    exact hz z hz' he
  by_cases h : 0 < f a
  · have hb : 0 < f b := lt_of_not_ge (fun he => hnot' ⟨he, h.le⟩)
    rw [sign_pos h, sign_pos hb]
  · have ha : f a < 0 := lt_of_le_of_ne (le_of_not_gt h) (hz a ⟨le_rfl, hab⟩)
    have hb : f b < 0 := lt_of_not_ge (fun he => hnot ⟨ha.le, he⟩)
    rw [sign_neg ha, sign_neg hb]

lemma sign_change {p : Polynomial ℝ} {a b : ℝ} (ab : a ≤ b)
    (ne : SignType.sign (p.eval a) ≠ SignType.sign (p.eval b)) :
    ∃ t ∈ realZeros p, a ≤ t ∧ t ≤ b := by
  have n : p ≠ 0 := by
    intro e
    simp [e] at ne
  by_contra! h
  apply ne
  apply sign_eq_on_Icc ab p.continuous.continuousOn
  intro t ht z
  exact (h t (mem_realZeros n z) ht.1).not_ge ht.2

lemma breakpoints {F : Curve} {n : ℕ} (d : F.totalDegree ≤ n) (u : Cut) :
    ∃ R : Finset ℝ, R.card ≤ (n+1)*n ∧ ∀ a b : ℝ,
      signature F n (a,floorY u a) ≠ signature F n (b,floorY u b) →
      ∃ t ∈ R, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) := by
  choose p deg e using (fun i : Fin (n+1) =>
    along_graph (jet_small d i.val) (-u.a/u.b) (-u.c/u.b))
  refine ⟨univ.biUnion (fun i => realZeros (p i)),?_,?_⟩
  · apply card_biUnion_le.trans
    have le : (∑ i, (realZeros (p i)).card) ≤ ∑ _ : Fin (n+1), n :=
      sum_le_sum fun i _ => (zeros_bound _).trans (deg i)
    simpa using le
  intro a b ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change SignType.sign (value (jet F i.val) (a,floorY u a)) ≠
    SignType.sign (value (jet F i.val) (b,floorY u b)) at hi
  unfold floorY at hi
  rw [← e i,← e i] at hi
  rcases le_total a b with l|l
  · obtain ⟨t,ht,m⟩ := sign_change l hi
    exact ⟨_,mem_biUnion.mpr ⟨_,mem_univ _,ht⟩,.inl m⟩
  obtain ⟨t,ht,m⟩ := sign_change l hi.symm
  exact ⟨_,mem_biUnion.mpr ⟨_,mem_univ _,ht⟩,.inr m⟩

end GreenBlocks
end

/- # A bound on block crossings in each vertical sign class -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

variable {A X : Finset P} {k m n : ℕ} {u : Cut} {F : Curve}

lemma straight (cap : Capped A k) (s : X ⊆ A) (hm : 0 < m) (vert : u.b=0) :
    (crosses X (consecutive A m hm) u).card ≤ k+2 := by
  let U := consecutive A m hm
  let S := crosses X U u
  let B := (X.filter fun x => side u x=0).image U.group
  have bsize : B.card ≤ k := card_image_le.trans (cut_zero cap s u)
  have size : (S \ B).card ≤ 2 := by
    apply two_labels
    intro i hi j hj l hl ij jl
    obtain ⟨x,hx,xi,lo⟩ := (mem_filter.mp (mem_sdiff.mp hi).1).2.1
    obtain ⟨y,hy,yj,mid⟩ := (mem_filter.mp (mem_sdiff.mp hj).1).2.2
    obtain ⟨z,hz,zl,hi⟩ := (mem_filter.mp (mem_sdiff.mp hl).1).2.1
    have pos : 0 < side u y := lt_of_le_of_ne mid (fun e =>
      (mem_sdiff.mp hj).2 (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e.symm⟩,yj⟩))
    simp only [side,vert,zero_mul,add_zero] at pos lo hi
    rcases le_total u.a 0 with tn|tp
    · have a : x.1 ≤ y.1 := left_of_group hm (s hx) (s hy)
        (by change U.group x < U.group y; rwa [xi,yj])
      exact pos.not_ge ((add_le_add_left (mul_le_mul_of_nonpos_left a tn) _).trans lo)
    have a : y.1 ≤ z.1 := left_of_group hm (s hy) (s hz)
      (by change U.group y < U.group z; rwa [yj,zl])
    exact pos.not_ge ((add_le_add_left (mul_le_mul_of_nonneg_left a tp) _).trans hi)
  change S.card ≤ k+2
  have le := le_card_sdiff B S
  omega

lemma strict_cover (d : F.totalDegree ≤ n) {h : ℝ} (zero : ∀ x ∈ X, value F x=0)
    (good : ∀ x ∈ X, value F (x.1,h) ≠ 0)
    (same : ∀ x ∈ X, ∀ y ∈ X, signature F n x=signature F n y)
    (U : Partition A m) (nz : u.b ≠ 0) :
    ∃ R : Finset ℝ, R.card ≤ (n+1)*n ∧ crosses X U u ⊆
      (X.filter fun x => side u x=0).image U.group ∪
        R.biUnion (fun t => crosses X U (vertical (t,0))) := by
  obtain ⟨R,size,e⟩ := breakpoints d u
  refine ⟨R,size,?_⟩
  intro i hi
  obtain ⟨_,⟨x,hx,xi,a⟩,⟨y,hy,yi,b⟩⟩ := mem_filter.mp hi
  apply mem_union.mpr
  by_cases on : i ∈ (X.filter fun x => side u x=0).image U.group
  · exact .inl on
  have l : side u x < 0 := lt_of_le_of_ne a (fun eq =>
    on (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,eq⟩,xi⟩))
  have r : 0 < side u y := lt_of_le_of_ne b (fun eq =>
    on (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,eq.symm⟩,yi⟩))
  obtain ⟨t,ht,xy⟩ := e _ _ (swap_order d zero good same hx hy nz l r)
  refine .inr (mem_biUnion.mpr ⟨t,ht,?_⟩)
  rcases xy with ⟨a,b⟩|⟨a,b⟩
  · rw [← xi]
    exact cross_of X U _ hx hy (yi.trans xi.symm)
      (by rw [side_vert];exact sub_nonpos.mpr a) (by rw [side_vert];exact sub_nonneg.mpr b)
  rw [← yi]
  exact cross_of X U _ hy hx (xi.trans yi.symm)
    (by rw [side_vert];exact sub_nonpos.mpr a) (by rw [side_vert];exact sub_nonneg.mpr b)

def classBound (k n : ℕ) := k+2+(n+1)*n*(k+2)

lemma bounded_class (cap : Capped A k) (s : X ⊆ A) (d : F.totalDegree ≤ n)
    {h : ℝ} (zero : ∀ x ∈ X, value F x=0) (good : ∀ x ∈ X, value F (x.1,h) ≠ 0)
    (same : ∀ x ∈ X, ∀ y ∈ X, signature F n x=signature F n y) :
    bounded_crossings A X (classBound k n) := by
  intro m hm le
  refine ⟨consecutive A m hm,(consecutive_count hm le s).trans
    (Nat.mul_le_mul_right _ (by unfold classBound;omega)),?_⟩
  intro u
  by_cases b : u.b=0
  · exact (straight cap s hm b).trans (Nat.le_add_right ..)
  obtain ⟨R,size,q⟩ := strict_cover d zero good same (consecutive A m hm) b
  apply (card_le_card q).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add (card_image_le.trans ((cut_zero cap s _).trans (Nat.le_add_right ..)))
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  exact sum_le_card_nsmul _ _ _ (fun t _ => straight cap s hm (u:=vertical (t,0)) rfl)

end GreenBlocks
end

/- # Two algebraic endpoint sets suffice for the cubic conclusion -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

variable {A X : Finset P} {k d : ℕ} {F : Curve}

lemma except_columns (cap : Capped A k) (s : X ⊆ A) (nf : F ≠ 0) (df : F.totalDegree ≤ d) :
    ∃ h : ℝ, (X.filter fun x => value F (x.1,h)=0).card ≤ d*k := by
  obtain ⟨z,_,e⟩ := horizontal_test (0,0) nf
  obtain ⟨p,hp,pv⟩ := along_graph df 0 z.2
  simp only [zero_mul,zero_add] at pv
  have ne : p ≠ 0 := by
    intro eq
    specialize pv z.1
    rw [eq,Polynomial.eval_zero] at pv
    exact e pv.symm
  let B := X.filter fun x => value F (x.1,z.2)=0
  have sub : B ⊆ A := (filter_subset ..).trans s
  have v (x : P) (hx : x ∈ B) : x.1 ∈ realZeros p :=
    mem_realZeros ne ((pv x.1).trans (mem_filter.mp hx).2)
  refine ⟨z.2,?_⟩
  apply le_trans _ (Nat.mul_le_mul_right _ ((zeros_bound p).trans hp))
  apply part_le (f:=Prod.fst) v
  intro i _
  apply same_x cap ((filter_subset ..).trans sub)
  exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

def curveBound (k d : ℕ) := d*k + Fintype.card (Signature d) * classBound k d

theorem curve_partitions (cap : Capped A k) (s : X ⊆ A)
    (nf : F ≠ 0) (df : F.totalDegree ≤ d) (zero : ∀ x ∈ X, value F x=0) :
    bounded_crossings A X (curveBound k d) := by
  obtain ⟨h,cost⟩ := except_columns cap s nf df
  let B := X.filter fun x => value F (x.1,h)=0
  let W := X.filter fun x => value F (x.1,h) ≠ 0
  let Y (j : Signature d) := part W (signature F d) j
  have hY (j : Signature d) : bounded_crossings A (Y j) (classBound k d) := by
    have ys : Y j ⊆ X := (filter_subset ..).trans (filter_subset ..)
    exact bounded_class cap (ys.trans s) df (h:=h) (fun _ hx => zero _ (ys hx))
      (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have covers : X ⊆ B ∪ univ.biUnion Y := by
    intro x hx
    by_cases e : value F (x.1,h)=0
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨signature F d x,mem_univ _,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hx,e⟩,rfl⟩⟩)
  exact ((bounded_small A cost).union (bounded_union _ Y (fun j _ => hY j))).mono
    covers (by simp [curveBound])

/-- Two algebraic endpoint supports and no restriction on the remaining
role. Reducible and singular curves are allowed. -/
theorem two_curves (k d : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A X Z : Finset P) (F G : Curve), Green69.AtMostOnLine k A →
      X ⊆ A → Z ⊆ A → F ≠ 0 → G ≠ 0 → F.totalDegree ≤ d → G.totalDegree ≤ d →
      (∀ x ∈ X, value F x=0) → (∀ z ∈ Z, value G z=0) →
      δ*(A.card:ℝ)^2 ≤ (rich A X Z).card →
        ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨c,hc,m⟩ := crossing_cubic k (curveBound k d) δ hd
  refine ⟨c,hc,?_⟩
  intro A X Z F G cap xs zs nf ng df dg x z many
  have h := capped_of_green cap
  exact m A X Z cap (curve_partitions h xs nf df x) (curve_partitions h zs ng dg z) many


end GreenBlocks
end

/- # Dense families of concurrent arrays with unique projections -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

variable {A : Finset P} {k d : ℕ} {ι I : Type} {S : Finset I}
    {x z : I → ι → P} {y : I → P} {s t : I → ι → ℝ}

lemma table_pairs (a : Table A S x z y s) (b : Table A S z x y t) {i j : ι} (ij : i ≠ j) :
    S.card ≤ (rich A (S.image fun r => x r i) (S.image fun r => z r i)).card := by
  apply card_le_card_of_injOn (fun r => (x r i,z r i))
  · intro r hr
    have cp := a.cell r hr
    have xx : x r i ≠ y r := cp.apart ij
    have zz : z r i ≠ y r := (b.cell r hr).apart ij
    have xz : x r i ≠ z r i := by
      intro e
      have off := (cp.on i).1
      rw [← e,sub_self,smul_zero] at off
      exact xx (sub_eq_zero.mp off)
    obtain ⟨u,eu⟩ := det_line xz (cp.on.col i)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a.mx _ hr _,a.mz _ hr _⟩,
      xz,y r,a.my _ hr,xx.symm,zz.symm,?_⟩,mem_image_of_mem _ hr,mem_image_of_mem _ hr⟩
    rw [eu]
    exact affine_mem ..
  intro r hr w hw e
  exact a.pair _ hr _ hw (a.sameX _ hr _ hw i (Prod.mk.inj e).1)
    (a.sameZ _ hr _ hw i (Prod.mk.inj e).2)

lemma transfer_to_curves (k d D : ℕ) (dp : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I ι : Type} {A : Finset P} {S : Finset I}
        {x z : I → ι → P} {y : I → P} {s t : I → ι → ℝ},
      Green69.AtMostOnLine k A → Table A S x z y s → Table A S z x y t →
      A.card^2 ≤ D*S.card → ∀ {i j : ι}, i ≠ j →
      ∀ F G : Curve, F ≠ 0 → G ≠ 0 → F.totalDegree ≤ d → G.totalDegree ≤ d →
        (∀ w ∈ S, value F (x w i)=0 ∧ value G (z w i)=0) →
        ∃ R ⊆ A, c*A.card ≤ R.card ∧ Green69.OnCubic R := by
  obtain ⟨c,hc,h⟩ := two_curves k d (D:ℝ)⁻¹ (by positivity)
  refine ⟨c,hc,?_⟩
  intro I ι A S x z y s t cap a b size i j ij F G nf ng df dg roots
  apply h A (S.image fun w => x w i) (S.image fun w => z w i) F G cap _ _ nf ng df dg
  · intro u hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact (roots _ hr).1
  · intro u hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact (roots _ hr).2
  · apply (inv_mul_le_iff₀ (by exact_mod_cast dp : 0 < (D:ℝ))).mpr
    exact_mod_cast size.trans (Nat.mul_le_mul_left D (table_pairs a b ij))
  · exact image_subset_iff.mpr (fun _ hw => a.mx _ hw _)
  · exact image_subset_iff.mpr (fun _ hw => a.mz _ hw _)

theorem paired_cubic (ι : Type) [Fintype ι] (k C : ℕ) (hk : 0 < k) (hc : 0 < C)
    (wide : k+3 ≤ Fintype.card ι) (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} {A : Finset P} {S : Finset I}
        {x z : I → ι → P} {y : I → P} {s t : I → ι → ℝ},
      Green69.AtMostOnLine k A → Table A S x z y s → Table A S z x y t →
      A.card^2 ≤ C*S.card →
        ∃ R ⊆ A, c*A.card ≤ R.card ∧ Green69.OnCubic R := by
  obtain ⟨d₁,B₁,H₁,N₁,bp,hp,E⟩ := endpoint ι k C i j l ij il jl hk hc wide
  obtain ⟨d₂,B₂,H₂,N₂,bp',hp',E'⟩ := endpoint ι k B₁ i j l ij il jl hk bp wide
  obtain ⟨c,hc,h⟩ := transfer_to_curves k (max d₁ d₂) B₂ bp'
  let H := max H₁ H₂
  let N := N₁+N₂+1
  have nh : 0 < H := hp.trans_le (le_max_left ..)
  have nn : 0 < N := by unfold N;omega
  let c' := min c (min (H:ℝ)⁻¹ (N:ℝ)⁻¹)
  refine ⟨c',by unfold c';positivity,?_⟩
  intro I A S x z y s t cap a b dense
  by_cases large : N ≤ A.card
  · by_cases av : avoids A A.card H 3
    · obtain ⟨F,df,U,us,du,rf⟩ := E (by unfold N at large;omega) le_rfl (capped_of_green cap)
        (weaken av (le_max_left ..)) a dense
      obtain ⟨G,dg,V,vu,dv,rg⟩ := E' (by unfold N at large;omega) le_rfl (capped_of_green cap)
        (weaken av (le_max_right ..)) (b.sub us) du
      have ne : V.Nonempty := by
        rw [← card_pos]
        by_contra! e
        have big : 0 < A.card := nn.trans_le large
        rw [show V.card=0 by omega,mul_zero] at dv
        exact (pow_pos big 2).not_ge dv
      obtain ⟨w,hw⟩ := ne
      have vs := vu.trans us
      obtain ⟨R,sub,size,cub⟩ := h cap (a.sub vs) (b.sub vs) dv ij F G
        (regular_ne (rf _ (vu hw))) (regular_ne (rg _ hw)) (df.trans (le_max_left ..))
        (dg.trans (le_max_right ..)) (fun _ hx => ⟨(rf _ (vu hx)).1,(rg _ hx).1⟩)
      exact ⟨R,sub,(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans size,cub⟩
    obtain ⟨R,sub,size,cub⟩ := proportion_of_failure av nh
    have le : c' ≤ (H:ℝ)⁻¹ := (min_le_right ..).trans (min_le_left ..)
    exact ⟨R,sub,(mul_le_mul_of_nonneg_right le (by positivity)).trans size,cub⟩
  apply small_capture
  have le : c' ≤ (N:ℝ)⁻¹ := (min_le_right ..).trans (min_le_right ..)
  apply (mul_le_mul_of_nonneg_right le (by positivity)).trans
  rw [inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ)),mul_one]
  exact_mod_cast (lt_of_not_ge large).le


end GreenBlocks
end

/- # A single scale with repeated records is enough -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open MvPolynomial


open Set (Icc)

/-- Even a small fixed fraction of records in cells containing k(k+3)
records, at just one bounded scale chosen in advance, forces a cubic. -/
theorem one_scale (k m C : ℕ) (hk : 0 < k) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Finset P} {L : Latin},
      Planar A k L → ∀ U V : Partition A m, A.card^2 ≤ C*(band k U V L).card →
        ∃ R ⊆ A, c*A.card ≤ R.card ∧ Green69.OnCubic R := by
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  let B := C*Fintype.card (Pattern k m)+1
  obtain ⟨c,hc,h⟩ := paired_cubic (Fin (k+3)) k B hk (Nat.succ_pos _) (by simp) i j l
    (by simp [i,j]) (by simp [i,l]) (by simp [j,l])
  refine ⟨c,hc,?_⟩
  intro A L o U V many
  obtain ⟨S,r,f,e⟩ := get_fan o hk hm U V
  obtain ⟨s,t,a,b⟩ := f.tables o
  apply h o.cap a b
  apply many.trans
  apply (Nat.mul_le_mul_left C e).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem one_partition (k m C : ℕ) (hk : 0 < k) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Finset P} {L : Latin},
      Planar A k L → A.card^2 ≤ C*L.T.card → ∀ U V : Partition A m,
      2*width k*(cells U V L.T).card ≤ L.T.card →
        ∃ R ⊆ A, c*A.card ≤ R.card ∧ Green69.OnCubic R := by
  obtain ⟨c,hc,h⟩ := one_scale k m (2*C) hk hm
  refine ⟨c,hc,?_⟩
  intro A L o dense U V occupy
  apply h o U V
  have loss : L.T.card ≤ (band k U V L).card + (cells U V L.T).card*width k :=
    pay _ _ _
  have half : L.T.card ≤ 2*(band k U V L).card := by linarith only [loss,occupy]
  exact dense.trans ((Nat.mul_le_mul_left C half).trans (le_of_eq (by ring)))


end GreenBlocks
end

/- # A common-neighbor restriction makes all endpoint maps injective -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

variable {A : Finset P} {k C : ℕ} {L : Latin} {T : Finset Triple}

/-- Choose a value of g so that many edges share their f-value with
another edge in this fixed fiber. -/
lemma common_neighbor {J : Type} {S : Finset J} (f g : J → P) (n : A.Nonempty)
    (a : ∀ t ∈ S, f t ∈ A) (b : ∀ t ∈ S, g t ∈ A)
    (inj : ∀ r ∈ S, ∀ t ∈ S, f r=f t → g r=g t → r=t)
    (size : A.card^2 ≤ C*S.card) :
    ∃ v, ∃ U ⊆ S, A.card^2 ≤ C^2*U.card ∧ ∀ t ∈ U, ∃ s ∈ S, f s=f t ∧ g s=v := by
  let W (v : P) := S.filter fun t => ∃ s ∈ S, f s=f t ∧ g s=v
  let D (x : P) := part S f x ×ˢ part S f x
  let h (z : P × J × J) := (g z.2.1,z.2.2)
  have pay : (bundle A D).card ≤ (bundle A W).card := by
    apply card_le_card_of_injOn h
    · intro z hz
      obtain ⟨u,v⟩ := mem_product.mp (mem_bundle.mp hz).2
      obtain ⟨s,e⟩ := mem_filter.mp u
      obtain ⟨t,c⟩ := mem_filter.mp v
      exact mem_bundle.mpr ⟨b _ s,mem_filter.mpr ⟨t,_,s,e.trans c.symm,rfl⟩⟩
    intro z hz w hw he
    obtain ⟨u,v⟩ := mem_product.mp (mem_bundle.mp hz).2
    obtain ⟨x,y⟩ := mem_product.mp (mem_bundle.mp hw).2
    obtain ⟨e,r⟩ := Prod.mk.inj he
    have d := (mem_filter.mp v).2.symm.trans ((congrArg f r).trans (mem_filter.mp y).2)
    exact Prod.ext d (Prod.ext (inj _ (mem_filter.mp u).1 _ (mem_filter.mp x).1
      ((mem_filter.mp u).2.trans (d.trans (mem_filter.mp x).2.symm)) e) r)
  have eq := card_eq_sum_card_fiberwise (s:=S) (t:=A) (f:=f) a
  change S.card=∑ x ∈ A, (part S f x).card at eq
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => 1) (fun x => (part S f x).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,← eq] at cs
  rw [bundle_size,bundle_size] at pay
  simp only [D,card_product,← sq] at pay
  obtain ⟨v,_,big⟩ := A.exists_max_image (fun x => (W x).card) n
  have high : (∑ x ∈ A, (W x).card) ≤ A.card*(W v).card :=
    sum_le_card_nsmul _ _ _ big
  refine ⟨v,W v,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (card_pos.mpr n) 2)
  calc
    _ = (A.card^2)^2 := (sq ..).symm
    _ ≤ (C*S.card)^2 := Nat.pow_le_pow_left size _
    _ = C^2*S.card^2 := mul_pow ..
    _ ≤ C^2*(A.card*(A.card*(W v).card)) := Nat.mul_le_mul_left _
      (cs.trans (Nat.mul_le_mul_left _ (pay.trans high)))
    _ = _ := by ring

def changeEnds (f g : P → P) (t : Triple) : Triple := (f t.1,t.2.1,g t.2.2)

lemma xz_inj (sub : T ⊆ L.T) {t r : Triple} (a : t ∈ T) (b : r ∈ T)
    (e : t.1=r.1) (j : t.2.2=r.2.2) : t=r := by
  have m : (t.1,t.2.1,t.2.2) ∈ L.T := sub a
  rw [e,j] at m
  exact Prod.ext e (Prod.ext (L.xz _ _ _ _ m (sub b)) j)

lemma anchored (o : Planar A k L) (sub : T ⊆ L.T) (n : A.Nonempty)
    (size : A.card^2 ≤ C*T.card) :
    ∃ U ⊆ T, A.card^2 ≤ (C^2)^2*U.card ∧
      ∀ f g : P → P, (∀ t ∈ T, changeEnds f g t ∈ L.T) →
      ∀ t ∈ U, ∀ u ∈ U, (f t.1=f u.1 → t.1=u.1) ∧ (g t.2.2=g u.2.2 → t.2.2=u.2.2) := by
  let a := fun t h => (valid_all o (sub (show t ∈ T from h))).1
  let b := fun t h => (valid_all o (sub (show t ∈ T from h))).2.2
  obtain ⟨z,S,st,ds,xz⟩ := common_neighbor Prod.fst (fun t : Triple => t.2.2) n a b
    (fun _ h _ g => xz_inj sub h g) size
  obtain ⟨x,U,us,du,zx⟩ := common_neighbor (S:=S) (fun t : Triple => t.2.2) Prod.fst n
    (fun _ h => b _ (st h)) (fun _ h => a _ (st h))
    (fun _ h _ g i j => xz_inj sub (st h) (st g) j i) ds
  refine ⟨U,us.trans st,du,?_⟩
  intro f g v t ht r hr
  constructor
  · intro e
    obtain ⟨p,hp,px,pz⟩ := xz t (us ht)
    obtain ⟨q,hq,qx,qz⟩ := xz r (us hr)
    have l : (f p.1,p.2.1,g p.2.2) ∈ L.T := v p hp
    rw [px,e,← qx,pz,← qz] at l
    have y := L.xz _ _ _ _ l (v _ hq)
    have m : (p.1,p.2.1,p.2.2) ∈ L.T := sub hp
    rw [y,pz,← qz] at m
    exact px.symm.trans ((L.yz _ _ _ _ m (sub hq)).trans qx)
  · intro e
    obtain ⟨p,hp,pz,px⟩ := zx t ht
    obtain ⟨q,hq,qz,qx⟩ := zx r hr
    have l : (f p.1,p.2.1,g p.2.2) ∈ L.T := v p (st hp)
    rw [pz,e,← qz,px,← qx] at l
    have y := L.xz _ _ _ _ l (v _ (st hq))
    have m : (p.1,p.2.1,p.2.2) ∈ L.T := sub (st hp)
    rw [y,px,← qx] at m
    exact pz.symm.trans ((L.xy _ _ _ _ m (sub (st hq))).trans qz)

end GreenBlocks
end

/- # Simultaneous endpoint maps on a partial Latin table -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

variable {A : Finset P} {k C : ℕ} {L : Latin} {T : Finset Triple}

def separateLines (L : Latin) := Set.InjOn lineOf (↑L.T : Set Triple)

def parallelMoves (L : Latin) (T : Finset Triple) (d : ℕ) :=
  ∃ f g : Fin d → P → P, (∀ t ∈ T, ∀ i, changeEnds (f i) (g i) t ∈ L.T) ∧
    (∀ t ∈ T, Function.Injective (fun i => changeEnds (f i) (g i) t))

-- The cell construction follows Fan.tables and the earlier aligned_table.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L9163-L9240
/-- The synchronized array is recovered from each single slot on the
restricted set, although the original endpoint maps need no injectivity. -/
lemma move_tables (o : Planar A k L) (sub : T ⊆ L.T) (n : A.Nonempty)
    (size : A.card^2 ≤ C*T.card) (sep : separateLines L)
    (maps : parallelMoves L T (k+3)) :
    ∃ (U : Finset Triple) (x z : Triple → Fin (k+3) → P) (y : Triple → P)
      (s t : Triple → Fin (k+3) → ℝ),
      A.card^2 ≤ (C^2)^2*U.card ∧ Table A U x z y s ∧ Table A U z x y t := by
  obtain ⟨U,us,du,inj⟩ := anchored o sub n size
  obtain ⟨f,g,visit,uniq⟩ := maps
  let x (t : Triple) i := f i t.1
  let z (t : Triple) i := g i t.2.2
  let y (t : Triple) := t.2.1
  have data (t : Triple) (h : t ∈ U) (i : Fin (k+3)) :
      x t i ∈ A ∧ z t i ∈ A ∧ y t ∈ A ∧ x t i ≠ y t ∧ z t i ≠ y t ∧
      y t ∈ line[ℝ,z t i,x t i] := fan_data o (visit _ (us h) i)
  have scalar (t : Triple) (h : t ∈ U) (i : Fin (k+3)) :
      ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧
      x t i-y t=(1-s) • (x t i-z t i) ∧ z t i-y t=(-s) • (x t i-z t i) := by
    obtain ⟨_,_,_,a,b,c⟩ := data _ h i
    exact coefficient a b c
  choose! s hs using scalar
  have lock (a : Triple) (ha : a ∈ U) (b : Triple) (hb : b ∈ U) (i : Fin (k+3)) :
      (x a i=x b i → a.1=b.1) ∧ (z a i=z b i → a.2.2=b.2.2) :=
    inj (f i) (g i) (fun _ hm => visit _ hm i) _ ha _ hb
  have getX {a b : Triple} (ha : a ∈ U) (hb : b ∈ U) (e : x a=x b) : a.1=b.1 :=
    (lock _ ha _ hb 0).1 (congrFun e 0)
  have getZ {a b : Triple} (ha : a ∈ U) (hb : b ∈ U) (e : z a=z b) : a.2.2=b.2.2 :=
    (lock _ ha _ hb 0).2 (congrFun e 0)
  have table : Table A U x z y s := by
    refine ⟨fun _ h i => (data _ h i).1,fun _ h i => (data _ h i).2.1,
      fun _ h => (data _ h 0).2.2.1,?_,?_,?_,?_,?_⟩
    · intro a ha
      refine ⟨fun i => (hs _ ha i).2.2,fun i => (hs _ ha i).1,fun i => (hs _ ha i).2.1,?_⟩
      intro i j ij
      apply distinct_fan (data _ ha i).2.2.2.1 (data _ ha j).2.2.2.1
      intro e
      exact ij (uniq _ (us ha) (sep (visit _ (us ha) i) (visit _ (us ha) j) e))
    · intro a ha b hb i e
      exact funext fun j => congrArg (f j) ((lock _ ha _ hb i).1 e)
    · intro a ha b hb i e
      exact funext fun j => congrArg (g j) ((lock _ ha _ hb i).2 e)
    · intro a ha b hb ex ez
      exact xz_inj (us.trans sub) ha hb (getX ha hb ex) (getZ ha hb ez)
    intro a ha b hb e v
    have ex := getX ha hb e
    change a.2.1=b.2.1 at v
    have t : (a.1,a.2.1,a.2.2) ∈ L.T := sub (us ha)
    rw [ex,v] at t
    exact Prod.ext ex (Prod.ext v (L.xy _ _ _ _ t (sub (us hb))))
  refine ⟨U,x,z,y,s,fun a i => 1-s a i,du,table,table.mz,table.mx,table.my,
    fun _ h => swap_cell (table.cell _ h),table.sameZ,table.sameX,
    fun _ ha _ hb ez ex => table.pair _ ha _ hb ex ez,?_⟩
  intro a ha b hb e v
  have ez := getZ ha hb e
  change a.2.1=b.2.1 at v
  have t : (a.1,a.2.1,a.2.2) ∈ L.T := sub (us ha)
  rw [ez,v] at t
  exact Prod.ext (L.yz _ _ _ _ t (sub (us hb))) (Prod.ext v ez)

theorem moves_cubic (k C : ℕ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple},
      Planar A k L → separateLines L → T ⊆ L.T → A.card^2 ≤ C*T.card →
      parallelMoves L T (k+3) →
        ∃ R ⊆ A, c*A.card ≤ R.card ∧ Green69.OnCubic R := by
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨c,hc,h⟩ := paired_cubic (Fin (k+3)) k ((C^2)^2+1) hk (Nat.succ_pos _) (by simp) i j l
    (by simp [i,j]) (by simp [i,l]) (by simp [j,l])
  refine ⟨c,hc,?_⟩
  intro A L T o sep sub d v
  by_cases ne : A.Nonempty
  · obtain ⟨U,x,z,y,s,t,size,a,b⟩ := move_tables o sub ne d sep v
    exact h o.cap a b (size.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  exact small_capture (by simp [not_nonempty_iff_eq_empty.mp ne])


end GreenBlocks
end

/- # Iterating one nontrivial return to produce concurrent arrays -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

open Roles

variable {A : Finset P} {k C d : ℕ} {L : Latin} {T U : Finset Triple}

def returns (T : Finset Triple) (f g : P → P) :=
  T.filter fun t => changeEnds f g t ∈ T ∧ changeEnds f g t ≠ t

/-- Fix the middle point and change the two endpoints independently. -/
def quiet (T : Finset Triple) (n D : ℕ) :=
  ∀ f g : P → P, D*(returns T f g).card ≤ n^2

lemma quiet.sub {n D : ℕ} (a : quiet T n D) (s : U ⊆ T) : quiet U n D := by
  intro f g
  apply le_trans _ (a f g)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨h,k,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨s h,s k,e⟩

lemma rich_return (o : Planar A k L) (sub : T ⊆ L.T) {f g : P → P} {t : Triple}
    (h : t ∈ returns T f g) :
    t.1 ∈ A ∧ f t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 ≠ f t.1 ∧ t.1 ≠ t.2.1 ∧ f t.1 ≠ t.2.1 := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  have x := fan_data o (sub a)
  have z := fan_data o (sub b)
  refine ⟨x.1,z.1,x.2.2.1,?_,x.2.2.2.1,z.2.2.2.1⟩
  intro e
  have m : (t.1,t.2.1,t.2.2) ∈ L.T := sub a
  rw [e] at m
  exact c (Prod.ext e.symm (Prod.ext rfl (L.xy _ _ _ _ (sub b) m)))

-- The three-color shift count is credited in Roles.count_roles.
lemma disjoint_return (o : Planar A k L) (sub : T ⊆ L.T) (f g : P → P) :
    ∃ U ⊆ T, (returns T f g).card ≤ 27*U.card ∧
      ∀ t ∈ U, changeEnds f g t ∈ T \ U := by
  let R := returns T f g
  let edge (t : Triple) := (t.1,f t.1,t.2.1)
  let W (c : Paint A) := R.filter fun t => goodColors A c (edge t)
  have freq (t : Triple) (ht : t ∈ R) :
      27*(univ.filter fun c : Paint A => goodColors A c (edge t)).card=3^A.card := by
    obtain ⟨x,y,z,xy,xz,yz⟩ := rich_return o sub ht
    exact count_roles A _ _ _ x y z xy xz yz
  have ok : ∃ c : Paint A, R.card ≤ 27*(W c).card := by
    by_contra! no
    have lt : ∑ c : Paint A, 27*(W c).card < ∑ _ : Paint A, R.card :=
      sum_lt_sum_of_nonempty univ_nonempty (fun c _ => no c)
    have sw : ∑ c : Paint A, 27*(W c).card =
        ∑ t ∈ R, 27*(univ.filter fun c : Paint A => goodColors A c (edge t)).card := by
      simp only [W,card_filter,mul_sum]
      exact sum_comm
    rw [sw,sum_congr rfl freq] at lt
    simp [Paint,ZMod.card,mul_comm] at lt
  obtain ⟨c,size⟩ := ok
  have inR : W c ⊆ R := filter_subset ..
  refine ⟨_,inR.trans (filter_subset ..),size,?_⟩
  intro t ht
  apply mem_sdiff.mpr
  refine ⟨(mem_filter.mp (inR ht)).2.1,?_⟩
  intro h
  have x : col A c t.1=0 ∧ col A c (f t.1)=1 ∧ col A c t.2.1=2 :=
    of_decide_eq_true (mem_filter.mp ht).2
  have y : col A c (f t.1)=0 ∧ col A c (f (f t.1))=1 ∧ col A c t.2.1=2 :=
    of_decide_eq_true (mem_filter.mp h).2
  exact (show (0:ZMod 3) ≠ 1 by decide) (y.1.symm.trans x.2.1)

/-- The old partners are outside the current domain. -/
def partners (L : Latin) (T : Finset Triple) (d : ℕ) :=
  ∃ f g : Fin d → P → P, (∀ t ∈ T, ∀ i, changeEnds (f i) (g i) t ∈ L.T \ T) ∧
    (∀ t ∈ T, Function.Injective (fun i => changeEnds (f i) (g i) t))

lemma cons_moves {d : ℕ} {x z : P → P} {f g : Fin d → P → P} {t : Triple}
    (a : ∀ i, changeEnds x z t ≠ changeEnds (f i) (g i) t)
    (b : Function.Injective (fun i => changeEnds (f i) (g i) t)) :
    Function.Injective (fun i : Fin (d+1) => changeEnds ((Fin.cons x f : Fin (d+1) → P → P) i)
      ((Fin.cons z g : Fin (d+1) → P → P) i) t) := by
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rename_i j
    simp only [Fin.cons_zero,Fin.cons_succ] at e
    exact False.elim (a j e)
  · rename_i i
    simp only [Fin.cons_zero,Fin.cons_succ] at e
    exact False.elim (a i e.symm)
  · simp only [Fin.cons_succ] at e
    exact congrArg Fin.succ (b e)

lemma partners.add (p : partners L T d) (sub : T ⊆ L.T) (s : U ⊆ T)
    {x z : P → P} (fresh : ∀ t ∈ U, changeEnds x z t ∈ T \ U) :
    partners L U (d+1) := by
  obtain ⟨f,g,h,i⟩ := p
  refine ⟨Fin.cons x f,Fin.cons z g,?_,?_⟩
  · intro t ht j
    cases j using Fin.cases with
    | zero =>
      obtain ⟨a,b⟩ := mem_sdiff.mp (fresh t ht)
      exact mem_sdiff.mpr ⟨sub a,b⟩
    | succ j =>
      obtain ⟨a,b⟩ := mem_sdiff.mp (h t (s ht) j)
      simp only [Fin.cons_succ]
      exact mem_sdiff.mpr ⟨a,fun e => b (s e)⟩
  intro t ht
  apply cons_moves _ (i _ (s ht))
  intro j e
  exact (mem_sdiff.mp (h t (s ht) j)).2 (e ▸ (mem_sdiff.mp (fresh _ ht)).1)

lemma partners.full (p : partners L T d) (sub : T ⊆ L.T) : parallelMoves L T (d+1) := by
  obtain ⟨f,g,h,i⟩ := p
  refine ⟨Fin.cons id f,Fin.cons id g,?_,?_⟩
  · intro t ht j
    cases j using Fin.cases with
    | zero => exact sub ht
    | succ j =>
      simp only [Fin.cons_succ]
      exact (mem_sdiff.mp (h _ ht j)).1
  intro t ht
  apply cons_moves _ (i _ ht)
  intro j e
  change t=changeEnds (f j) (g j) t at e
  exact (mem_sdiff.mp (h _ ht j)).2 (e ▸ ht)

end GreenBlocks
end

/- # Cycling the distinguished coordinate -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

def turn (t : Triple) : Triple := (t.2.1,t.2.2,t.1)
def spin (T : Finset Triple) := T.image turn
def nextTable (L : Latin) : Latin where
  A := L.B
  B := L.C
  C := L.A
  T := spin L.T
  sub := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    obtain ⟨x,y,z⟩ := (mem_product.mp (L.sub ht)).imp_right mem_product.mp
    exact mem_product.mpr ⟨y,mem_product.mpr ⟨z,x⟩⟩
  xy a b c d h m := by
    have mem {x y z : P} (t : (x,y,z) ∈ spin L.T) : (z,x,y) ∈ L.T := by
      obtain ⟨u,hu,e⟩ := mem_image.mp t
      exact (show u=(z,x,y) from congrArg (fun w => turn (turn w)) e) ▸ hu
    exact L.yz c d a b (mem h) (mem m)
  xz a b c d h m := by
    have mem {x y z : P} (t : (x,y,z) ∈ spin L.T) : (z,x,y) ∈ L.T := by
      obtain ⟨u,hu,e⟩ := mem_image.mp t
      exact (show u=(z,x,y) from congrArg (fun w => turn (turn w)) e) ▸ hu
    exact L.xy d a b c (mem h) (mem m)
  yz a b c d h m := by
    have mem {x y z : P} (t : (x,y,z) ∈ spin L.T) : (z,x,y) ∈ L.T := by
      obtain ⟨u,hu,e⟩ := mem_image.mp t
      exact (show u=(z,x,y) from congrArg (fun w => turn (turn w)) e) ▸ hu
    exact L.xz d a b c (mem h) (mem m)

variable {A : Finset P} {k d : ℕ} {L : Latin} {T U : Finset Triple}

lemma spin_sub (s : U ⊆ T) : spin U ⊆ spin T := image_mono _ s

lemma spin_card (T : Finset Triple) : (spin T).card=T.card :=
  card_image_of_injective T (fun _ _ h => congrArg (fun w => turn (turn w)) h)

lemma spin_three (T : Finset Triple) : spin (spin (spin T))=T := by
  unfold spin
  rw [image_image,image_image]
  exact image_id

lemma line_turn (o : Planar A k L) {t : Triple} (h : t ∈ L.T) :
    lineOf (turn t)=lineOf t :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) (o.col _ h)
    ((o.valid _ h).1.ne (show (1:Fin 3) ≠ 2 by decide))

lemma next_planar (o : Planar A k L) : Planar A k (nextTable L) := by
  refine ⟨o.cap,o.cols,o.out,o.rows,o.three,o.one.symm,o.two.symm,?_⟩
  intro t ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  change w.1 ∈ lineOf (turn w)
  rw [line_turn o hw]
  exact left_mem_affineSpan_pair ..

lemma next_separate (o : Planar A k L) (s : separateLines L) : separateLines (nextTable L) := by
  intro t ht u hu e
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  rw [line_turn o hw,line_turn o hv] at e
  exact congrArg turn (s hw hv e)

lemma partners.sub (p : partners L T d) (s : U ⊆ T) : partners L U d := by
  obtain ⟨f,g,a,b⟩ := p
  refine ⟨f,g,?_,fun t ht => b t (s ht)⟩
  intro t ht i
  obtain ⟨h,n⟩ := mem_sdiff.mp (a t (s ht) i)
  exact mem_sdiff.mpr ⟨h,fun e => n (s e)⟩

lemma partners.zero (L : Latin) (T : Finset Triple) : partners L T 0 :=
  ⟨fun _ => id,fun _ => id,fun _ _ i => Fin.elim0 i,
    fun _ _ i => Fin.elim0 i⟩

lemma partners.trim (p : partners L T d) {b : ℕ} (le : b ≤ d) : partners L T b := by
  obtain ⟨f,g,a,v⟩ := p
  let i : Fin b ↪ Fin d := Fin.castLEEmb le
  exact ⟨f ∘ i,g ∘ i,fun t ht j => a t ht (i j),fun t ht =>
    (v t ht).comp i.injective⟩

end GreenBlocks
end

/- # Iterating returns while allowing the fixed coordinate to vary -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

variable {A : Finset P} {k d C D : ℕ} {L : Latin} {T U : Finset Triple}

def quietAll (T : Finset Triple) (n D : ℕ) :=
  quiet T n D ∧ quiet (spin T) n D ∧ quiet (spin (spin T)) n D

def packed (L : Latin) (T : Finset Triple) (d : ℕ) :=
  ∃ r s t : ℕ, r+s+t=d ∧ partners L T r ∧ partners (nextTable L) (spin T) s ∧
    partners (nextTable (nextTable L)) (spin (spin T)) t

lemma one_more (o : Planar A k L) (s : T ⊆ L.T) (p : partners L T d)
    (h : ¬ quiet T A.card D) :
    ∃ U ⊆ T, A.card^2 ≤ 27*D*U.card ∧ partners L U (d+1) := by
  unfold quiet at h
  push Not at h
  obtain ⟨f,g,a⟩ := h
  obtain ⟨U,sub,sz,gap⟩ := disjoint_return o s f g
  exact ⟨_,sub,a.le.trans ((Nat.mul_le_mul_left D sz).trans (le_of_eq (by ring))),
    p.add s sub gap⟩

lemma fresh_move (o : Planar A k L) (s : T ⊆ L.T) (p : packed L T d)
    (h : ¬ quietAll T A.card D) :
    ∃ U ⊆ T, A.card^2 ≤ 27*D*U.card ∧ packed L U (d+1) := by
  obtain ⟨a,b,c,e,l,m,r⟩ := p
  by_cases q : quiet T A.card D
  · have u := next_planar o
    have ts : spin T ⊆ (nextTable L).T := spin_sub s
    by_cases v : quiet (spin T) A.card D
    · obtain ⟨W,ws,sz,k⟩ := one_more (next_planar u) (spin_sub ts) r (fun x => h ⟨q,v,x⟩)
      have sub : spin W ⊆ T := by simpa only [spin_three] using spin_sub ws
      refine ⟨_,sub,by rwa [spin_card],a,b,c+1,by omega,l.sub sub,m.sub (spin_sub sub),?_⟩
      rwa [spin_three]
    obtain ⟨W,ws,sz,k⟩ := one_more u ts m v
    have sub : spin (spin W) ⊆ T := by simpa only [spin_three] using spin_sub (spin_sub ws)
    refine ⟨_,sub,by rwa [spin_card,spin_card],a,b+1,c,by omega,l.sub sub,?_,
      r.sub (spin_sub (spin_sub sub))⟩
    rwa [spin_three]
  obtain ⟨W,sub,sz,k⟩ := one_more o s l q
  exact ⟨W,sub,sz,a+1,b,c,by omega,k,m.sub (spin_sub sub),r.sub (spin_sub (spin_sub sub))⟩

/-- Each failure of the requested saving costs only a bounded factor. -/
def budgetAt (C : ℕ) (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => C
  | d+1 => 27*D (budgetAt C D d)

lemma iterate_moves (o : Planar A k L) (s : T ⊆ L.T) (dense : A.card^2 ≤ C*T.card)
    (D : ℕ → ℕ) (d : ℕ) :
    (∃ i < d, ∃ U ⊆ T, A.card^2 ≤ budgetAt C D i*U.card ∧
      quietAll U A.card (D (budgetAt C D i))) ∨
    (∃ U ⊆ T, A.card^2 ≤ budgetAt C D d*U.card ∧ packed L U d) := by
  induction d with
  | zero =>
    exact .inr ⟨T,Subset.rfl,dense,0,0,0,rfl,partners.zero ..,partners.zero ..,partners.zero ..⟩
  | succ d ih =>
    rcases ih with ⟨i,hi,U,us,du,q⟩|⟨U,us,du,p⟩
    · exact .inl ⟨i,Nat.lt_succ_of_lt hi,U,us,du,q⟩
    by_cases q : quietAll U A.card (D (budgetAt C D d))
    · exact .inl ⟨_,Nat.lt_succ_self _,_,us,du,q⟩
    obtain ⟨V,sub,sz,a⟩ := fresh_move o (us.trans s) p q
    exact .inr ⟨_,sub.trans us,sz,a⟩

end GreenBlocks
end

/- # A fixed-depth obstruction to Green 69 -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

def captured (A : Finset P) (c : ℝ) :=
  ∃ R ⊆ A, c*A.card ≤ R.card ∧ Green69.OnCubic R

def rounds (k : ℕ) := 3*(k+1)+1

theorem packed_cubic (k C : ℕ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple},
      Planar A k L → separateLines L → T ⊆ L.T → A.card^2 ≤ C*T.card →
      packed L T (rounds k) → captured A c := by
  obtain ⟨c,hc,h⟩ := moves_cubic k C hk
  refine ⟨c,hc,?_⟩
  intro A L T o sep s dense p
  obtain ⟨a,b,t,e,r,u,v⟩ := p
  unfold rounds at e
  have n := next_planar o
  have m := next_separate o sep
  by_cases ha : k+2 ≤ a
  · exact h o sep s dense ((r.trim ha).full s)
  by_cases hb : k+2 ≤ b
  · have x : spin T ⊆ (nextTable L).T := spin_sub s
    exact h n m x (by rwa [spin_card]) ((u.trim hb).full x)
  have x : spin (spin T) ⊆ (nextTable (nextTable L)).T := spin_sub (spin_sub s)
  exact h (next_planar n) (next_separate n m) x (by rwa [spin_card,spin_card])
    ((v.trim (show k+2 ≤ t by omega)).full x)

/-- If even one pair of endpoint functions has many nontrivial returns
on each dense subtable, the cubic follows. The required fraction of
returns may depend arbitrarily on the density of that subtable. -/
theorem quiet_alternative (k C : ℕ) (hk : 0 < k) (D : ℕ → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple},
      Planar A k L → separateLines L → T ⊆ L.T → A.card^2 ≤ C*T.card →
      captured A c ∨ ∃ i < rounds k, ∃ U ⊆ T, A.card^2 ≤ budgetAt C D i*U.card ∧
        quietAll U A.card (D (budgetAt C D i)) := by
  obtain ⟨c,hc,h⟩ := packed_cubic k (budgetAt C D (rounds k)) hk
  refine ⟨c,hc,?_⟩
  intro A L T o sep s dense
  rcases iterate_moves o s dense D (rounds k) with q|⟨U,us,du,p⟩
  · exact .inr q
  exact .inl (h o sep (us.trans s) du p)


end GreenBlocks
end

/- # Restriction to one representative per carrier line -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

variable {A : Finset P} {k C : ℕ} {L : Latin} {T : Finset Triple}

def restrictLatin (L : Latin) (T : Finset Triple) (s : T ⊆ L.T) : Latin :=
  ⟨L.A,L.B,L.C,T,s.trans L.sub,
    fun _ _ _ _ a b => L.xy _ _ _ _ (s a) (s b),
    fun _ _ _ _ a b => L.xz _ _ _ _ (s a) (s b),
    fun _ _ _ _ a b => L.yz _ _ _ _ (s a) (s b)⟩

lemma restrict_planar (o : Planar A k L) (s : T ⊆ L.T) :
    Planar A k (restrictLatin L T s) :=
  ⟨o.cap,o.rows,o.cols,o.out,o.one,o.two,o.three,fun _ h => o.col _ (s h)⟩

lemma clean (o : Planar A k L) :
    ∃ B : Latin, Planar A k B ∧ separateLines B ∧ B.T ⊆ L.T ∧ L.T.card ≤ B.T.card*(k*k) := by
  let W := L.T.image lineOf
  have bound : L.T.card ≤ W.card*(k*k) := by
    refine part_le_image (S:=L.T) (f:=lineOf) ?_
    intro t ht
    let l := lineOf t
    have d := o.cap_line l
    apply le_trans _ (Nat.mul_le_mul d d)
    rw [← card_product]
    apply card_le_card_of_injOn (fun u : Triple => (u.1,u.2.1))
    · intro u hu
      exact mem_product.mpr (o.first_two (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    intro u hu v hv e
    obtain ⟨x,y⟩ := Prod.mk.inj e
    have a : (u.1,u.2.1,u.2.2) ∈ L.T := (mem_filter.mp hu).1
    rw [x,y] at a
    exact Prod.ext x (Prod.ext y (L.xy _ _ _ _ a (mem_filter.mp hv).1))
  have pick (l : Line) (hl : l ∈ W) : ∃ t ∈ L.T, lineOf t=l := mem_image.mp hl
  choose! p mem val using pick
  have sub : W.image p ⊆ L.T := image_subset_iff.mpr mem
  refine ⟨restrictLatin L _ sub,restrict_planar o sub,?_,sub,?_⟩
  · intro t ht u hu e
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    exact congrArg p ((val _ hl).symm.trans (e.trans (val _ hm)))
  change L.T.card ≤ (W.image p).card*(k*k)
  have inj : Set.InjOn p (↑W : Set Line) :=
    fun _ h _ g e => (val _ h).symm.trans ((congrArg lineOf e).trans (val _ g))
  rwa [card_image_of_injOn inj]

def loss (k C : ℕ) := C*27*(k*(k-1))*(k*k)

lemma obtain_table (cap : Green69.AtMostOnLine k A) (d : A.card^2 ≤ C*Green69.numPairsWithThird A) :
    ∃ B : Latin, Planar A k B ∧ separateLines B ∧ A.card^2 ≤ loss k C*B.T.card := by
  obtain ⟨L,o,_,_,l⟩ := marked_latin A A cap
  rw [all_rich] at l
  obtain ⟨B,h,v,_,sz⟩ := clean o
  refine ⟨B,h,v,d.trans ?_⟩
  calc
    _ ≤ C*((27*(B.T.card*(k*k)))*(k*(k-1))) :=
      Nat.mul_le_mul_left C (l.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sz)))
    _ = _ := by unfold loss;ring

end GreenBlocks
end

/- # Green 69 reduces to tables with few returns under arbitrary endpoint maps -/

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)

namespace GreenBlocks

/-- The factor D is chosen after k and the inverse density C. One may
therefore impose any fixed amount of savings before proving capture. -/
def quietCase : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ D : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (A : Finset P) (L : Latin), Planar A k L → separateLines L →
      A.card^2 ≤ C*L.T.card → quietAll L.T A.card D → captured A c

lemma captured.mono {A : Finset P} {c e : ℝ} (h : captured A c) (le : e ≤ c) :
    captured A e := by
  obtain ⟨S,sub,sz,g⟩ := h
  exact ⟨S,sub,(mul_le_mul_of_nonneg_right le (by positivity)).trans sz,g⟩

lemma quiet_implies_tables (q : quietCase) (k C : ℕ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset P) (L : Latin), Planar A k L → separateLines L →
      A.card^2 ≤ C*L.T.card → captured A c := by
  choose D e pos h using fun B => q k B hk
  obtain ⟨c,hc,alt⟩ := quiet_alternative k C hk D
  let f (i : ℕ) := e (budgetAt C D i)
  have ne : (range (rounds k)).Nonempty :=
    ⟨0,mem_range.mpr (by unfold rounds;omega)⟩
  obtain ⟨j,_,mn⟩ := (range (rounds k)).exists_min_image f ne
  refine ⟨min c (f j),lt_min hc (pos _),?_⟩
  intro A L o sep d
  rcases alt o sep Subset.rfl d with t|⟨i,hi,U,us,du,quiet⟩
  · exact t.mono (min_le_left ..)
  have sp : separateLines (restrictLatin L U us) := fun _ a _ b => sep (us a) (us b)
  exact (h _ A _ (restrict_planar o us) sp du quiet).mono
    ((min_le_right ..).trans (mn _ (mem_range.mpr hi)))

theorem of_quiet (q : quietCase) : type_of% @Green69.green_69 := by
  intro k δ hd
  obtain ⟨C,mass⟩ := density_integer hd
  obtain ⟨c,hc,h⟩ := quiet_implies_tables q (k+1) (loss (k+1) C) (Nat.succ_pos _)
  refine ⟨c,hc,?_⟩
  intro A cap dense
  have cap' : Green69.AtMostOnLine (k+1) A :=
    fun S hs a => (cap S hs a).trans (Nat.le_succ _)
  obtain ⟨L,o,s,d⟩ := obtain_table cap' (mass _ _ dense)
  exact h A L o s d

lemma table_rich {k : ℕ} {A : Finset P} {L : Latin} (o : Planar A k L) :
    L.T.card ≤ Green69.numPairsWithThird A := by
  rw [Roles.pairs_eq]
  apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.1))
  · rintro ⟨x,y,z⟩ h
    obtain ⟨a,b,c,xy,zy,_⟩ := fan_data o h
    have zx : z ≠ x := (o.valid _ h).1.ne (show (2:Fin 3) ≠ 0 by decide)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,c⟩,xy,z,b,zx,zy,o.col _ h⟩
  rintro ⟨x,y,z⟩ h ⟨a,b,c⟩ m e
  change (x,y)=(a,b) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [L.xy _ _ _ _ h m]

theorem quiet_equivalent : quietCase ↔ (type_of% @Green69.green_69) := by
  refine ⟨of_quiet,?_⟩
  intro h k C _
  obtain ⟨c,hc,m⟩ := h k ((C:ℝ)+1)⁻¹ (by positivity)
  refine ⟨1,c,hc,?_⟩
  intro A L o _ d _
  apply m A o.cap
  apply (inv_mul_le_iff₀ (by positivity : 0 < (C:ℝ)+1)).mpr
  exact_mod_cast d.trans (Nat.mul_le_mul (Nat.le_succ _) (table_rich o))


end GreenBlocks
end
