import MixedRanks

/-! # An elementary Hilbert function criterion for the inverse orchard problem

Take any two injective labelings of the planar marks by vectors in
a real space of fixed dimension. In every row of triples sharing a
first mark, compare the polynomial evaluation rank on pairs of
terminal labels with that on either single terminal. Use bounds on
the individual exponents and allow arbitrary subsets of the row.

At a fixed upper bound on the two ratios of ranks, a dense family of
records with bounded line size has a positive proportion of complete
records on one common irreducible cubic. See GreenBox.controlled and
GreenBox.rank_capture. This proof uses only the elementary rank
arguments in the preceding files in addition to the earlier orchard
results. It does not use external sign bounds.
-/

/- # Dimension bounds for sums and pointwise multiplication -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
variable {I ι : Type} [Fintype ι] {A B S T : Finset I}
    {X Y : I → ι → ℝ} {e l : ι → ℕ} {a b : I} {f g : I → ℝ}
    {d m n i j r k J s : ℕ} {V F G : Submodule ℝ (I → ℝ)}

lemma sup_le (S : Finset I) (V F : Submodule ℝ (I → ℝ)) :
    cost (V ⊔ F) S ≤ cost V S + cost F S := by
  unfold cost onSample
  rw [Submodule.map_sup]
  apply le_trans (Nat.le_add_right _ _)
  exact le_of_eq (Submodule.finrank_sup_add_finrank_inf_eq ..)

omit [Fintype ι] in
lemma total_le (S : Finset I) (T : Finset ι) (V : ι → Submodule ℝ (I → ℝ))
    (h : ∀ i, cost (V i) S ≤ n) :
    cost (T.sup V) S ≤ T.card*n := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty,cost,onSample,Submodule.map_bot,finrank_bot];simp
  | @insert a T g ih =>
    rw [sup_insert,card_insert_of_notMem g,add_mul,one_mul,add_comm]
    exact (sup_le ..).trans (Nat.add_le_add (h a) ih)

def scale (f : I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun g := f*g
  map_add' _ _ := mul_add ..
  map_smul' _ _ := mul_smul_comm ..

lemma scale_cost (S : Finset I) (V : Submodule ℝ (I → ℝ)) (f : I → ℝ) :
    cost (V.map (scale f)) S ≤ cost V S := by
  have t : onSample (V.map (scale f)) S ≤ (onSample V S).map (scale (GreenEval.restrict S f)) := by
    rintro _ ⟨_,⟨g,b,rfl⟩,rfl⟩
    exact ⟨GreenEval.restrict S g,⟨g,b,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono t).trans (Submodule.finrank_map_le ..)

def copies (V : Submodule ℝ (I → ℝ)) (w : ι → I → ℝ) :=
  Finset.univ.sup fun i => V.map (scale (w i))

lemma copies_le (S : Finset I) (V : Submodule ℝ (I → ℝ)) (w : ι → I → ℝ) :
    cost (copies V w) S ≤ Fintype.card ι * cost V S :=
  total_le S univ _ (fun i => scale_cost S V (w i))

lemma mem_copies (w : ι → I → ℝ) (i : ι) (s : f ∈ V) : w i*f ∈ copies V w :=
  (show V.map (scale (w i)) ≤ copies V w from
    Finset.le_sup (f:=fun i => V.map (scale (w i))) (mem_univ i)) (show w i*f ∈ V.map (scale (w i))
      from ⟨f,s,rfl⟩)

end GreenBox
end

/- # Products and powers of polynomials with bounded individual exponents -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
variable {I ι : Type} [Fintype ι] {A B S T : Finset I}
    {X Y : I → ι → ℝ} {e l : ι → ℕ} {a b : I} {f g : I → ℝ}
    {d m n i j r k J s : ℕ} {V F G : Submodule ℝ (I → ℝ)}

def mon (X : I → ι → ℝ) (e : ι → ℕ) (a : I) := ∏ j, (X a j)^e j

def terms (X : I → ι → ℝ) (d : ℕ) : Set (I → ℝ) :=
  {f | ∃ e : ι → ℕ, (∀ j, e j ≤ d) ∧ f=mon X e}

def box (X : I → ι → ℝ) (d : ℕ) := Submodule.span ℝ (terms X d)

lemma mon_mem (X : I → ι → ℝ) (q : ∀ j, e j ≤ d) : mon X e ∈ box X d :=
  Submodule.subset_span ⟨e,q,rfl⟩

lemma mono (X : I → ι → ℝ) (h : d ≤ m) : box X d ≤ box X m := by
  apply Submodule.span_mono
  rintro _ ⟨e,z,rfl⟩
  exact ⟨e,fun i => (z i).trans h,rfl⟩

lemma mon_add (X : I → ι → ℝ) (e l : ι → ℕ) :
    mon X (e+l)=mon X e * mon X l := by
  ext i
  simp only [mon,Pi.add_apply,Pi.mul_apply,pow_add,prod_mul_distrib]

lemma one_mem (X : I → ι → ℝ) (d : ℕ) : (1 : I → ℝ) ∈ box X d := by
  have t : mon X 0 = 1 := by ext i; simp [mon]
  rw [← t]
  exact mon_mem _ (fun _ => Nat.zero_le _)

lemma mul_mem (a : f ∈ box X d) (b : g ∈ box X m) : f*g ∈ box X (d+m) := by
  induction a, b using Submodule.span_induction₂ with
  | mem_mem _ _ h t =>
    obtain ⟨e,u,rfl⟩ := h
    obtain ⟨l,v,rfl⟩ := t
    rw [← mon_add]
    exact mon_mem _ (fun i => Nat.add_le_add (u i) (v i))
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ p q => rw [add_mul]; exact Submodule.add_mem _ p q
  | add_right _ _ _ _ _ _ p q => rw [mul_add]; exact Submodule.add_mem _ p q
  | smul_left _ _ _ _ _ p => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ p
  | smul_right _ _ _ _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ p

lemma pow_mem (a : f ∈ box X d) (s : ℕ) : f^s ∈ box X (s*d) := by
  induction s with
  | zero => rw [pow_zero];exact one_mem X _
  | succ s ih => rw [pow_succ,Nat.succ_mul]; exact mul_mem ih a

end GreenBox
end

/- # A dimension comparison by splitting the exponents -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
variable {I ι : Type} [Fintype ι] {A B S T : Finset I}
    {X Y : I → ι → ℝ} {e l : ι → ℕ} {a b : I} {f g : I → ℝ}
    {d m n i j r k J s : ℕ} {V F G : Submodule ℝ (I → ℝ)}

def shift (X : I → ι → ℝ) (d k : ℕ) (u : ι → Fin k) :=
  mon X (fun j => (d+1)*(u j).val)

lemma dilate_le (X : I → ι → ℝ) (h : m < (d+1)*k) :
    box X m ≤ copies (box X d) (shift X d k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,q,rfl⟩
  let a (j) := e j%(d+1)
  have v (j) : e j/(d+1) < k := by
    rw [Nat.div_lt_iff_lt_mul (by omega),mul_comm]
    exact (q j).trans_lt h
  let u (j) : Fin k := ⟨_,v j⟩
  have b : mon X e=shift X d k u * mon X a := by
    rw [shift,← mon_add]
    congr 1
    ext j
    exact (Nat.div_add_mod (e j) (d+1)).symm
  rw [b]
  exact mem_copies _ u (mon_mem _ (fun j => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos d))))

lemma dilate (X : I → ι → ℝ) (S : Finset I) (h : m < (d+1)*k) :
    cost (box X m) S ≤ k^Fintype.card ι * cost (box X d) S := by
  apply (cost_mono (dilate_le X h) Subset.rfl).trans
  simpa only [Fintype.card_fun,Fintype.card_fin] using copies_le S (box X d) (shift X d k)

lemma zero_cost (X : I → ι → ℝ) (S : Finset I) : cost (box X 0) S ≤ 1 := by
  rcases S.eq_empty_or_nonempty with z|⟨a,u⟩
  · rw [z,cost_empty];omega
  have h : controls (box X 0) {a} S := by
    intro f w
    have q : ∀ i, f i=f a := by
      induction w using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨e,t,rfl⟩ := h
        have v (j) : e j=0 := Nat.eq_zero_of_le_zero (t _)
        simp [mon,v]
      | zero => simp
      | add _ _ _ _ h g => intro i;rw [Pi.add_apply,Pi.add_apply,h i,g i]
      | smul _ _ _ g => intro i;rw [Pi.smul_apply,Pi.smul_apply,g i]
    exact fun z i _ => (q i).trans (z a (mem_singleton_self _))
  simpa using h.card (singleton_subset_iff.mpr u)

def levels (X : I → ι → ℝ) (i : ℕ) := box X (2^i)

lemma slow_levels (X : I → ι → ℝ) : slow (levels X) (2^Fintype.card ι) := by
  constructor
  · intro S
    apply (dilate X S (d:=0) (k:=2) (m:=2^0) (by decide)).trans
    simpa using Nat.mul_le_mul_left (2^Fintype.card ι) (zero_cost X S)
  intro i S
  exact dilate X S (by rw [pow_succ];omega : 2^(i+1)<(2^i+1)*2)

end GreenBox
end

/- # A degree-one test separates any two distinct labels -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBox

open Module GreenEval
variable {I ι : Type} [Fintype ι] {A B S T : Finset I}
    {X Y : I → ι → ℝ} {e l : ι → ℕ} {a b : I} {f g : I → ℝ}
    {d m n i j r k J s : ℕ} {V F G : Submodule ℝ (I → ℝ)}

lemma coord (X : I → ι → ℝ) (j : ι) (h : 0 < d) :
    (fun a => X a j) ∈ box X d := by
  let e (i : ι) := if i=j then 1 else 0
  have t : (fun a => X a j) = mon X e := by
    ext a
    simp [mon,e,pow_ite]
  rw [t]
  exact mon_mem _ (fun i => by unfold e;split <;>omega)

lemma one_point (X : I → ι → ℝ) (s : S.card ≤ 1) (d : ℕ) :
    free (box X d) S := by
  rcases S.eq_empty_or_nonempty with z|⟨a,u⟩
  · rw [z];exact empty_free _
  intro f
  refine ⟨f a • (1 : I → ℝ),(box X d).smul_mem _ (one_mem X d),?_⟩
  intro i h
  simp [(Finset.card_le_one.mp s) i h a u]

theorem filtered (inj : Set.InjOn X (↑A : Set I)) : Filtered (levels X) A := by
  constructor
  · intro j S sub w
    rcases S.eq_empty_or_nonempty with z|⟨a,u⟩
    · rw [z];exact empty_free _
    have c : (S.erase a).card ≤ 1 := by rw [card_erase_of_mem u];omega
    rcases (S.erase a).eq_empty_or_nonempty with e|⟨b,h⟩
    · exact one_point X (by have := card_erase_of_mem u;rw [e,card_empty] at this;omega) _
    obtain ⟨n,g⟩ := mem_erase.mp h
    obtain ⟨i,p⟩ := Function.ne_iff.mp (inj.ne (sub u) (sub g) n.symm)
    have q := (box X (2^j)).sub_mem (coord X i (by positivity))
      ((box X _).smul_mem (X b i) (one_mem X _))
    have l := (one_point X c (2^j)).extend (a:=a) q
      (fun r t => by simp [(Finset.card_le_one.mp c) r t b h]) (by simpa [sub_eq_zero] using p)
    exact (insert_erase u) ▸ l
  intro j f g h k
  rw [levels,pow_succ,mul_two]
  exact mul_mem g k

end GreenBox
end

/- # The mixed tests are box polynomials on paired labels -/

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

def joint (X Y : P → ι → ℝ) (x y : I → P) (d : ℕ) :=
  Submodule.span ℝ {h : I → ℝ | ∃ f ∈ box X d, ∃ g ∈ box Y d,
    h = fun i => f (x i)*g (y i)}

def distortion (X Y : P → ι → ℝ) (x y : I → P) (T : Finset I) (J : ℕ) :=
  ∀ d : ℕ, 0 < d → ∀ B ⊆ T,
    cost (joint X Y x y d) B ≤ J*cost (box X d) (B.image x)

lemma joint_tests (X Y : P → ι → ℝ) (x y : I → P) (i : ℕ)
    (p : 0 < s) (h : k ≤ s) (l : r ≤ s) :
    tests (levels X) (levels Y) x y i k r (joint X Y x y ((2*s)*2^i)) := by
  intro j u f a g b w z
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) u
  have t : k*2^i ≤ 2*s*2^i := Nat.mul_le_mul_right _ (by omega)
  have e : r*2^j+2^j ≤ 2*s*2^i := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul (by omega) v
  apply Submodule.subset_span
  refine ⟨f^k,mono X t (pow_mem a k),g^r*w,mono Y e (mul_mem (pow_mem b r) z),?_⟩
  ext i
  simp only [Pi.mul_apply,Pi.pow_apply,mul_assoc]

lemma distortion.pays_for (v : distortion X Y x y T J)
    (p : 0 < s) (h : k ≤ s) (l : r ≤ s) :
    pays (levels X) (levels Y) T x y k r
      ((J*2^Fintype.card ι)*s^Fintype.card ι) := by
  intro i B u
  refine ⟨_,joint_tests X Y x y i p h l,?_⟩
  apply (v _ (by positivity) _ u).trans
  rw [mul_assoc J (2^Fintype.card ι) (s^Fintype.card ι),← mul_pow]
  have e : 2*s*2^i < (2^i+1)*(2*s) := by
    rw [mul_comm (2*s) (2^i),add_mul,one_mul]
    omega
  rw [mul_assoc J ((2*s)^Fintype.card ι)]
  exact Nat.mul_le_mul_left _ (dilate X _ e)

end GreenBox
end

/- # Cubic capture for arbitrary labels with bounded Hilbert function ratios -/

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

/-- The injections need not depend algebraically on the marks. At each
center, test all subsets of the pairs of remaining labels. For each
positive exponent bound, the rank of the evaluations in both labels is
at most J times the rank in either single label. -/
def controlled (A : Finset P) (W : Finset Triple) (X Y : P → ι → ℝ) (J : ℕ) :=
  Set.InjOn X (↑A : Set P) ∧ Set.InjOn Y (↑A : Set P) ∧
  ∀ a, distortion X Y middle last (leftStar W a) J ∧
    distortion Y X last middle (leftStar W a) J

lemma controlled.model (p : controlled A W X Y J) :
    Model A W (levels X) (levels Y) (J*2^Fintype.card ι) (2^Fintype.card ι) (Fintype.card ι) := by
  refine ⟨filtered p.1,filtered p.2.1,slow_levels _,slow_levels _,?_,?_⟩
  · intro a s sp
    exact (p.2.2 a).1.pays_for sp sp le_rfl
  intro a s sp
  exact (p.2.2 a).2.pays_for sp le_rfl sp

/-- At fixed line cap, positive density and fixed label dimension,
bounded Hilbert function ratios force one irreducible cubic carrying
a positive proportion of the complete selected triples. -/
theorem rank_capture (k C J d : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {W : Finset Triple}
      {ι : Type} [Fintype ι] {X Y : P → ι → ℝ},
      Fintype.card ι=d → N ≤ A.card → Green69.AtMostOnLine k A → triples A W →
      A.card^2 ≤ C*W.card → controlled A W X Y J → richCopy W A.card K := by
  obtain ⟨K,N,z,a⟩ := model_capture k C (J*2^d) (2^d) d hk hc (by positivity) (by positivity)
  refine ⟨K,N,z,?_⟩
  intro A W ι u X Y e n cap t b h
  subst d
  exact a n cap t b h.model


end GreenBox
end
