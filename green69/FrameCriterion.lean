import OneEquation

/-! # Correlation matrices and cubic capture

For a dense core, assign a real unit vector to each mark in each of
the two terminal roles. Bound the sums of squared correlations at
each mark by 4m. On each row take the product of the first correlation
with the s-th power of the second. If this matrix has rank at most
J times s^d times n/m, a single irreducible cubic captures a positive
proportion of the complete triples.

See GreenFrames.poly_core. The rank assumption is needed at only
one sufficiently large fixed scale and exponent. The proof uses
a trace inequality from the cited earlier LTS work on Erdős 104.
-/

/- # A rank inequality for kernels on a finite sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
section
open scoped BigOperators Matrix
open Finset Matrix Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/Erdos104.erdos_104.R3.H2.lean#L513-L534 (via LTS Wiki)
theorem trace_sq_le_rank_mul_trace_mul_self
    (G : Matrix ι ι ℝ) (hG : G.IsHermitian) :
    G.trace ^ 2 ≤ (G.rank : ℝ) * (G * G).trace := by
  classical
  have hsq : (G * G).trace = ∑ i, (hG.eigenvalues i)^2 := by
    conv_lhs => rw [hG.spectral_theorem, ← map_mul, conjStarAlgAut_apply,
      trace_mul_cycle, coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp [pow_two]
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun i => if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0) hG.eigenvalues
  have h1 : ∀ i, (if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0) * hG.eigenvalues i =
      hG.eigenvalues i := by
    intro i
    by_cases hi : hG.eigenvalues i = 0 <;> simp [hi]
  have h2 : ∀ i, (if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0)^2 =
      (if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0) := by
    intro i
    split <;> norm_num
  simp only [h1, h2] at hc
  rw [Finset.sum_boole] at hc
  rw [hsq, hG.trace_eq_sum_eigenvalues, hG.rank_eq_card_non_zero_eigs]
  simpa [Fintype.card_subtype] using hc
end

variable {I : Type}

def onSet (V : Finset I) (f : I → I → ℝ) : Matrix (↥V) (↥V) ℝ :=
  Matrix.of (fun i j => f i.1 j.1)

lemma trace_lower (V : Finset I) {f : I → I → ℝ}
    (sym : ∀ i ∈ V, ∀ j ∈ V, f i j=f j i)
    (diag : ∀ i ∈ V, f i i=1) :
    (V.card:ℝ)^2 ≤ ((onSet V f).rank:ℝ) * (∑ i ∈ V, ∑ j ∈ V, (f i j)^2) := by
  let G := onSet V f
  have sm : G.IsHermitian := by
    ext i j
    simpa [G,onSet] using sym j j.property i i.property
  have h : G.trace = (V.card:ℝ) := by
    have d (i : ↥V) : G i i=1 := diag _ i.property
    simp [Matrix.trace,d]
  have q : (G*G).trace = ∑ i ∈ V, ∑ j ∈ V, (f i j)^2 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,G,onSet,Matrix.of_apply]
    rw [← sum_attach V]
    apply sum_congr rfl
    intro i _
    rw [← sum_attach V]
    apply sum_congr rfl
    intro j _
    rw [sym j j.property i i.property,sq]
  have v := trace_sq_le_rank_mul_trace_mul_self G sm
  rwa [h,q] at v

end GreenFrames
end

/- # Many pairs of close records give a small set of useful pivots -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}

def fans (T : Finset Triple) (g : Triple → Triple → Prop) (u : Triple) :=
  T.filter fun v => u.1=v.1 ∧ g u v

def pairs (T : Finset Triple) (g : Triple → Triple → Prop) :=
  bundle T (fans T g)

variable {g : Triple → Triple → Prop} {V : P → Finset P}

lemma pairs_card (T : Finset Triple) (g : Triple → Triple → Prop) :
    (pairs T g).card=∑ u ∈ T, (fans T g u).card := bundle_size ..

lemma square_fans (o : Planar A k L) (sub : T ⊆ L.T)
    (inV : ∀ u ∈ T, ∀ v ∈ fans T g u, v.2.1 ∈ V u.2.1)
    (inR : ∀ u ∈ T, ∀ v ∈ fans T g u, ∀ w ∈ fans T g u, (v.2.2,w.2.2) ∈ R) :
    ∑ u ∈ T, (fans T g u).card^2 ≤
      ∑ b ∈ A, (linked (palette T (V b)) R).card := by
  let W (u : Triple) := fans T g u ×ˢ fans T g u
  have e : ∑ u ∈ T, (fans T g u).card^2=(bundle T W).card := by
    simp [bundle_size,W,card_product,sq]
  rw [e,← bundle_size]
  apply card_le_card_of_injOn (fun a => (a.1.2.1,a.2))
  · intro r hr
    obtain ⟨h,j⟩ := mem_bundle.mp hr
    obtain ⟨p,q⟩ := mem_product.mp j
    have a (v) (z : v ∈ fans T g r.1) : v ∈ palette T (V r.1.2.1) :=
      mem_filter.mpr ⟨(mem_filter.mp z).1,inV _ h _ z⟩
    exact mem_bundle.mpr ⟨(valid_all o (sub h)).2.1,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨a _ p,a _ q⟩,(mem_filter.mp p).2.1.symm.trans (mem_filter.mp q).2.1⟩,
      inR _ h _ p _ q⟩⟩
  intro r hr t ht e
  obtain ⟨w,z⟩ := Prod.mk.inj e
  obtain ⟨a,p⟩ := mem_bundle.mp hr
  obtain ⟨b,q⟩ := mem_bundle.mp ht
  have u := (mem_filter.mp (mem_product.mp p).1).2.1
  have v := (mem_filter.mp (mem_product.mp q).1).2.1
  rw [z] at u
  have eq := u.trans v.symm
  have h : (r.1.1,r.1.2.1,r.1.2.2) ∈ L.T := sub a
  rw [eq,w] at h
  exact Prod.ext (Prod.ext eq (Prod.ext w (L.xy _ _ _ _ h (sub b)))) z

end GreenFrames
end

/- # The second moment at a chosen pivot -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {g : Triple → Triple → Prop} {V : P → Finset P}

lemma pick_fan (o : Planar A k L) (sub : T ⊆ L.T) (np : 0 < A.card)
    (inV : ∀ u ∈ T, ∀ v ∈ fans T g u, v.2.1 ∈ V u.2.1)
    (inR : ∀ u ∈ T, ∀ v ∈ fans T g u, ∀ w ∈ fans T g u, (v.2.2,w.2.2) ∈ R)
    (many : A.card^2*m ≤ C*(pairs T g).card) :
    ∃ b ∈ A, A.card*m^2 ≤ C^2*(linked (palette T (V b)) R).card := by
  let f (z : P) := (linked (palette T (V z)) R).card
  obtain ⟨b,hb,w⟩ := A.exists_max_image f (card_pos.mp np)
  refine ⟨b,hb,?_⟩
  have v : T.card ≤ A.card^2 := by
    rw [sq]
    exact (card_le_card sub).trans (L.size.trans (Nat.mul_le_mul (card_le_card o.rows)
      (card_le_card o.cols)))
  have a : (pairs T g).card^2 ≤ A.card^2*(A.card*f b) := by
    have q := sum_mul_sq_le_sq_mul_sq T (fun _ => 1) (fun u => (fans T g u).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at q
    rw [pairs_card]
    exact q.trans (Nat.mul_le_mul v ((square_fans o sub inV inR).trans (sum_le_card_nsmul _ _ _ w)))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos np 3)
  calc
    _ = (A.card^2*m)^2 := by ring
    _ ≤ (C*(pairs T g).card)^2 := Nat.pow_le_pow_left many 2
    _ ≤ C^2*(A.card^2*(A.card*f b)) := by rw [mul_pow];exact Nat.mul_le_mul_left _ a
    _ = _ := by unfold f;ring

def budget (C H : ℕ) := C^2*H^2

lemma pick_scaled (o : Planar A k L) (sub : T ⊆ L.T) (np : 0 < A.card)
    (inV : ∀ u ∈ T, ∀ v ∈ fans T g u, v.2.1 ∈ V u.2.1)
    (inR : ∀ u ∈ T, ∀ v ∈ fans T g u, ∀ w ∈ fans T g u, (v.2.2,w.2.2) ∈ R)
    (many : A.card^2*m ≤ C*(pairs T g).card) (H : ℕ) :
    ∃ b ∈ A, A.card*(H*m)^2 ≤ budget C H*(linked (palette T (V b)) R).card := by
  obtain ⟨b,hb,z⟩ := pick_fan o sub np inV inR many
  refine ⟨b,hb,?_⟩
  unfold budget
  linarith only [Nat.mul_le_mul_left (H^2) z]

end GreenFrames
end

/- # A sparse relation with many close pairs forces cubic capture -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {g : Triple → Triple → Prop} {V : P → Finset P}

structure Useful (A : Finset P) (T : Finset Triple) (g : Triple → Triple → Prop)
    (V : P → Finset P) (R : Finset (P × P)) (C H J m : ℕ) : Prop where
  sub : ∀ b ∈ A, V b ⊆ A
  small : ∀ b ∈ A, (V b).card ≤ H*m
  cost : R.card ≤ J*(A.card*m)
  pivot : ∀ u ∈ T, ∀ v ∈ fans T g u, v.2.1 ∈ V u.2.1
  tips : ∀ u ∈ T, ∀ v ∈ fans T g u, ∀ w ∈ fans T g u, (v.2.2,w.2.2) ∈ R
  many : A.card^2*m ≤ C*(pairs T g).card

theorem useful_curve (k C H J : ℕ) (hk : 0 < k) (hc : 0 < C) (hh : 0 < H) (hj : 0 < J) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ d : ℕ, ∀ {A : Finset P} {L : Latin} {T : Finset Triple}
      {g : Triple → Triple → Prop} {V : P → Finset P} {R : Finset (P × P)},
      0 < A.card → Planar A k L → T ⊆ L.T → Useful A T g V R C H J m →
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        A.card ≤ 4*((budget C H)^2*J)*(GreenRect.zerosIn A F).card := by
  obtain ⟨b,h⟩ := linked_curve k (budget C H) J hk (by unfold budget;positivity) hj
  refine ⟨b,?_⟩
  intro m big
  have sm : m ≤ H*m := Nat.le_mul_of_pos_left _ hh
  obtain ⟨d,q⟩ := h (H*m) (big.trans sm)
  refine ⟨d,?_⟩
  intro A L T g V R np o sub e
  obtain ⟨x,p,t⟩ := pick_scaled o sub np e.pivot e.tips e.many H
  exact q o ((show palette T (V x) ⊆ T from filter_subset ..).trans sub)
    (fun _ z => (mem_filter.mp z).2) (e.sub _ p) (e.small _ p)
    (e.cost.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sm))) t

theorem useful_core (k D C H J : ℕ) (hk : 0 < k) (hd : 0 < D) (hc : 0 < C)
    (hh : 0 < H) (hj : 0 < J) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin}
      {g : Triple → Triple → Prop} {V : P → Finset P} {R : Finset (P × P)},
      N ≤ A.card → Planar A k L → core A L.T D →
      Useful A L.T g V R C H J m → richCopy L.T A.card K := by
  obtain ⟨b,h⟩ := useful_curve k C H J hk hc hh hj
  refine ⟨b,?_⟩
  intro m big
  obtain ⟨d,q⟩ := h m big
  let r := 4*((budget C H)^2*J)
  obtain ⟨K,N,kp,t⟩ := factor_capture k (r*D) d hk (by unfold r budget;positivity)
  refine ⟨K,N+1,kp,?_⟩
  intro A L g V R n o a e
  obtain ⟨F,u,v,z⟩ := q (by omega) o Subset.rfl e
  have c := a _ (show GreenRect.zerosIn A F ⊆ A from filter_subset ..)
  have f : A.card^2 ≤ r*D*(incident L.T (GreenRect.zerosIn A F)).card := by
    change A.card ≤ r*_ at z
    linarith only [Nat.mul_le_mul_left A.card z,Nat.mul_le_mul_left r c]
  obtain ⟨G,ir,_,y⟩ := t (by omega) o Subset.rfl u v f
  exact ⟨G,ir,y⟩

end GreenFrames
end

/- # Sparse neighborhoods from normalized correlations -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {p q : P → P → ℝ} {e u v : Triple}

structure IsFrame (A : Finset P) (m : ℕ) (p : P → P → ℝ) : Prop where
  diag : ∀ a ∈ A, p a a=1
  sym : ∀ a ∈ A, ∀ b ∈ A, p a b=p b a
  le : ∀ a ∈ A, ∀ b ∈ A, p a b^2 ≤ 1
  mass : ∀ a ∈ A, ∑ b ∈ A, p a b^2 ≤ 4*(m:ℝ)
  meet : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, 3 ≤ 4*p a b^2 → 3 ≤ 4*p a c^2 → 1 ≤ 4*p b c^2

def near (A : Finset P) (p : P → P → ℝ) (H : ℕ) (x : P) :=
  A.filter fun y => 1 ≤ (H:ℝ)*p x y^2

def closePairs (A : Finset P) (q : P → P → ℝ) := bundle A (near A q 4)

def close (p q : P → P → ℝ) (H : ℕ) (u v : Triple) :=
  1 ≤ (H:ℝ)*p u.2.1 v.2.1^2 ∧ 3 ≤ 4*q u.2.2 v.2.2^2

lemma IsFrame.near_size (f : IsFrame A m p) (H : ℕ) (a : P) (h : a ∈ A) :
    (near A p H a).card ≤ (4*H)*m := by
  let V := near A p H a
  have v : V ⊆ A := filter_subset ..
  have e : (V.card:ℝ) ≤ (4*(H:ℝ))*m := calc
    _ = ∑ _ ∈ V, (1:ℝ) := by simp
    _ ≤ ∑ y ∈ V, (H:ℝ)*p a y^2 := sum_le_sum (fun _ z => (mem_filter.mp z).2)
    _ ≤ ∑ y ∈ A, (H:ℝ)*p a y^2 := sum_le_sum_of_subset_of_nonneg v (by intros;positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (f.mass _ h) (Nat.cast_nonneg (α:=ℝ) H)]
  exact_mod_cast e

lemma IsFrame.close_size (f : IsFrame A m p) :
    (closePairs A p).card ≤ 16*(A.card*m) := by
  rw [closePairs,bundle_size]
  apply (sum_le_card_nsmul _ _ _ (f.near_size 4)).trans
  rw [smul_eq_mul]
  exact le_of_eq (by ring)

lemma useful_of_close (o : Planar A k L) (f : IsFrame A m p) (h : IsFrame A m q)
    (many : A.card^2*m ≤ C*(pairs L.T (close p q H)).card) :
    Useful A L.T (close p q H) (near A p H) (closePairs A q) C (4*H) 16 m := by
  refine ⟨fun _ _ => filter_subset ..,f.near_size H,h.close_size,?_,?_,many⟩
  · intro u _ v hv
    obtain ⟨a,_,l,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(valid_all o a).2.1,l⟩
  intro u hu v hv w hw
  obtain ⟨a,_,_,l⟩ := mem_filter.mp hv
  obtain ⟨b,_,_,r⟩ := mem_filter.mp hw
  have x := (valid_all o a).2.2
  have y := (valid_all o b).2.2
  refine mem_bundle.mpr ⟨x,mem_filter.mpr ⟨y,?_⟩⟩
  norm_num
  exact h.meet _ (valid_all o hu).2.2 _ x _ y l r

end GreenFrames
end

/- # Truncating the energy to the pairs close in both frames -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {p q : P → P → ℝ} {e u v : Triple}

def kernel (p q : P → P → ℝ) (s : ℕ) (u v : Triple) :=
  p u.2.1 v.2.1 * (q u.2.2 v.2.2)^s

def cheap (H s : ℕ) := 0 < s ∧ (H:ℝ)*(3/4:ℝ)^s ≤ 1

lemma cut_energy {a b : ℝ} (t : cheap H s) (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) :
    (H:ℝ)*(a*b^s)^2 ≤
      (if 1 ≤ (H:ℝ)*a^2 ∧ 3 ≤ 4*b^2 then (H:ℝ) else 0)+a^2+b^2 := by
  rw [mul_pow,← pow_mul,mul_comm s,pow_mul]
  have z : (b^2)^s ≤ b^2 :=
    pow_le_of_le_one (sq_nonneg _) hb t.1.ne'
  split
  · have l := mul_le_mul ha (z.trans hb) (pow_nonneg (sq_nonneg _) s) zero_le_one
    rw [one_mul] at l
    exact (mul_le_of_le_one_right (Nat.cast_nonneg H) l).trans (by nlinarith [sq_nonneg a,sq_nonneg b])
  next n =>
    by_cases q : 1 ≤ (H:ℝ)*a^2
    · have lo : b^2 ≤ 3/4 := by linarith only [show ¬3 ≤ 4*b^2 from fun e => n ⟨q,e⟩]
      have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg b) lo s)
        (Nat.cast_nonneg (α:=ℝ) H)).trans t.2
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a),sq_nonneg b]
    have l := mul_le_of_le_one_left (pow_nonneg (sq_nonneg b) s) (le_of_not_ge q)
    linarith only [l,z,sq_nonneg a]

lemma field_mass (f : IsFrame A m p) (a : P) (ha : a ∈ A)
    {r : Triple → P} (inj : Set.InjOn r (↑T : Set Triple)) (h : ∀ t ∈ T, r t ∈ A) :
    ∑ t ∈ T, p a (r t)^2 ≤ 4*(m:ℝ) := by
  have v : T.image r ⊆ A := image_subset_iff.mpr h
  have q := sum_le_sum_of_subset_of_nonneg (f:=fun y => p a y^2) v (by intros;positivity)
  rw [sum_image inj] at q
  exact q.trans (f.mass _ ha)

lemma mid_inj (L : Latin) (a : P) :
    Set.InjOn (fun t : Triple => t.2.1) (↑(leftStar L.T a) : Set Triple) := by
  intro t ht u hu e
  obtain ⟨l,y⟩ := mem_filter.mp ht
  obtain ⟨r,z⟩ := mem_filter.mp hu
  have t' : (t.1,t.2.1,t.2.2) ∈ L.T := l
  change t.2.1=u.2.1 at e
  have q := y.trans z.symm
  rw [e,q] at t'
  exact Prod.ext q (Prod.ext e (L.xy _ _ _ _ t' r))

lemma last_inj (L : Latin) (a : P) :
    Set.InjOn (fun t : Triple => t.2.2) (↑(leftStar L.T a) : Set Triple) := by
  intro t ht u hu e
  obtain ⟨l,y⟩ := mem_filter.mp ht
  obtain ⟨r,z⟩ := mem_filter.mp hu
  exact xz_inj (show L.T ⊆ L.T from Subset.rfl) l r (y.trans z.symm) e

end GreenFrames
end

/- # The energy per row and the number of near neighbors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {p q : P → P → ℝ} {e u v : Triple}

lemma from_star (h : u ∈ leftStar T a) (g : Triple → Triple → Prop) :
    (leftStar T a).filter (g u) = fans T g u := by
  ext v
  have e : u.1=a := (mem_filter.mp h).2
  simp only [fans,leftStar,mem_filter,e,and_assoc]
  rw [eq_comm (a:=v.1) (b:=a)]

lemma near_row (o : Planar A k L) (f : IsFrame A m p) (h : IsFrame A m q)
    (t : cheap H s) (hu : u ∈ leftStar L.T a) :
    (H:ℝ)*(∑ v ∈ leftStar L.T a, kernel p q s u v^2) ≤
      H*((fans L.T (close p q H) u).card:ℝ) + 8*m := by
  have z := valid_all o (mem_filter.mp hu).1
  have l := field_mass f _ z.2.1 (mid_inj L a)
    (fun _ g => (valid_all o (mem_filter.mp g).1).2.1)
  have r := field_mass h _ z.2.2 (last_inj L a)
    (fun _ g => (valid_all o (mem_filter.mp g).1).2.2)
  rw [mul_sum]
  have bd (v) (hv : v ∈ leftStar L.T a) :
      (H:ℝ)*kernel p q s u v^2 ≤
        (if close p q H u v then (H:ℝ) else 0)+p u.2.1 v.2.1^2+q u.2.2 v.2.2^2 := by
    have d := valid_all o (mem_filter.mp hv).1
    convert! cut_energy t (f.le _ z.2.1 _ d.2.1) (h.le _ z.2.2 _ d.2.2) using 4
  apply (sum_le_sum bd).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,from_star hu (close p q H),sum_const,nsmul_eq_mul]
  linarith only [l,r]

def rowEnergy (T : Finset Triple) (p q : P → P → ℝ) (s : ℕ) (a : P) :=
  ∑ u ∈ leftStar T a, ∑ v ∈ leftStar T a, kernel p q s u v ^ 2

def rowRank (T : Finset Triple) (p q : P → P → ℝ) (s : ℕ) (a : P) :=
  (onSet (leftStar T a) (kernel p q s)).rank

lemma energy_le (o : Planar A k L) (f : IsFrame A m p) (h : IsFrame A m q)
    (t : cheap H s) (a : P) :
    (H:ℝ)*rowEnergy L.T p q s a ≤
      H*(∑ u ∈ leftStar L.T a, ((fans L.T (close p q H) u).card:ℝ)) +
        (leftStar L.T a).card*(8*(m:ℝ)) := by
  rw [rowEnergy,mul_sum]
  apply (sum_le_sum (fun u hu => near_row o f h t hu)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]

lemma energy_ge (o : Planar A k L) (f : IsFrame A m p) (h : IsFrame A m q)
    (s : ℕ) (a : P) :
    ((leftStar L.T a).card:ℝ)^2 ≤ (rowRank L.T p q s a:ℝ)*rowEnergy L.T p q s a := by
  apply trace_lower
  · intro u hu v hv
    have z := valid_all o (mem_filter.mp hu).1
    have w := valid_all o (mem_filter.mp hv).1
    rw [kernel,kernel,f.sym _ z.2.1 _ w.2.1,h.sym _ z.2.2 _ w.2.2]
  intro u hu
  have z := valid_all o (mem_filter.mp hu).1
  rw [kernel,f.diag _ z.2.1,h.diag _ z.2.2,one_pow,mul_one]

end GreenFrames
end

/- # An upper bound from neighbors and a lower bound from rank -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {p q : P → P → ℝ} {e u v : Triple}

def Energy (A : Finset P) (T : Finset Triple) (p q : P → P → ℝ) (s : ℕ) :=
  ∑ a ∈ A, rowEnergy T p q s a

lemma sum_rows (o : Planar A k L) :
    ∑ a ∈ A, ((leftStar L.T a).card:ℝ) = L.T.card := by
  exact_mod_cast (card_eq_sum_card_fiberwise (s:=L.T) (t:=A) (f:=Prod.fst)
    (fun _ z => (valid_all o z).1)).symm

lemma sum_fans (o : Planar A k L) (g : Triple → Triple → Prop) :
    ∑ a ∈ A, (∑ u ∈ leftStar L.T a, ((fans L.T g u).card:ℝ)) = (pairs L.T g).card := by
  rw [pairs_card,Nat.cast_sum]
  exact sum_fiberwise_of_maps_to (g:=Prod.fst) (fun _ z => (valid_all o z).1) _

lemma upper (o : Planar A k L) (f : IsFrame A m p) (h : IsFrame A m q)
    (t : cheap H s) :
    (H:ℝ)*Energy A L.T p q s ≤ H*((pairs L.T (close p q H)).card:ℝ)+
      (A.card:ℝ)^2*(8*(m:ℝ)) := by
  have v : (L.T.card:ℝ) ≤ (A.card:ℝ)^2 := by
    exact_mod_cast L.size.trans (show L.A.card*L.B.card ≤ A.card^2 from
      by rw [sq];exact Nat.mul_le_mul (card_le_card o.rows) (card_le_card o.cols))
  rw [Energy,mul_sum]
  apply (sum_le_sum (fun a _ => energy_le o f h t a)).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_rows o,sum_fans o]
  exact add_le_add_right (mul_le_mul_of_nonneg_right v (by positivity)) _

lemma lower (o : Planar A k L) (f : IsFrame A m p) (h : IsFrame A m q)
    (small : ∀ a ∈ A, rowRank L.T p q s a*m ≤ J*A.card) :
    (L.T.card:ℝ)^2*m ≤ (A.card:ℝ)*(J*(A.card:ℝ)*Energy A L.T p q s) := by
  have b (a) (ha : a ∈ A) :
      ((leftStar L.T a).card:ℝ)^2*m ≤ (J:ℝ)*A.card*rowEnergy L.T p q s a := by
    apply (mul_le_mul_of_nonneg_right (energy_ge o f h s a) (Nat.cast_nonneg m)).trans
    rw [mul_right_comm]
    have w : 0 ≤ rowEnergy L.T p q s a := by unfold rowEnergy;positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small a ha) w
  have v := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun a => ((leftStar L.T a).card:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_rows o] at v
  apply (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg m)).trans
  rw [mul_assoc,Energy,mul_sum,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum b) (Nat.cast_nonneg _)

end GreenFrames
end

/- # A low rank criterion independent of the source of the frames -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {p q : P → P → ℝ} {e u v : Triple}

lemma many_close (np : 0 < A.card) (o : Planar A k L) (den : A.card^2 ≤ C*L.T.card)
    (f : IsFrame A m p) (h : IsFrame A m q) (t : cheap (16*(C^2*J)) s)
    (small : ∀ a ∈ A, rowRank L.T p q s a*m ≤ J*A.card) :
    A.card^2*m ≤ 2*(C^2*J)*(pairs L.T (close p q (16*(C^2*J)))).card := by
  have v := lower o f h small
  have r : 0 < (A.card:ℝ) := by exact_mod_cast np
  have c : (A.card:ℝ)^2 ≤ C*(L.T.card:ℝ) := by exact_mod_cast den
  have b : (A.card:ℝ)^2*m ≤ (C:ℝ)^2*J*Energy A L.T p q s := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos r)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) c 2)
      (Nat.cast_nonneg (α:=ℝ) m),mul_le_mul_of_nonneg_left v (sq_nonneg (C:ℝ))]
  have w := upper o f h t
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at w
  have y : (A.card:ℝ)^2*m ≤
      2*((C:ℝ)^2*J)*((pairs L.T (close p q (16*(C^2*J)))).card:ℝ) := by
    linarith only [b,w]
  exact_mod_cast y

def LowRank (A : Finset P) (T : Finset Triple) (s J m : ℕ) :=
  ∃ p q, IsFrame A m p ∧ IsFrame A m q ∧ ∀ a ∈ A, rowRank T p q s a*m ≤ J*A.card

/-- Two systems of normalized correlations of bounded row mass, with a
rank bound on the matrix of products along each matching, suffice. -/
theorem frame_core (k C J s : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J)
    (t : cheap (16*(C^2*J)) s) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Planar A k L → A.card^2 ≤ C*L.T.card → core A L.T C →
      LowRank A L.T s J m → richCopy L.T A.card K := by
  obtain ⟨b,w⟩ := useful_core k C (2*(C^2*J)) (4*(16*(C^2*J))) 16
    hk hc (by positivity) (by positivity) (by decide)
  refine ⟨b,?_⟩
  intro m big
  obtain ⟨K,N,z,a⟩ := w m big
  refine ⟨K,N+1,z,?_⟩
  intro A L n o den b e
  obtain ⟨p,q,f,h,r⟩ := e
  exact a (by omega) o b (useful_of_close o f h (many_close (by omega) o den f h t r))


end GreenFrames
end

/- # A polynomial cost in the exponent suffices -/

noncomputable section
open scoped Classical
open Finset

namespace GreenFrames

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenPrivate
open Filter Topology
variable {A B W : Finset P} {k C H J K D m n d s : ℕ} {a b x y z : P}
    {L : Latin} {T U : Finset Triple} {R : Finset (P × P)}
variable {p q : P → P → ℝ} {e u v : Triple}

lemma cheap_power (C J d : ℕ) :
    ∃ s : ℕ, 0 < s ∧ cheap (16*(C^2*(J*s^d))) s := by
  have t := tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have f : Tendsto (fun s : ℕ => 16*((C:ℝ)^2*J)*((s:ℝ)^d*(3/4:ℝ)^s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using t.const_mul (16*((C:ℝ)^2*J))
  obtain ⟨s,a,b⟩ := ((eventually_gt_atTop 0).and
    (f.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨s,a,a,?_⟩
  push_cast
  change 16*((C:ℝ)^2*J)*((s:ℝ)^d*(3/4:ℝ)^s) < 1 at b
  linarith only [b]

def polynomialCost (A : Finset P) (T : Finset Triple) (J d m : ℕ) :=
  ∀ s : ℕ, 0 < s → LowRank A T s (J*s^d) m

theorem poly_core (k C J d : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Planar A k L → A.card^2 ≤ C*L.T.card → core A L.T C →
      polynomialCost A L.T J d m → richCopy L.T A.card K := by
  obtain ⟨s,sp,h⟩ := cheap_power C J d
  obtain ⟨b,v⟩ := frame_core k C (J*s^d) s hk hc (by positivity) h
  refine ⟨b,?_⟩
  intro m big
  obtain ⟨K,N,z,a⟩ := v m big
  exact ⟨K,N,z,fun u o n c p => a u o n c (p s sp)⟩


end GreenFrames
end
