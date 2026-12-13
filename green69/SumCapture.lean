import CompleteGraphs

/-! # Whole collinear triples on real projections of small doubling

Take a table T of at least n²/D ordered collinear triples of n distinct
marks with at most k per line. Suppose first coordinates are distinct and
their sumset has size at most C n. If the first two marks of every record
are on any one nonzero polynomial F of total degree d, and
(40000 D (extraction k) k C⁴)⁴ 16³ d⁴⁴ ≤ n, then a polynomial graph of
degree at most three contains at least n²/(2 D (extraction k))² complete
records of T. See graph_capture_sums. The third mark is unrestricted.

The underlying Drawing.complete_sums gives a graph defined by an
irreducible degree-three factor of F. For integer columns the bound on d
improves, as in graph_capture_records. The cost of the coloring extraction
is explicit in the earlier CubicPieces file.
-/

/- # Polynomial dependence on the doubling constant and endpoint degree -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}

lemma allowance_bound (p : 0 < D) (cp : 0 < C) (rp : 0 < r) :
    gridAllowance C r D ≤ 10*D^2*C^4*r^3 := by
  let m := C^4*r^3
  have a : r^3 ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  have f : 1 ≤ m := (Nat.one_le_pow _ _ rp).trans a
  have x : D*r^3 ≤ D^2*m := Nat.mul_le_mul (Nat.le_self_pow (by decide) _) a
  have y : D^2 ≤ D^2*m := Nat.le_mul_of_pos_right _ f
  have z : m ≤ D^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have w : C^4*r^2 ≤ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rp (by decide))
  have b := Nat.mul_le_mul_left (D^2) w
  unfold gridAllowance curveCost longLine
  unfold m at x y z b a f
  linarith only [x,y,z,b,a,f]

lemma slope_bound (kp : 0 < k) (p : 0 < d) (cp : 0 < C) (rp : 0 < r) :
    slopeFee k d (gridAllowance C r (2*extent d)) (C^4*r^3+1) + 2*k ≤
        20000*k*d^9*C^4*r^3 := by
  let m := C^4*r^3
  have f : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by unfold m;positivity)
  have a := Nat.mul_le_mul_left (2*extent d)
    (allowance_bound (by unfold extent;positivity : 0 < 2*extent d) cp rp)
  have b := Nat.mul_le_mul_left (2*extent d) (Nat.mul_le_mul
    (show m+1 ≤ 2*m by omega) (match_upper kp p))
  have c : d^9*m ≤ k*(d^9*m) := Nat.le_mul_of_pos_left _ kp
  have u : d^5 ≤ d^9 := Nat.pow_le_pow_right p (by decide)
  have q : d ≤ d^9 := Nat.le_self_pow (by decide) _
  have t : d^9 ≤ d^9*m := Nat.le_mul_of_pos_right _ f
  have z : 1 ≤ d := p
  have v := Nat.mul_le_mul_left (k*m) u
  have w := Nat.mul_le_mul_left k (q.trans t)
  have l := Nat.mul_le_mul_left k (z.trans (q.trans t))
  unfold slopeFee pivotFee
  unfold m at b c v w l
  unfold extent at a b ⊢
  linarith only [a,b,c,v,w,l,Nat.zero_le (k*d^9*C^4*r^3)]

lemma miss_bound (kp : 0 < k) (cp : 0 < C) (rp : 0 < r) (d : ℕ) :
    missFee k d (gridAllowance C r (2*extent d)) (C^4*r^3+1) ≤ 20000*k*d^11*C^4*r^3 := by
  rcases Nat.eq_zero_or_pos d with e|p
  · simp [missFee,e]
  exact (Nat.mul_le_mul_left (d^2) (slope_bound kp p cp rp)).trans (le_of_eq (by ring))

end GreenAxis
end

/- # An explicit degree threshold for real projections of small doubling -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}

lemma choose_fourth (np : 0 < N) : ∃ r : ℕ, 2 ≤ r ∧ N ≤ r^4 ∧ r^4 ≤ 16*N := by
  let ok (m : ℕ) := m^4 ≤ N
  let q := Nat.findGreatest ok N
  have a : 1 ≤ q := Nat.le_findGreatest (P:=ok) np (by simpa [ok] using (show 1 ≤ N from np))
  have b : q^4 ≤ N := Nat.findGreatest_spec (P:=ok) np (by simpa [ok] using (show 1 ≤ N from np))
  refine ⟨q+1,by omega,?_,?_⟩
  · by_contra! h
    have e : q+1 ≤ N := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h.le
    exact Nat.findGreatest_is_greatest (P:=ok) (Nat.lt_succ_self q) e h.le
  exact (Nat.pow_le_pow_left (show q+1 ≤ 2*q by omega) 4).trans
    ((mul_pow ..).le.trans (Nat.mul_le_mul_left 16 b))

def sumRequired (k C K : ℕ) := (40000*K*k*C^4)^4*16^3

lemma sum_pay {K : ℕ} (kp : 0 < k) (cp : 0 < C) (np : 0 < n)
    (room : sumRequired k C K * d^44 ≤ n) :
    ∃ r, 0 < r ∧ n ≤ r^4 ∧
      2*K*missFee k d (gridAllowance C r (2*extent d)) (C^4*r^3+1) ≤ n := by
  obtain ⟨r,b,u,a⟩ := choose_fourth np
  refine ⟨r,by omega,u,?_⟩
  apply (Nat.mul_le_mul_left _ (miss_bound kp cp (by omega : 0 < r) d)).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = (40000*K*k*C^4)^4*d^44*(r^4)^3 := by ring
    _ ≤ (40000*K*k*C^4)^4*d^44*(16*n)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 3)
    _ = sumRequired k C K * d^44 * n^3 := by unfold sumRequired;ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ room
    _ = n^4 := by ring

lemma table_large {K v j : ℕ} (np : 0 < n) (le : m ≤ n) (dense : n^2 ≤ K*j)
    (small : 2*K*v ≤ n) : v*m < j := by
  have b : 0 < n^2 := by positivity
  apply Nat.lt_of_mul_lt_mul_left (a:=K)
  linarith only [dense,Nat.mul_le_mul_right n small,
    Nat.mul_le_mul_left (K*v) le,b]

lemma table_keep {K v j q : ℕ} (np : 0 < n) (le : m ≤ n) (dense : n^2 ≤ K*j)
    (small : 2*K*v ≤ n) (a : (j-v*m)^2 ≤ m^2*q) :
    n^2 ≤ (2*K)^2*q := by
  have b : n^2 ≤ 2*K*(j-v*m) := by
    have e := Nat.sub_add_cancel (table_large np le dense small).le
    linarith only [dense,Nat.mul_le_mul_right n small,Nat.mul_le_mul_left (K*v) le,
      congrArg (fun w => K*w) e]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos np 2)
  rw [← sq]
  apply (Nat.pow_le_pow_left b 2).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (a.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left le 2)))).trans_eq (by ring)

end GreenAxis
end

/- # Complete-record estimates for both types of additive projections -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Triple Latin)
open GreenBlocks GreenRecords
variable {I : Type} {S R U : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {F G : Curve} {p q : P} {d m n k N r s : ℕ}
    {a b c t u v w α β γ : ℝ} {η : P → ℝ}
variable {L Y : Finset ℝ} {D e C M : ℕ} {θ₀ θ₁ : P → ℝ}
variable {K : ℕ}

def saves (S : Finset I) (x y z : I → P) (A : Finset P) (F : Curve) (n K : ℕ) :=
  ∃ G : Curve, G ∣ F ∧ Irreducible G ∧ topFlat G ∧ polygraph (surface A G) ∧
    ∃ R ⊆ S, CompleteOn R x y z (surface A G) ∧ n^2 ≤ (2*K)^2*R.card

lemma Profile.saves (c : Profile A L (2*extent d) e) (sL : L.card ≤ s)
    (h : Drawing A k S x y z) (nz : F ≠ 0) (fd : F.totalDegree ≤ d)
    (l : Placed S x y F F) (np : 0 < n) (le : A.card ≤ n)
    (dense : n^2 ≤ K*S.card) (room : 2*K*missFee k d e s ≤ n) :
    GreenAxis.saves S x y z A F n K := by
  obtain ⟨G,a,b,u,w,R,f,g,t⟩ := c.complete sL h nz fd l (table_large np le dense room)
  exact ⟨G,a,b,u,w,R,f,g,table_keep np le dense room t⟩

def sums (X : Finset ℝ) := (X ×ˢ X).image fun t => t.1+t.2

def shortSums (A : Finset P) (C : ℕ) :=
  (sums (A.image Prod.fst)).card ≤ C*A.card

/-- All three marks on one cubic factor of the polynomial covering the two ends.
The first coordinates are distinct and have a short sumset. The parameter n
may exceed the number of marks. -/
theorem Drawing.complete_sums (h : Drawing A k S x y z) (nz : F ≠ 0)
    (l : Placed S x y F F) (kp : 0 < k) (cp : 0 < C) (np : 0 < n) (le : A.card ≤ n)
    (dense : n^2 ≤ K*S.card) (small : shortSums A C)
    (room : sumRequired k C K * F.totalDegree^44 ≤ n) :
    saves S x y z A F n K := by
  obtain ⟨r,p,q,w⟩ := sum_pay kp cp np room
  have eq : (A.image Prod.fst).card=A.card := card_image_of_injOn h.inj
  have sp := Nat.pos_of_mul_pos_left ((pow_pos np 2).trans_le dense)
  obtain ⟨i,hi⟩ := card_pos.mp sp
  have v : SumGrid (A.image Prod.fst) (sums (A.image Prod.fst)) C r := by
    refine ⟨cp,p,by rw [eq];exact card_pos.mpr ⟨_,h.fst i hi⟩,eq.trans_le (le.trans q),?_,?_⟩
    · rw [eq]
      exact small
    exact fun a ha b hb => mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  exact (v.profile _).saves v.slopeList_card h nz le_rfl l np le dense w

theorem Drawing.complete_columns {w : P → ℕ} (h : Drawing A k S x y z)
    (nz : F ≠ 0) (l : Placed S x y F F) (kp : 0 < k) (p : 0 < N) (v : N ≤ C*n)
    (np : 0 < n) (le : A.card ≤ n) (dense : n^2 ≤ K*S.card) (col : Columns A N w)
    (room : required k C K * F.totalDegree^33 ≤ n) :
    saves S x y z A F n K := by
  obtain ⟨r,b,u⟩ := pay_loss kp p v room
  exact (col.profile b _).saves (slopes_count r) h nz le_rfl l np le dense u

end GreenAxis
end

/- # Counting whole collinear records in the supplied table -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

def heldBy (B : Finset P) (t : Triple) := t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B

def held (T : Finset Triple) (B : Finset P) := T.filter (heldBy B)

lemma held_mono (B : Finset P) (s : U ⊆ T) : held U B ⊆ held T B :=
  fun _ q => mem_filter.mpr ⟨s (mem_filter.mp q).1,(mem_filter.mp q).2⟩

lemma held_valid (B : Finset P) (g : triples A T) : triples B (held T B) := by
  intro t ht
  obtain ⟨v,a,b,c⟩ := mem_filter.mp ht
  exact ⟨a,b,c,(g _ v).2.2.2⟩

/-- The selected graph contains at least n/K marks and at least
n²/K² records, even if the table was a subfamily of the original set. -/
def fullGraph (A : Finset P) (T : Finset Triple) (n K : ℕ) :=
  ∃ B ⊆ A, polygraph B ∧ n ≤ K*B.card ∧ n^2 ≤ K^2*(held T B).card

lemma saves.full (h₀ : Drawing A k U Prod.fst (fun t => t.2.1) (fun t => t.2.2))
    (sub : U ⊆ T)
    (s : saves U Prod.fst (fun t => t.2.1) (fun t => t.2.2) A F n K) :
    fullGraph A T n (2*K) := by
  obtain ⟨G,_,_,_,g,R,q,c,h⟩ := s
  let B := surface A G
  have v : R ⊆ held T B := by
    intro t ht
    exact mem_filter.mpr ⟨sub (q ht),c.left _ ht,c.right _ ht,c.pivot _ ht⟩
  refine ⟨B,filter_subset ..,g,?_,h.trans (Nat.mul_le_mul_left _ (card_le_card v))⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  apply h.trans
  apply Nat.mul_le_mul_left
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.1))
  · exact fun _ ht => mem_product.mpr ⟨c.left _ ht,c.right _ ht⟩
  intro i hi j hj r
  exact h₀.xy.unique i (q hi) j (q hj) (Prod.mk.inj r).1 (Prod.mk.inj r).2

lemma first_drawing (inj : Set.InjOn (fun p : P => p.1) (↑A))
    (cap : Green69.AtMostOnLine k A) (g : triples A L.T) :
    Drawing A k L.T Prod.fst (fun t => t.2.1) (fun t => t.2.2) := by
  refine ⟨cap,inj,fun _ e => (g _ e).1,fun _ e => (g _ e).2.1,
    fun _ e => (g _ e).2.2.1,⟨fun _ e => (g _ e).2.2.2.1,?_⟩,
    ⟨fun _ e => (g _ e).2.2.2.2.1,?_⟩,
    ⟨fun _ e => (g _ e).2.2.2.2.2.1,?_⟩,fun _ e => axis_zero (g _ e).2.2.2.2.2.2⟩
  · intro i hi j hj
    exact latin_pair (L:=L) hi hj (by decide : (0:Fin 3) ≠ 1)
  · intro i hi j hj
    exact latin_pair (L:=L) hi hj (by decide : (0:Fin 3) ≠ 2)
  intro i hi j hj
  exact latin_pair (L:=L) hi hj (by decide : (1:Fin 3) ≠ 2)

end GreenAxis
end

/- # A complete-record theorem for the geometric part of both projections -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)
open GreenHeight (readPt Ray)
variable {F : Curve} {K E R r s : ℕ} {V : Finset Ray}

theorem graph_capture_sums (inj : Set.InjOn (fun p : P => p.1) (↑A))
    (cap : Green69.AtMostOnLine k A) (g : triples A T) (hk : 0 < k) (cp : 0 < C)
    (np : 0 < n) (le : A.card ≤ n) (dense : n^2 ≤ D*T.card)
    (nz : F ≠ 0) (ends : ∀ t ∈ T, value F t.1=0 ∧ value F t.2.1=0)
    (v : shortSums A C)
    (room : sumRequired k C (D*extraction k)*F.totalDegree^44 ≤ n) :
    fullGraph A T n (2*(D*extraction k)) := by
  obtain ⟨L,_,sub,b⟩ := g.extract cap
  have q : Placed L.T Prod.fst (fun t => t.2.1) F F :=
    ⟨fun _ h => (ends _ (sub h)).1,fun _ h => (ends _ (sub h)).2⟩
  have h := first_drawing (L:=L) inj cap (g.sub sub)
  exact (h.complete_sums nz q hk cp np le
    (dense.trans ((Nat.mul_le_mul_left _ b).trans (mul_assoc ..).ge)) v room).full h sub

theorem graph_capture_records (col : Columns A N f) (cap : Green69.AtMostOnLine k A)
    (g : triples A T) (hk : 0 < k) (p : 0 < N) (v : N ≤ C*n)
    (np : 0 < n) (le : A.card ≤ n) (dense : n^2 ≤ D*T.card)
    (nz : F ≠ 0) (ends : ∀ t ∈ T, value F t.1=0 ∧ value F t.2.1=0)
    (room : required k C (D*extraction k)*F.totalDegree^33 ≤ n) :
    fullGraph A T n (2*(D*extraction k)) := by
  obtain ⟨L,_,sub,b⟩ := g.extract cap
  have q : Placed L.T Prod.fst (fun t => t.2.1) F F :=
    ⟨fun _ h => (ends _ (sub h)).1,fun _ h => (ends _ (sub h)).2⟩
  have h := col.drawing (L:=L) cap (g.sub sub)
  exact (h.complete_columns nz q hk p v np le
    (dense.trans ((Nat.mul_le_mul_left _ b).trans (mul_assoc ..).ge)) col room).full h sub

end GreenAxis
end
