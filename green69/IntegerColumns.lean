import SlopeMenu

/-! # Green 69 for arbitrary real ordinates in distinct short integer columns

For every k, L and positive δ there is c > 0 such that any n marks with
at most k on a line, distinct first coordinates among the integers from
0 through Ln−1, and at least δ n² ordered pairs spanning a line through
a third mark contain at least c n marks on a cubic.

See GreenAxis.green_69_columns. No arithmetic restriction is imposed on
the second coordinates. The proof first reduces to two algebraic ends
and then uses the rigidity of affine matches over all projected lines.
The quantitative estimate GreenAxis.graph_capture also treats a given
input curve with degree allowed to grow.
-/

/- # The total contribution of pairs outside the common cubic case -/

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
open GreenGrid (signs same_interval signs_count arcCost)
variable {w₀ : P → ℕ} {u₁ u₂ v₁ v₂ : ℕ}
variable {D : Finset Curve} {labelF : P → Curve} {H : Curve}

lemma surface_count (cap : Green69.AtMostOnLine k A) (f : Irreducible F)
    (a : F.totalDegree ≤ 1) : (surface A F).card ≤ 2*k :=
  line_cost (capped_of_green cap) f.ne_zero a

lemma Drawing.first_small (h : Drawing A k S x y z) (u : ∀ i ∈ S, x i ∈ B) :
    S.card ≤ B.card*A.card :=
  part_le (f:=x) u (fun _ _ => h.xy.flip.fiber h.snd _)

lemma Drawing.arbitrary_pair (h : Drawing A k S x y z) (c : Columns A N w₀) (rp : 2 ≤ r)
    (f : Irreducible F) (fd : F.totalDegree ≤ d)
    (g : Irreducible G) (gd : G.totalDegree ≤ d)
    (l : Placed S x y F G) (bad : ¬ (topFlat F ∧ G ∣ F)) :
    S.card ≤ (pairLoss k N r d + 2*k)*A.card := by
  by_cases a : F.totalDegree ≤ 1
  · have u (i) (hi : i ∈ S) : x i ∈ surface A F := mem_filter.mpr ⟨h.fst i hi,l.left i hi⟩
    exact (h.first_small u).trans (Nat.mul_le_mul_right _
      ((surface_count h.cap f a).trans (Nat.le_add_left ..)))
  by_cases b : G.totalDegree ≤ 1
  · have u (i) (hi : i ∈ S) : y i ∈ surface A G := mem_filter.mpr ⟨h.snd i hi,l.right i hi⟩
    exact (h.flip.first_small u).trans (Nat.mul_le_mul_right _
      ((surface_count h.cap g b).trans (Nat.le_add_left ..)))
  exact (h.factor_pair c rp ⟨⟨f,by omega⟩,⟨g,by omega⟩,fd,gd⟩ l bad).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

def sameGraph (F G : Curve) := topFlat F ∧ G ∣ F

def totalLoss (k N r d : ℕ) := d^2 * (pairLoss k N r d + 2*k)

theorem Drawing.outside (h : Drawing A k S x y z) (c : Columns A N w₀) (rp : 2 ≤ r)
    (pack : Factors H D d) (a : ∀ i ∈ S, labelF (x i) ∈ D ∧ value (labelF (x i)) (x i)=0)
    (b : ∀ i ∈ S, labelF (y i) ∈ D ∧ value (labelF (y i)) (y i)=0)
    (bad : ∀ i ∈ S, ¬ sameGraph (labelF (x i)) (labelF (y i))) :
    S.card ≤ totalLoss k N r d*A.card := by
  have n : (D ×ˢ D).card ≤ d^2 := by rw [card_product,sq];exact Nat.mul_le_mul pack.number pack.number
  rw [totalLoss,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ n)
  apply part_le (f:=fun i => (labelF (x i),labelF (y i)))
    (fun i hi => mem_product.mpr ⟨(a i hi).1,(b i hi).1⟩)
  rintro ⟨F,G⟩ e
  obtain ⟨u,v⟩ := mem_product.mp e
  let R := part S (fun i => (labelF (x i),labelF (y i))) (F,G)
  have f : R ⊆ S := filter_subset ..
  have z (i) (hi : i ∈ R) : labelF (x i) = F ∧ labelF (y i) = G :=
    Prod.mk.inj (mem_filter.mp hi).2
  rcases R.eq_empty_or_nonempty with rfl'|⟨i,hi⟩
  · exact (show R.card = 0 by rw [rfl',card_empty]).le.trans (Nat.zero_le _)
  apply (h.mono f).arbitrary_pair c rp (pack.info _ u).1 (pack.info _ u).2
    (pack.info _ v).1 (pack.info _ v).2
  · exact ⟨fun j hj => by rw [← (z j hj).1];exact (a j (f hj)).2,
      fun j hj => by rw [← (z j hj).2];exact (b j (f hj)).2⟩
  rw [← (z i hi).1,← (z i hi).2]
  exact bad i (f hi)

end GreenAxis
end

/- # One graph accounts for a linear number of marks -/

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
open GreenGrid (signs same_interval signs_count arcCost)
variable {w₀ : P → ℕ} {u₁ u₂ v₁ v₂ : ℕ}
variable {D : Finset Curve} {labelF : P → Curve} {H : Curve}

lemma largest (A : Finset P) :
    ∃ B ⊆ A, polygraph B ∧ ∀ W ⊆ A, polygraph W → W.card ≤ B.card := by
  let W := A.powerset.filter polygraph
  have e : ∅ ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),0,by simp⟩
  obtain ⟨B,h,q⟩ := W.exists_max_image Finset.card ⟨_,e⟩
  obtain ⟨s,a⟩ := mem_filter.mp h
  exact ⟨B,mem_powerset.mp s,a,fun X u v => q X (mem_filter.mpr ⟨mem_powerset.mpr u,v⟩)⟩

lemma Drawing.inside_graph (h : Drawing A k S x y z) (pack : Factors H D d)
    (a : ∀ i ∈ S, labelF (x i) ∈ D)
    (b : ∀ i ∈ S, value (labelF (y i)) (y i)=0)
    (all : ∀ i ∈ S, sameGraph (labelF (x i)) (labelF (y i)))
    (best : ∀ W ⊆ A, polygraph W → W.card ≤ B.card) :
    S.card ≤ A.card*B.card := by
  apply part_le (f:=x) h.fst
  intro p _
  let R := part S x p
  rcases R.eq_empty_or_nonempty with u|⟨i,hi⟩
  · exact (show R.card=0 by rw [u,card_empty]).le.trans (Nat.zero_le _)
  have e : topFlat (labelF p) := by
    obtain ⟨q,rfl⟩ := mem_filter.mp hi
    exact (all i q).1
  have f : Irreducible (labelF p) := by
    obtain ⟨q,rfl⟩ := mem_filter.mp hi
    exact (pack.info _ (a i q)).1
  have v := e.graph (A:=surface A (labelF p)) ⟨f,by rw [e.1];decide⟩
    (fun _ q => (mem_filter.mp q).2)
  apply le_trans _ (best _ (filter_subset ..) v)
  apply card_le_card_of_injOn y _ (h.xy.flip.single _)
  intro j hj
  obtain ⟨q,u⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h.snd j q,u ▸ value_of_dvd (all j q).2 (b j q)⟩

theorem Drawing.concentrate (h : Drawing A k S x y z) (c : Columns A N w₀) (rp : 2 ≤ r)
    (nz : F ≠ 0) (fd : F.totalDegree ≤ d) (l : Placed S x y F F) :
    ∃ B ⊆ A, polygraph B ∧ S.card ≤ (totalLoss k N r d + B.card)*A.card := by
  obtain ⟨D,v⟩ := GreenAxis.all_factors nz
  have pack := v.widen fd
  choose! f a b using pack.cover
  let same (i : I) := sameGraph (f (x i)) (f (y i))
  let T := S.filter same
  let U := S.filter fun i => ¬ same i
  have tu : T.card+U.card=S.card := card_filter_add_card_filter_not ..
  obtain ⟨B,sub,g,best⟩ := largest A
  have t := (h.mono (show T ⊆ S from filter_subset ..)).inside_graph (labelF:=f) pack
    (fun i q => a _ (l.left i (mem_filter.mp q).1))
    (fun i q => b _ (l.right i (mem_filter.mp q).1)) (fun _ q => (mem_filter.mp q).2) best
  have u := (h.mono (show U ⊆ S from filter_subset ..)).outside (labelF:=f) c rp pack
    (fun i q => ⟨a _ (l.left i (mem_filter.mp q).1),b _ (l.left i (mem_filter.mp q).1)⟩)
    (fun i q => ⟨a _ (l.right i (mem_filter.mp q).1),b _ (l.right i (mem_filter.mp q).1)⟩)
    (fun _ q => (mem_filter.mp q).2)
  exact ⟨B,sub,g,by linarith only [tu,t,u]⟩

end GreenAxis
end

/- # Explicit polynomial costs for the two algebraic endpoints -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {b c a i s u v k C m n r H N W d j : ℕ}
variable {D K : ℕ}
open GreenGrid (arcCost exitCost)

lemma projected_upper (u : 0 < r) (s : N ≤ r^3) (v : 0 < D) :
    projectedCost N r D ≤ 35*D^2*r^2 := by
  have a : N/r ≤ r^2 := by
    apply (Nat.div_le_div_right s).trans
    rw [pow_succ,Nat.mul_div_cancel _ u]
  have dp : 1 ≤ D^2 := Nat.one_le_pow _ _ v
  have rp : 1 ≤ r^2 := Nat.one_le_pow _ _ u
  have le : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have l : (N/r+1+1)*D ≤ 3*r^2*D^2 := Nat.mul_le_mul (by omega) le
  have f : D^2 ≤ D^2*r^2 := Nat.le_mul_of_pos_right _ rp
  have e : r^2 ≤ D^2*r^2 := Nat.le_mul_of_pos_left _ dp
  unfold projectedCost rangeCost arcCost exitCost
  linarith only [l,f,e,a,rp]

lemma match_upper (kp : 0 < k) (p : 0 < d) :
    matchCost k d ≤ 28*k*d^2 := by
  have b : 0 < d^2 := by positivity
  have x : d^2 ≤ k*d^2 := Nat.le_mul_of_pos_left _ kp
  have y : k ≤ k*d^2 := Nat.le_mul_of_pos_right _ b
  unfold matchCost listCost
  linarith only [x,y,kp]

lemma pair_upper (u : 0 < r) (s : N ≤ r^3) (kp : 0 < k) (p : 0 < d) :
    pairLoss k N r d + 2*k ≤ 20000*k*d^9*r^2 := by
  have a := projected_upper u s (show 0 < 2*extent d by unfold extent;positivity)
  have f := Nat.mul_le_mul_left (2*extent d) a
  have g := Nat.mul_le_mul_left (2*extent d*(2*r)^2) (match_upper kp p)
  have b : d^9*r^2 ≤ k*(d^9*r^2) := Nat.le_mul_of_pos_left _ kp
  have e : d^5 ≤ d^9 := Nat.pow_le_pow_right p (by decide)
  have q : d ≤ d^9 := Nat.le_self_pow (by decide) _
  have t : d^9 ≤ d^9*r^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have m : 1 ≤ d := p
  unfold pairLoss singleCost
  unfold extent at f g ⊢
  linarith only [f,g,b,Nat.mul_le_mul_left (k*r^2) e,
    Nat.mul_le_mul_left k (q.trans t),Nat.mul_le_mul_left k (m.trans (q.trans t))]

lemma loss_upper (u : 0 < r) (s : N ≤ r^3) (kp : 0 < k) (d : ℕ) :
    totalLoss k N r d ≤ 20000*k*d^11*r^2 := by
  rcases Nat.eq_zero_or_pos d with e|p
  · simp [totalLoss,e]
  exact (Nat.mul_le_mul_left (d^2) (pair_upper u s kp p)).trans (le_of_eq (by ring))

end GreenAxis
end

/- # An explicit threshold for the algebraic degree and the number of columns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {b c a i s u v k C m n r H N W d j : ℕ}
variable {D K : ℕ}
open GreenGrid (arcCost exitCost)

lemma choose_square_side (np : 0 < N) : ∃ r : ℕ, 2 ≤ r ∧ N ≤ r^3 ∧ r^3 ≤ 8*N := by
  let ok (m : ℕ) := m^3 ≤ N
  let q := Nat.findGreatest ok N
  have a : 1 ≤ q := Nat.le_findGreatest (P:=ok) np (by simpa [ok] using (show 1 ≤ N from np))
  have b : q^3 ≤ N := Nat.findGreatest_spec (P:=ok) np (by simpa [ok] using (show 1 ≤ N from np))
  refine ⟨q+1,by omega,?_,?_⟩
  · by_contra! h
    have e : q+1 ≤ N := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h.le
    exact Nat.findGreatest_is_greatest (P:=ok) (Nat.lt_succ_self q) e h.le
  exact (Nat.pow_le_pow_left (show q+1 ≤ 2*q by omega) 3).trans
    ((mul_pow ..).le.trans (Nat.mul_le_mul_left 8 b))

def required (k C K : ℕ) := (40000*K*k)^3*(8*C)^2

lemma pay_loss (kp : 0 < k) (p : 0 < N) (v : N ≤ C*n)
    (room : required k C K * d^33 ≤ n) :
    ∃ r, 2 ≤ r ∧ 2*K*totalLoss k N r d ≤ n := by
  obtain ⟨r,b,u,a⟩ := choose_square_side p
  refine ⟨r,b,?_⟩
  apply (Nat.mul_le_mul_left _ (loss_upper (by omega) u kp d)).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  have t := a.trans (Nat.mul_le_mul_left 8 v)
  calc
    _ = (40000*K*k)^3*d^33*(r^3)^2 := by ring
    _ ≤ (40000*K*k)^3*d^33*(8*(C*n))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t 2)
    _ = required k C K * d^33 * n^2 := by unfold required;ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ room
    _ = n^3 := by ring

lemma room_of_slow (p : required k C K ^ 2 ≤ n) (h : d^66 ≤ n) :
    required k C K * d^33 ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,sq n]
  exact Nat.mul_le_mul p h

lemma retain_card (np : 0 < n) (a : m ≤ n) (b : n^2 ≤ K*u)
    (t : u ≤ (c+v)*m) (small : 2*K*c ≤ n) : n ≤ 2*K*v := by
  have e := b.trans (Nat.mul_le_mul_left K (t.trans (Nat.mul_le_mul_left _ a)))
  apply Nat.le_of_mul_le_mul_right _ np
  linarith only [e,Nat.mul_le_mul_right n small]

end GreenAxis
end

/- # Cubic graph capture from two algebraic endpoints on a dense table -/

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
variable {L₀ E r s : ℕ} {V : Finset Ray} {F : Curve}

lemma Columns.first (col : Columns A N f) : Set.InjOn (fun p : P => p.1) (↑A) := by
  intro x hx y hy e
  exact col.inj hx hy (Nat.cast_injective (R:=ℝ)
    ((col.coord _ hx).trans (e.trans (col.coord _ hy).symm)))

lemma Columns.drawing (col : Columns A N f) (cap : Green69.AtMostOnLine k A)
    (g : GreenRecords.triples A L.T) :
    Drawing A k L.T Prod.fst (fun t => t.2.1) (fun t => t.2.2) := by
  refine ⟨cap,col.first,fun _ e => (g _ e).1,fun _ e => (g _ e).2.1,
    fun _ e => (g _ e).2.2.1,⟨fun _ e => (g _ e).2.2.2.1,?_⟩,
    ⟨fun _ e => (g _ e).2.2.2.2.1,?_⟩,
    ⟨fun _ e => (g _ e).2.2.2.2.2.1,?_⟩,fun _ e => axis_zero (g _ e).2.2.2.2.2.2⟩
  · intro i hi j hj
    exact latin_pair (L:=L) hi hj (by decide : (0:Fin 3) ≠ 1)
  · intro i hi j hj
    exact latin_pair (L:=L) hi hj (by decide : (0:Fin 3) ≠ 2)
  intro i hi j hj
  exact latin_pair (L:=L) hi hj (by decide : (1:Fin 3) ≠ 2)

theorem graph_capture (col : Columns A N f) (cap : Green69.AtMostOnLine k A)
    (g : triples A T) (hk : 0 < k) (p : 0 < N) (v : N ≤ C*n)
    (np : 0 < n) (le : A.card ≤ n) (dense : n^2 ≤ D*T.card)
    (nz : F ≠ 0) (ends : ∀ t ∈ T, value F t.1=0 ∧ value F t.2.1=0)
    (room : required k C (D*extraction k)*F.totalDegree^33 ≤ n) :
    ∃ B ⊆ A, polygraph B ∧ n ≤ 2*(D*extraction k)*B.card := by
  obtain ⟨r,rp,loss⟩ := pay_loss hk p v room
  obtain ⟨L,_,sub,b⟩ := g.extract cap
  have q : Placed L.T Prod.fst (fun t => t.2.1) F F :=
    ⟨fun _ h => (ends _ (sub h)).1,fun _ h => (ends _ (sub h)).2⟩
  obtain ⟨B,e,z,t⟩ := (col.drawing cap (g.sub sub)).concentrate col rp nz le_rfl q
  exact ⟨B,e,z,retain_card np le
    (dense.trans ((Nat.mul_le_mul_left _ b).trans (mul_assoc ..).ge)) t loss⟩

def graphCost (k C : ℕ) := 6*factor k C*extraction k

def graphExtent (k C : ℕ) := required k C (graphCost k C)^2 + 8*graphCost k C + 1

theorem Endpoints.finish (h : Endpoints A B T F k (6*factor k C) N 66)
    (hk : 0 < k) (np : 0 < N) (v : N ≤ C*A.card) (big : graphExtent k C ≤ A.card) :
    ∃ W ⊆ A, A.card ≤ 2*graphCost k C*W.card ∧ Green69.OnCubic W := by
  unfold graphExtent at big
  obtain ⟨U,sub,p,q⟩ := graph_capture h.columns h.cap h.valid hk np v
    (by omega) h.smaller h.dense h.nz h.ends
    (room_of_slow (by unfold graphCost at big;omega) h.degree)
  have f : 4 ≤ U.card := by
    change A.card ≤ 2*graphCost k C*U.card at q
    by_contra! e
    have g := Nat.mul_le_mul_left (2*graphCost k C) e.le
    linarith only [g,q,big,Nat.zero_le (required k C (graphCost k C)^2)]
  obtain ⟨W,a,b,z⟩ := h.transfer U sub f p
  exact ⟨W,a,by rw [b];exact q,z⟩

end GreenAxis
end

/- # Green 69 for real marks with one short injective arithmetic projection -/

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
variable {L₀ E r s : ℕ} {V : Finset Ray} {F : Curve}

def reaches (k C D : ℕ) :=
  ∀ {A : Finset P} {N : ℕ} {f : P → ℕ} {T : Finset Triple}, Columns A N f →
  N ≤ C*A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
    ∃ B ⊆ A, A.card ≤ D*B.card ∧ Green69.OnCubic B

lemma tiny (A : Finset P) (h : A.card ≤ D) (dp : 0 < D) :
    ∃ B ⊆ A, A.card ≤ D*B.card ∧ Green69.OnCubic B := by
  have p : 0 < (D:ℝ) := by exact_mod_cast dp
  obtain ⟨B,sub,n,c⟩ := small_capture (A:=A) (c:=(D:ℝ)⁻¹) (by
    rw [inv_mul_le_iff₀ p,mul_one]
    exact_mod_cast h)
  rw [inv_mul_le_iff₀ p] at n
  exact ⟨B,sub,by exact_mod_cast n,c⟩

theorem columns_natural (k C : ℕ) (hk : 0 < k) (cp : 0 < C) :
    ∃ D, 0 < D ∧ reaches k C D := by
  obtain ⟨n₀,v⟩ := algebraic_ends k C 66 hk cp
  let D := n₀+graphExtent k C+2*graphCost k C+1
  have dp : 0 < D := Nat.succ_pos _
  refine ⟨D,dp,?_⟩
  intro A N f T col len cap g t
  by_cases h : A.card ≤ D
  · exact tiny A h dp
  unfold D at h
  have p : 0 < N := lt_of_lt_of_le (by omega : 0 < A.card) col.card
  obtain ⟨B,U,F,b⟩ := v (by omega) col len cap g t
  obtain ⟨W,sub,u,c⟩ := b.finish hk p len (by omega)
  exact ⟨W,sub,u.trans (Nat.mul_le_mul_right _ (by unfold D;omega)),c⟩

/-- Arbitrary real ordinates at distinct integer abscissae in [0,Ln).
The constant can depend on the line cap, density, and L only. -/
theorem green_69_columns (k L : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset P, Green69.AtMostOnLine k A →
      (∃ N ≤ L*A.card, ∃ f, Columns A N f) →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨C,mass⟩ := density_integer hd
  obtain ⟨D,p,h⟩ := columns_natural (k+1) (C+L+1) (Nat.succ_pos _) (Nat.succ_pos _)
  have dp : 0 < (D:ℝ) := by exact_mod_cast p
  refine ⟨(D:ℝ)⁻¹,by positivity,?_⟩
  rintro A cap ⟨N,l,f,u⟩ t
  obtain ⟨T,g,e⟩ := GreenLattice.records A
  rw [← e] at t
  obtain ⟨B,s,b,v⟩ := h u (l.trans (Nat.mul_le_mul_right _ (by omega)))
    (fun W sub col => (cap W sub col).trans (Nat.le_succ _)) g
    ((mass _ _ t).trans (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨B,s,(inv_mul_le_iff₀ dp).mpr (by exact_mod_cast b),v⟩

end GreenAxis
end
