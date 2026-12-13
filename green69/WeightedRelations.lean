import LiftedChords

/-! # Four steps suffice for local comparisons at every place

The local comparison question is from section 13 of N. Thrubwell,
Collinear triples, cubic curves and visibility Ramsey,
https://hexagonmath.org/pdf/2612.01655v1. We use a common-neighbor
restriction and Northcott in place of simultaneous global normalization.

Let the auxiliary labels be distinct projective points over a fixed
number field, of any dimension. Write the incidence equations in the
form Q_i = β Q_j + γ Q_k with nonzero coefficients that may vary from
one triple to another. At every place suppose there are positive
weights on the labels such that W_i, |β| W_j, |γ| W_k are comparable
within a fixed factor, equal to one away from a fixed finite set.

On a dense subtable we choose scales on each of the three roles so
that both normalized coefficients are constant. The conclusion
in the original finite plane follows by our earlier group-label lemma.
See GreenScale.uniform, weighted_capture and clear_few.
-/

/- # Northcott for the ratios used in a short comparison -/

-- Local comparison hypothesis motivated by section 13 of N. Thrubwell,
-- Collinear triples, cubic curves and visibility Ramsey, Hexagon
-- 2612.01655v1. Here only a restriction and four comparisons are used.
noncomputable section
open scoped Classical
open Finset

namespace GreenScale

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRecords GreenChanges
open NumberField
variable {K : Type} [Field K] [NumberField K]
    {A : Finset P} {L : Latin} {T U S : Finset Triple} {t : Triple}
    {k C D N n m r : ℕ} {a b c : P}


abbrev Place (K : Type) [Field K] [NumberField K] :=
  InfinitePlace K ⊕ FinitePlace K

def norm (v : Place K) : AbsoluteValue K ℝ :=
  Sum.elim (fun x : InfinitePlace K => x.val) (fun x : FinitePlace K => x.val) v

structure Allowance (K : Type) [Field K] [NumberField K] where
  bound : Place K → ℝ
  ge : ∀ v, 1 ≤ bound v
  primes : Finset (FinitePlace K)
  unit : ∀ v ∉ primes, bound (.inr v) = 1

variable {B : Allowance K} {u : K}

def heightBound (B : Allowance K) : ℝ :=
  (∏ v : InfinitePlace K, (B.bound (.inl v)^4)^v.mult) *
    ∏ v ∈ B.primes, B.bound (.inr v)^4

lemma fourth (B : Allowance K) (v : Place K) : 1 ≤ B.bound v ^ 4 :=
  one_le_pow₀ (B.ge v)

-- For another form of the local-to-height comparison see Matveev.mulHeight₁_le_of_abv_le.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4de0f196667d15271dfa32a2fed3e2dd1e876837/proofs/mo-151684.lean#L1662-L1702 (via LTS Wiki)
lemma height_le (h : ∀ v, norm v u ≤ B.bound v ^ 4) :
    Height.mulHeight₁ u ≤ heightBound B := by
  have x (v : FinitePlace K) : max (v u) 1 ≤ B.bound (.inr v)^4 :=
    max_le (h (.inr v)) (fourth ..)
  have w : Function.mulSupport (fun v : FinitePlace K => max (v u) 1) ⊆
      (↑B.primes : Set (FinitePlace K)) := by
    intro v hv
    by_contra e
    have d := x v
    rw [B.unit v e,one_pow] at d
    exact (Function.mem_mulSupport.mp hv) (le_antisymm d (le_max_right ..))
  rw [NumberField.mulHeight₁_eq,finprod_eq_prod_of_mulSupport_subset _ w,heightBound]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => le_trans zero_le_one (le_max_right ..))
    (prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (fourth ..)) _)
  · apply prod_le_prod
    · exact fun _ _ => pow_nonneg (zero_le_one.trans (le_max_right ..)) _
    intro v _
    exact pow_le_pow_left₀ (zero_le_one.trans (le_max_right ..))
      (max_le (h (.inl v)) (fourth ..)) _
  exact prod_le_prod (fun _ _ => zero_le_one.trans (le_max_right ..)) (fun v _ => x v)

def menu (B : Allowance K) :=
  (NumberField.finite_setOfPred_mulHeight₁_le K (heightBound B)).toFinset

lemma in_menu (h : ∀ v, norm v u ≤ B.bound v ^ 4) : u ∈ menu B :=
  by simpa [menu] using height_le h

lemma menu_pos (B : Allowance K) : 0 < (menu B).card := by
  apply card_pos.mpr
  refine ⟨1,in_menu ?_⟩
  intro v
  rw [map_one]
  exact fourth ..

end GreenScale
end

/- # Products of local comparison constants -/

noncomputable section
open scoped Classical
open Finset

namespace GreenScale

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRecords GreenChanges
open NumberField
variable {K : Type} [Field K] [NumberField K]
    {A : Finset P} {L : Latin} {T U S : Finset Triple} {t : Triple}
    {k C D N n m r : ℕ} {a b c : P}
variable {B : Allowance K} {x y : K} {h p q : Place K → ℝ}
    {W : P → Place K → ℝ} {β γ : Triple → K} {g : Triple → P}


def positive (h : Place K → ℝ) := ∀ v, 0 < h v

def scale (x : K) (h : Place K → ℝ) (v : Place K) := norm v x * h v

def close (B : Allowance K) (n : ℕ) (h p : Place K → ℝ) :=
  ∀ v, h v ≤ B.bound v ^ n * p v ∧ p v ≤ B.bound v ^ n * h v

lemma close.flip (w : close B n h p) : close B n p h := fun v => (w v).symm

lemma close.trans (w : close B n h p) (e : close B m p q) : close B (n+m) h q := by
  intro v
  have z : 0 ≤ B.bound v := zero_le_one.trans (B.ge v)
  constructor
  · apply (w v).1.trans
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (e v).1 (pow_nonneg z _)
  apply (e v).2.trans
  rw [add_comm,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (w v).2 (pow_nonneg z _)

lemma close.scaled (w : close B n h p) (x : K) :
    close B n (scale x h) (scale x p) := by
  intro v
  unfold scale
  rw [mul_left_comm (B.bound v ^ n) _ (p v),mul_left_comm (B.bound v ^ n) _ (h v)]
  exact ⟨mul_le_mul_of_nonneg_left (w v).1 ((norm v).nonneg _),
    mul_le_mul_of_nonneg_left (w v).2 ((norm v).nonneg _)⟩

lemma scale_twice (x y : K) (p : Place K → ℝ) :
    scale x (scale y p) = scale (x*y) p := by
  funext v
  rw [scale,scale,scale,map_mul,mul_assoc]

lemma close.reverse (w : close B n h (scale x p)) (a : x ≠ 0) :
    close B n (scale x⁻¹ h) p := by
  have u := w.scaled x⁻¹
  rw [scale_twice,inv_mul_cancel₀ a] at u
  simpa only [show scale (1:K) p = p from funext (fun v => by rw [scale,map_one,one_mul])] using u

lemma ratio_bound (z : positive p) (u : y ≠ 0) (w : close B 4 (scale x p) (scale y p)) :
    x/y ∈ menu B := by
  apply in_menu
  intro v
  rw [map_div₀]
  apply (div_le_iff₀ ((norm v).pos u)).mpr
  apply le_of_mul_le_mul_right _ (z v)
  rw [mul_assoc]
  exact (w v).1

lemma four_steps (z : positive p) (u : y ≠ 0) (hi : close B 2 (scale x p) q)
    (lo : close B 2 (scale y p) q) : x/y ∈ menu B :=
  ratio_bound z u (hi.trans lo.flip)

end GreenScale
end

/- # One common neighbor and two layers of rescaling -/

noncomputable section
open scoped Classical
open Finset

namespace GreenScale

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRecords GreenChanges
open NumberField
variable {K : Type} [Field K] [NumberField K]
    {A : Finset P} {L : Latin} {T U S : Finset Triple} {t : Triple}
    {k C D N n m r : ℕ} {a b c : P}
variable {B : Allowance K} {x y : K} {h p q : Place K → ℝ}
    {W : P → Place K → ℝ} {β γ : Triple → K} {g : Triple → P}


structure weights (B : Allowance K) (T : Finset Triple) (β γ : Triple → K)
    (W : P → Place K → ℝ) : Prop where
  pos : ∀ a, positive (W a)
  left : ∀ t ∈ T, β t ≠ 0 ∧ close B 1 (W t.1) (scale (β t) (W t.2.1))
  right : ∀ t ∈ T, γ t ≠ 0 ∧ close B 1 (W t.1) (scale (γ t) (W t.2.2))

lemma first_layer (v : weights B T β γ W)
    (adj : ∀ t ∈ U, ∃ s ∈ T, s.1=t.1 ∧ s.2.2=a) :
    ∃ r : P → K, (∀ x, r x ≠ 0) ∧
      ∀ t ∈ U, close B 1 (scale (r t.1) (W t.1)) (W a) := by
  have pick (x : P) : ∃ c : K, c ≠ 0 ∧
      (∀ t ∈ U, t.1=x → close B 1 (scale c (W x)) (W a)) := by
    by_cases h : ∃ t ∈ U, t.1=x
    · obtain ⟨t,ht,rfl⟩ := h
      obtain ⟨s,w,e,d⟩ := adj _ ht
      obtain ⟨z,g⟩ := v.right _ w
      rw [e,d] at g
      exact ⟨_,inv_ne_zero z,fun _ _ _ => g.reverse z⟩
    exact ⟨1,one_ne_zero,fun t ht e => (h ⟨t,ht,e⟩).elim⟩
  choose r z c using pick
  exact ⟨r,z,fun t ht => c _ t ht rfl⟩

lemma second_layer {r : P → K} (z : ∀ a, positive (W a))
    (p : ∀ x, r x ≠ 0)
    (q : ∀ t ∈ U, close B 1 (scale (r t.1) (W t.1)) (W a))
    (v : ∀ t ∈ U, β t ≠ 0 ∧ close B 1 (W t.1) (scale (β t) (W (g t)))) :
    ∃ r' : P → K, (∀ x, r' x ≠ 0) ∧
      ∀ t ∈ U, r t.1 * β t / r' (g t) ∈ menu B := by
  have e (t) (ht : t ∈ U) :
      close B 2 (scale (r t.1*β t) (W (g t))) (W a) := by
    rw [← scale_twice]
    exact ((v t ht).2.scaled _).flip.trans (q t ht)
  have pick (x : P) : ∃ c : K, c ≠ 0 ∧
      ∀ t ∈ U, g t=x → r t.1 * β t / c ∈ menu B := by
    by_cases h : ∃ t ∈ U, g t=x
    · obtain ⟨t,ht,rfl⟩ := h
      refine ⟨r t.1*β t,mul_ne_zero (p _) (v t ht).1,?_⟩
      intro u hu eq
      have d := e t ht
      rw [← eq] at d
      exact four_steps (z _) (mul_ne_zero (p _) (v t ht).1) (e u hu) d
    exact ⟨1,one_ne_zero,fun t ht eq => (h ⟨t,ht,eq⟩).elim⟩
  choose r' b w using pick
  exact ⟨r',b,fun t ht => w _ t ht rfl⟩

end GreenScale
end

/- # Simultaneously constant coefficients on many whole triples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenScale

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRecords GreenChanges
open NumberField
variable {K : Type} [Field K] [NumberField K]
    {A : Finset P} {L : Latin} {T U S : Finset Triple} {t : Triple}
    {k C D N n m r : ℕ} {a b c : P}
variable {B : Allowance K} {x y : K} {h p q : Place K → ℝ}
    {W : P → Place K → ℝ} {β γ : Triple → K} {g : Triple → P}


lemma choose_two (l r : Triple → K) (h : ∀ t ∈ U, l t ∈ menu B)
    (e : ∀ t ∈ U, r t ∈ menu B) :
    ∃ S ⊆ U, U.card ≤ (menu B).card^2*S.card ∧
      ∃ x y, ∀ t ∈ S, l t=x ∧ r t=y := by
  let f (t : Triple) := (l t, r t)
  have p := card_pos.mp (menu_pos B)
  obtain ⟨w,_,v⟩ := ((menu B) ×ˢ (menu B)).exists_max_image
    (fun z => (part U f z).card) (p.product p)
  refine ⟨part U f w,filter_subset ..,?_,w.1,w.2,?_⟩
  · have g := part_le (S:=U) (f:=f) (fun t a => mem_product.mpr ⟨h t a,e t a⟩) v
    rwa [card_product,← sq] at g
  exact fun _ a => Prod.mk.inj (mem_filter.mp a).2

def cost (B : Allowance K) (C : ℕ) := C^2 * (menu B).card^2

lemma cost_pos (B : Allowance K) (cp : 0 < C) : 0 < cost B C :=
  Nat.mul_pos (pow_pos cp _) (pow_pos (menu_pos _) _)

/-- The only arithmetic input is comparison of sizes at each place
after label-dependent weights. Different roles can be scaled separately. -/
theorem uniform (h : weights B T β γ W) (l : T ⊆ L.T)
    (s : supported T A) (p : A.Nonempty) (den : A.card^2 ≤ C*T.card) :
    ∃ S ⊆ T, A.card^2 ≤ cost B C*S.card ∧
      ∃ (r u v : P → K) (x y : K), (∀ a, r a ≠ 0) ∧
        ∀ t ∈ S, r t.1 * β t = x * u t.2.1 ∧ r t.1 * γ t = y * v t.2.2 := by
  obtain ⟨a,U,q,d,links⟩ := common_neighbor (S:=T) Prod.fst (fun t : Triple => t.2.2) p
    (fun _ z => (s _ z).1) (fun _ z => (s _ z).2.2)
    (fun _ z _ w => xz_inj l z w) den
  obtain ⟨r,rn,e⟩ := first_layer h links
  obtain ⟨u,un,f⟩ := second_layer (g:=fun t => t.2.1) h.pos rn e
    (β:=β) (fun t z => h.left _ (q z))
  obtain ⟨v,vn,g⟩ := second_layer (g:=fun t => t.2.2) h.pos rn e
    (β:=γ) (fun t z => h.right _ (q z))
  obtain ⟨S,sub,sz,x,y,w⟩ := choose_two
    (fun t => r t.1*β t/u t.2.1) (fun t => r t.1*γ t/v t.2.2) f g
  refine ⟨S,sub.trans q,d.trans ?_,r,u,v,x,y,rn,?_⟩
  · rw [cost,mul_assoc]
    exact Nat.mul_le_mul_left _ sz
  intro t z
  exact ⟨(div_eq_iff (un _)).mp (w t z).1,(div_eq_iff (vn _)).mp (w t z).2⟩

end GreenScale
end

/- # Number field coefficients and the cubic conclusion -/

noncomputable section
open scoped Classical
open Finset

namespace GreenScale

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRecords GreenChanges
open NumberField
variable {K : Type} [Field K] [NumberField K]
    {A : Finset P} {L : Latin} {T U S : Finset Triple} {t : Triple}
    {k C D N n m r : ℕ} {a b c : P}
variable {B : Allowance K} {x y : K} {h p q : Place K → ℝ}
    {W : P → Place K → ℝ} {β γ : Triple → K} {g : Triple → P}
variable {V : Type} [AddCommGroup V] [Module K V] {Q : P → V}


/-- Distinct labels are not proportional, even after arbitrary choices
of their representatives over K. -/
def projective (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (A : Finset P) (Q : P → V) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ x y : K, x ≠ 0 → y ≠ 0 → x • Q a = y • Q b → a=b

def relations (T : Finset Triple) (Q : P → V) (β γ : Triple → K) :=
  ∀ t ∈ T, Q t.1 = β t • Q t.2.1 + γ t • Q t.2.2

lemma additive_labels (h : weights B T β γ W) (l : T ⊆ L.T)
    (s : supported T A) (p : A.Nonempty) (den : A.card^2 ≤ C*T.card)
    (i : projective K A Q) (v : relations T Q β γ) :
    ∃ S ⊆ T, A.card^2 ≤ cost B C*S.card ∧
      ∃ (F G H : P → V), Set.InjOn F (↑A : Set P) ∧ ∀ t ∈ S, F t.1+H t.2.2=G t.2.1 := by
  obtain ⟨S,u,w,r,b,c,x,y,rn,g⟩ := uniform h l s p den
  refine ⟨S,u,w,fun a => r a • Q a,fun a => (x*b a) • Q a,fun a => -((y*c a) • Q a),
    fun _ e _ f z => i _ e _ f _ _ (rn _) (rn _) z,?_⟩
  intro t a
  obtain ⟨m,n⟩ := g t a
  dsimp only
  rw [v t (u a),smul_add,smul_smul,smul_smul,m,n,add_neg_cancel_right]

/-- Every place can have its own weights. Neither a simultaneous
choice of integral representatives nor a lattice theorem is required. -/
theorem weighted_capture (B : Allowance K) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A : Finset P} {T : Finset Triple} {L : Latin}
      {V : Type} [AddCommGroup V] [Module K V] {Q : P → V}
      {β γ : Triple → K} {W : P → Place K → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → T ⊆ L.T →
      A.card^2 ≤ C*T.card → weights B T β γ W → projective K A Q →
      relations T Q β γ → richCopy T A.card H := by
  obtain ⟨H,N,z,w⟩ := GreenLabels.group_labels k (cost B C) 1 hk (cost_pos _ hc)
  refine ⟨H,N+1,z,?_⟩
  intro A T L V i m Q β γ W big cap d sub den h p rel
  obtain ⟨U,u,y,F,G,J,inj,g⟩ := additive_labels h sub d.support (card_pos.mp (by omega)) den p rel
  apply GreenLabels.rich_mono u le_rfl
  apply w (G:=Multiplicative V) (f:=Multiplicative.ofAdd ∘ F) (g:=Multiplicative.ofAdd ∘ G)
    (h:=Multiplicative.ofAdd ∘ J) (by omega) cap (d.sub u) y
  · exact g
  intro a
  apply bounded_small
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨s,e⟩ := mem_filter.mp hb
  obtain ⟨q,r⟩ := mem_filter.mp hc
  exact inj s q (congrArg Multiplicative.toAdd (e.trans r.symm))

end GreenScale
end

/- # Bounded local comparisons cannot persist after erasure -/

noncomputable section
open scoped Classical
open Finset

namespace GreenScale

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRecords GreenChanges
open NumberField
variable {K : Type} [Field K] [NumberField K]
    {A : Finset P} {L : Latin} {T U S : Finset Triple} {t : Triple}
    {k C D N n m r : ℕ} {a b c : P}
variable {B : Allowance K} {x y : K} {h p q : Place K → ℝ}
    {W : P → Place K → ℝ} {β γ : Triple → K} {g : Triple → P}
variable {V : Type} [AddCommGroup V] [Module K V] {Q : P → V}

open GreenGrowth (marksOf support_self marks_le)
open GreenWindows (patch on_support)
open GreenLattice (clear clear_no_hits radius)
variable {f : Triple → ℤ × ℤ} {z : ℤ × ℤ}

/-- In a surviving diagram, any bounded local comparison model uses
few whole records. All auxiliary data can depend on the chosen disk. -/
theorem clear_few (B : Allowance K) (k C r : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ M : ℕ, ∀ {A : Finset P} {T U : Finset Triple} {L : Latin} {f : Triple → ℤ × ℤ}
      {m : ℕ} {z : ℤ × ℤ} {V : Type} [AddCommGroup V] [Module K V]
      {Q : P → V} {β γ : Triple → K} {W : P → Place K → ℝ},
      M ≤ m → Green69.AtMostOnLine k A → triples A T → T ⊆ L.T → clear T f r →
      U ⊆ patch T f z m → (marksOf U).card ≤ C*m →
      weights B U β γ W → projective K (marksOf U) Q → relations U Q β γ →
      C*U.card < m^2 := by
  obtain ⟨H,N,p,a⟩ := weighted_capture B k (C^2*C) hk (by positivity)
  refine ⟨C*N+radius (C*H) r,?_⟩
  intro A T U L f m z V i j Q β γ W big cap d sub c w s h g e
  by_contra! den
  have t : U ⊆ T := w.trans (filter_subset ..)
  have size := den.trans (Nat.mul_le_mul_left _
    (GreenSweep.sup_count (t.trans sub) (support_self U)))
  have width : m ≤ C*(marksOf U).card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact size.trans (Nat.mul_le_mul_right _ (by nlinarith))
  have nw : N ≤ (marksOf U).card :=
    Nat.le_of_mul_le_mul_left ((show C*N ≤ m by omega).trans width) hc
  have du : (marksOf U).card^2 ≤ C^2*C*U.card := calc
    _ ≤ (C*m)^2 := Nat.pow_le_pow_left s _
    _ ≤ _ := by rw [mul_pow,mul_assoc];exact Nat.mul_le_mul_left _ den
  have cu : Green69.AtMostOnLine k (marksOf U) :=
    fun X y => cap X (y.trans (marks_le (d.sub t).support))
  obtain ⟨F,ir,q⟩ := a nw cu (on_support (d.sub t)) (t.trans sub) du h g e
  apply clear_no_hits sub c (show 0 < C*H by positivity) (show radius (C*H) r ≤ m by omega) z
  refine ⟨F,ir,size.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ w))))

end GreenScale
end
