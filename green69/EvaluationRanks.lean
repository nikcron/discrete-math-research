import RadialPosition

/-! # A summable filtration by evaluation rank

Let F and G be real function spaces on a set. Suppose F interpolates
on pairs and all products of two functions from F belong to G. If G
has no singleton support on the sample, its evaluation rank there is
at least 4/3 times the rank of F. See GreenEval.growth.

At successive degrees maximize cardinality minus m times the rank
within the previous remainder. The layers have bounded total rank
and each layer has at most m times the rank many marks in every
subset. See GreenEval.total, Best.thin and Best.separator.
-/

/- # The rank of a space of real functions on a finite sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

def restrict (S : Finset I) : (I → ℝ) →ₗ[ℝ] (↥S → ℝ) where
  toFun f x := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def onSample (V : Submodule ℝ (I → ℝ)) (S : Finset I) := V.map (restrict S)

def cost (V : Submodule ℝ (I → ℝ)) (S : Finset I) := finrank ℝ (onSample V S)

def free (V : Submodule ℝ (I → ℝ)) (S : Finset I) :=
  ∀ f : I → ℝ, ∃ g ∈ V, ∀ i ∈ S, g i = f i

def controls (V : Submodule ℝ (I → ℝ)) (B S : Finset I) :=
  ∀ g ∈ V, (∀ i ∈ B, g i=0) → ∀ i ∈ S, g i=0

lemma ambient (S : Finset I) : finrank ℝ (↥S → ℝ) = S.card := by simp

lemma cost_le (V : Submodule ℝ (I → ℝ)) (S : Finset I) : cost V S ≤ S.card :=
  (onSample V S).finrank_le.trans_eq (ambient S)

lemma free.full (s : free V S) : onSample V S=⊤ := by
  apply top_unique
  intro u _
  obtain ⟨g,b,h⟩ := s (fun i => if q : i ∈ S then u ⟨i,q⟩ else 0)
  refine ⟨g,b,?_⟩
  ext i
  exact (h i i.property).trans (dif_pos i.property)

lemma free.eq (s : free V S) : cost V S = S.card := by
  rw [cost,s.full,finrank_top,ambient]

lemma of_full (s : cost V S = S.card) : free V S := by
  have t : onSample V S=⊤ := Submodule.eq_top_of_finrank_eq (s.trans (ambient S).symm)
  intro f
  have h : restrict S f ∈ onSample V S := by rw [t];trivial
  obtain ⟨g,b,e⟩ := h
  exact ⟨g,b,fun i h => congrFun e ⟨i,h⟩⟩

lemma free.mono (s : free V S) (e : V ≤ F) (z : B ⊆ S) : free F B := by
  intro f
  obtain ⟨g,b,h⟩ := s f
  exact ⟨g,e b,fun _ q => h _ (z q)⟩

end GreenEval
end

/- # Interpolation bases and determining subsets -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

lemma controls.le (c : controls V B S) (s : B ⊆ S) : cost V S ≤ cost V B := by
  let r : (↥S → ℝ) →ₗ[ℝ] (↥B → ℝ) :=
    { toFun := fun f i => f ⟨i,s i.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have m : ∀ f : ↥(onSample V S), r f.val ∈ onSample V B := by
    rintro ⟨_,g,h,rfl⟩
    exact ⟨g,h,rfl⟩
  let p := (r.comp (onSample V S).subtype).codRestrict (onSample V B) m
  have j : Function.Injective p := by
    rintro ⟨_,f,a,rfl⟩ ⟨_,g,b,rfl⟩ e
    have q : ∀ i ∈ B, (f-g) i=0 := fun i h => sub_eq_zero.mpr
      (congrFun (congrArg Subtype.val e) ⟨i,h⟩)
    apply Subtype.ext
    ext i
    exact sub_eq_zero.mp (c (f-g) (V.sub_mem a b) q i i.property)
  exact LinearMap.finrank_le_finrank_of_injective j

lemma controls.card (c : controls V B S) (s : B ⊆ S) : cost V S ≤ B.card :=
  (c.le s).trans (cost_le ..)

lemma free.extend (h : free V B) (t : f ∈ V) (z : ∀ i ∈ B, f i=0) (n : f a ≠ 0) :
    free V (insert a B) := by
  intro u
  obtain ⟨g,b,e⟩ := h u
  refine ⟨g+((u a-g a)/f a) • f,V.add_mem b (V.smul_mem _ t),?_⟩
  intro i hi
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases mem_insert.mp hi with rfl|s
  · rw [div_mul_cancel₀ _ n]
    ring
  rw [z i s,mul_zero,add_zero,e _ s]

lemma exists_basis (V : Submodule ℝ (I → ℝ)) (S : Finset I) :
    ∃ B ⊆ S, free V B ∧ controls V B S := by
  let E := S.powerset.filter (free V)
  have n : ∅ ∈ E := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ => ⟨0,V.zero_mem,by simp⟩⟩
  obtain ⟨B,h,q⟩ := E.exists_max_image Finset.card ⟨∅,n⟩
  obtain ⟨b,t⟩ := mem_filter.mp h
  have s := mem_powerset.mp b
  refine ⟨B,s,t,?_⟩
  intro f w z i g
  by_contra v
  have e : insert i B ∈ E := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset g s),t.extend w z v⟩
  have l := q _ e
  rw [card_insert_of_notMem (show i ∉ B from fun p => v (z _ p))] at l
  omega

end GreenEval
end

/- # Rank increments by imposing vanishing conditions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

lemma cost_mono (e : V ≤ F) (s : B ⊆ S) : cost V B ≤ cost F S := by
  let r : (↥S → ℝ) →ₗ[ℝ] (↥B → ℝ) :=
    { toFun := fun f i => f ⟨i,s i.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have m : onSample V B ≤ (onSample F S).map r := by
    rintro _ ⟨g,h,rfl⟩
    exact ⟨restrict S g,⟨g,e h,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono m).trans (Submodule.finrank_map_le ..)

lemma cost_empty (V : Submodule ℝ (I → ℝ)) : cost V ∅=0 :=
  Nat.eq_zero_of_le_zero (cost_le ..)

def vanish (V : Submodule ℝ (I → ℝ)) (B : Finset I) : Submodule ℝ (I → ℝ) where
  carrier := {f | f ∈ V ∧ ∀ i ∈ B, f i=0}
  zero_mem' := ⟨V.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    intro f g u v
    exact ⟨V.add_mem u.1 v.1,fun i h => by rw [Pi.add_apply,u.2 i h,v.2 i h,add_zero]⟩
  smul_mem' := by
    intro c f u
    exact ⟨V.smul_mem c u.1,fun i h => by rw [Pi.smul_apply,u.2 i h,smul_zero]⟩

lemma vanish_le (V : Submodule ℝ (I → ℝ)) (B : Finset I) : vanish V B ≤ V :=
  fun _ x => x.1

lemma vanish_mono (e : V ≤ F) (s : B ⊆ S) : vanish V S ≤ vanish F B :=
  fun _ x => ⟨e x.1,fun _ v => x.2 _ (s v)⟩

lemma free.glue (p : free V U) (s : U ⊆ B) (q : free (vanish V B) W) :
    free V (U ∪ W) := by
  intro f
  obtain ⟨g,t,z⟩ := p f
  obtain ⟨h,a,c⟩ := q (f-g)
  refine ⟨g+h,V.add_mem t a.1,?_⟩
  intro i hi
  rw [Pi.add_apply]
  rcases mem_union.mp hi with u|w
  · rw [a.2 i (s u),add_zero,z _ u]
  rw [c _ w,Pi.sub_apply]
  ring

lemma free.disj (s : U ⊆ B) (q : free (vanish V B) W) : Disjoint U W := by
  obtain ⟨f,t,z⟩ := q 1
  apply disjoint_left.mpr
  intro i u w
  exact zero_ne_one ((t.2 _ (s u)).symm.trans (z i w))

lemma controls.glue (p : controls V U B) (q : controls (vanish V B) W S) :
    controls V (U ∪ W) (B ∪ S) := by
  intro f g z
  have t := p _ g (fun i u => z _ (mem_union_left W u))
  have h := q f ⟨g,t⟩ (fun i w => z _ (mem_union_right U w))
  exact fun _ u => (mem_union.mp u).elim (t _) (h _)

lemma incremental (V : Submodule ℝ (I → ℝ)) (B S : Finset I) :
    cost V (B ∪ S)=cost V B+cost (vanish V B) S := by
  obtain ⟨U,u,p,h⟩ := exists_basis V B
  obtain ⟨W,w,q,t⟩ := exists_basis (vanish V B) S
  have s := union_subset_union u w
  have i := p.glue u q
  have e := (h.glue t).le s
  rw [le_antisymm e (cost_mono le_rfl s),i.eq,card_union_of_disjoint (free.disj u q),
    le_antisymm (h.le u) (cost_mono le_rfl u),le_antisymm (t.le w) (cost_mono le_rfl w),
    p.eq,q.eq]

end GreenEval
end

/- # Minimal dependence after imposing zeros -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

/-- No function in V restricts to a singleton support on S. -/
def closedSupport (V : Submodule ℝ (I → ℝ)) (S : Finset I) :=
  ∀ a ∈ S, ∀ f ∈ V, (∀ i ∈ S, i ≠ a → f i=0) → f a=0

lemma closedSupport.no_free (c : closedSupport V S) (p : S.Nonempty) : ¬free V S := by
  intro l
  obtain ⟨i,g⟩ := p
  obtain ⟨f,t,z⟩ := l (fun x => if x=i then 1 else 0)
  have w := c i g f t (fun j q n => (z j q).trans (if_neg n))
  exact zero_ne_one (w.symm.trans ((z _ g).trans (if_pos rfl)))

lemma closedSupport.drop (c : closedSupport V S) (B : Finset I) :
    closedSupport (vanish V B) (S \ B) := by
  intro a g f t z
  apply c a (mem_sdiff.mp g).1 f t.1
  intro x u n
  by_cases q : x ∈ B
  · exact t.2 _ q
  exact z x (mem_sdiff.mpr ⟨u,q⟩) n

lemma empty_free (V : Submodule ℝ (I → ℝ)) : free V ∅ :=
  fun _ => ⟨0,V.zero_mem,by simp⟩

lemma circuit (n : ¬free V S) :
    ∃ B ⊆ S, B.Nonempty ∧ closedSupport V B ∧ B.card ≤ cost V B+1 := by
  let W := S.powerset.filter fun T => ¬free V T
  have v : S ∈ W := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n⟩
  obtain ⟨B,h,z⟩ := W.exists_min_image Finset.card ⟨S,v⟩
  obtain ⟨t,q⟩ := mem_filter.mp h
  have b := mem_powerset.mp t
  have p : B.Nonempty := nonempty_iff_ne_empty.mpr fun e => q (e.symm ▸ empty_free V)
  have w (a) (u : a ∈ B) : free V (B.erase a) := by
    by_contra x
    exact (card_erase_lt_of_mem u).not_ge (z _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans b),x⟩))
  refine ⟨B,b,p,?_,?_⟩
  · intro a g f l r
    by_contra x
    have e := (w a g).extend l (fun i s => r _ (mem_erase.mp s).2 (mem_erase.mp s).1) x
    exact q ((insert_erase g) ▸ e)
  obtain ⟨i,l⟩ := p
  have e := cost_mono (le_refl V) (erase_subset i B)
  rw [(w i l).eq,card_erase_of_mem l] at e
  omega

end GreenEval
end

/- # A basis and its complement both determine the lower-degree functions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

def products (F G : Submodule ℝ (I → ℝ)) :=
  ∀ f ∈ F, ∀ g ∈ F, f*g ∈ G

def separates (F : Submodule ℝ (I → ℝ)) (A : Finset I) :=
  ∀ S ⊆ A, S.card ≤ 2 → free F S

lemma volume (p : products F G) (c : closedSupport (vanish G T) S)
    (w : free F B) :
    controls (vanish F T) (S \ B) S := by
  intro f v h i u
  by_cases q : i ∈ B
  · obtain ⟨g,t,z⟩ := w (fun x => if x=i then 1 else 0)
    have m : f*g ∈ vanish G T :=
      ⟨p _ v.1 g t,fun j l => by rw [Pi.mul_apply,v.2 _ l,zero_mul]⟩
    have e : (f*g) i=0 := by
      apply c _ u _ m
      intro j hj ne
      rw [Pi.mul_apply]
      by_cases a : j ∈ B
      · rw [z j a,if_neg ne,mul_zero]
      rw [h _ (mem_sdiff.mpr ⟨hj,a⟩),zero_mul]
    simpa [z i q] using e
  exact h i (mem_sdiff.mpr ⟨u,q⟩)

lemma half (p : products F G) (c : closedSupport (vanish G T) S) :
    2*cost (vanish F T) S ≤ S.card := by
  obtain ⟨B,b,q,w⟩ := exists_basis (vanish F T) S
  have v := volume p c (q.mono (vanish_le ..) Subset.rfl)
  have f := v.card (sdiff_subset ..)
  rw [card_sdiff_of_subset b] at f
  have l := w.card b
  have j := card_le_card b
  omega

lemma gain (p : products F G) (z : separates F A) (u : S ⊆ A)
    (c : closedSupport (vanish G T) S) (v : S.card ≤ cost (vanish G T) S+1) :
    4*cost (vanish F T) S ≤ 3*cost (vanish G T) S := by
  by_cases k : S.card ≤ 2
  · have t := (volume p c (z S u k)).card (sdiff_subset ..)
    simp at t
    omega
  have l := half p c
  omega

end GreenEval
end

/- # A strict rank increase without singleton supports -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

theorem growth (p : products F G) (z : separates F A) (c : closedSupport G A) :
    4*cost F A ≤ 3*cost G A := by
  let W := A.powerset.filter fun T => 4*cost F T ≤ 3*cost G T
  have v : ∅ ∈ W := by simp [W,cost_empty]
  obtain ⟨B,h,q⟩ := W.exists_max_image Finset.card ⟨∅,v⟩
  obtain ⟨l,g⟩ := mem_filter.mp h
  have b := mem_powerset.mp l
  rcases (A \ B).eq_empty_or_nonempty with u|u
  · have e := Subset.antisymm (sdiff_eq_empty_iff_subset.mp u) b
    rwa [e]
  obtain ⟨S,s,ne,k,d⟩ := circuit ((c.drop B).no_free u)
  have w := gain p z (s.trans (sdiff_subset ..)) k d
  have t : B ∪ S ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset b (s.trans (sdiff_subset ..))),?_⟩
    rw [incremental,incremental G B S]
    omega
  obtain ⟨x,hx⟩ := ne
  exact False.elim ((card_lt_card (show B ⊂ B ∪ S from
    ⟨subset_union_left,fun y => (mem_sdiff.mp (s hx)).2 (y (mem_union_right B hx))⟩)).not_ge (q _ t))

lemma closed_of_cost (p : 1 < m)
    (b : ∀ B ⊆ S, B.card + m*cost V S ≤ S.card + m*cost V B) :
    closedSupport V S := by
  intro i hi f a h
  by_contra v
  obtain ⟨B,s,r,t⟩ := exists_basis V (S.erase i)
  have z : i ∉ B := fun w => notMem_erase i S (s w)
  have y := r.extend a (fun j u => h _ (mem_erase.mp (s u)).2 (mem_erase.mp (s u)).1) v
  have g := cost_mono (le_refl V) (show insert i B ⊆ S from
    insert_subset hi (s.trans (erase_subset ..)))
  rw [y.eq,card_insert_of_notMem z] at g
  have e := (Nat.mul_le_mul_left m (show cost V (S.erase i)+1 ≤ cost V S from
    (Nat.add_le_add_right (t.card s) _).trans g))
  rw [mul_add,mul_one] at e
  have w := b _ (erase_subset i S)
  rw [card_erase_of_mem hi] at w
  omega


end GreenEval
end

/- # Maximizing size minus the rank penalty -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

structure Best (V : Submodule ℝ (I → ℝ)) (m : ℕ) (A B : Finset I) : Prop where
  sub : B ⊆ A
  opt : ∀ T ⊆ A, T.card+m*cost V B ≤ B.card+m*cost V T

lemma choose_best (V : Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) :
    ∃ B, Best V m A B := by
  let score (T : Finset I) := (T.card:ℤ)-(m*cost V T:ℕ)
  obtain ⟨B,h,z⟩ := A.powerset.exists_max_image score
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨B,mem_powerset.mp h,?_⟩
  intro T t
  have g := z T (mem_powerset.mpr t)
  unfold score at g
  omega

lemma Best.closed (t : Best V m A B) (p : 1 < m) : closedSupport V B :=
  closed_of_cost p (fun T s => t.opt T (s.trans t.sub))

lemma Best.le (t : Best V m A B) : m*cost V B ≤ B.card := by
  simpa [cost_empty] using t.opt ∅ (empty_subset _)

lemma Best.thin (t : Best V m A B) (s : S ⊆ A \ B) : S.card ≤ m*cost V S := by
  have n : Disjoint B S :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp (s y)).2 x
  have b := t.opt _ (union_subset t.sub (s.trans (sdiff_subset ..)))
  rw [card_union_of_disjoint n,incremental,mul_add] at b
  have g := Nat.mul_le_mul_left m (cost_mono (vanish_le V B) (show S ⊆ S from Subset.rfl))
  omega

lemma Best.separator (t : Best V m A B) (h : x ∈ A \ B) :
    ∃ f ∈ V, (∀ i ∈ B, f i=0) ∧ f x ≠ 0 := by
  by_contra! w
  have c : controls V B (insert x B) := by
    intro f q z i a
    rcases mem_insert.mp a with rfl|u
    · exact w _ q z
    exact z i u
  obtain ⟨s,n⟩ := mem_sdiff.mp h
  have e := t.opt _ (insert_subset s t.sub)
  rw [card_insert_of_notMem n] at e
  have g := Nat.mul_le_mul_left m (c.le (subset_insert ..))
  omega

lemma transfer (t : Best F m A B) (v : Best G m B S)
    (p : 1 < m) (z : separates F A) (l : products F G) :
    4*(m*cost F B) ≤ 4*(B.card-S.card)+3*(m*cost G S) := by
  have b : separates F S := fun _ h => z _ (h.trans (v.sub.trans t.sub))
  have a := growth l b (v.closed p)
  have f := t.opt S (v.sub.trans t.sub)
  have s := card_le_card v.sub
  have e := Nat.mul_le_mul_left m a
  rw [mul_left_comm m 4,mul_left_comm m 3] at e
  omega

end GreenEval
end

/- # The successive sample layers and their total rank -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}
variable {L : ℕ → Submodule ℝ (I → ℝ)}

def rest (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) : ℕ → Finset I
  | 0 => A
  | k+1 => (choose_best (L k) m (rest L m A k)).choose

def layer (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) (k : ℕ) :=
  rest L m A k \ rest L m A (k+1)

lemma chosen (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) (k : ℕ) :
    Best (L k) m (rest L m A k) (rest L m A (k+1)) :=
  (choose_best ..).choose_spec

lemma nested (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) :
    Antitone (rest L m A) :=
  antitone_nat_of_succ_le fun i => (chosen L m A i).sub

lemma rest_sub (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) (k : ℕ) :
    rest L m A k ⊆ A :=
  (nested L m A) (Nat.zero_le k)

lemma layer_sub (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) (k : ℕ) :
    layer L m A k ⊆ A := (sdiff_subset ..).trans (rest_sub ..)

lemma layer_unique (u : a ∈ layer L m A d) (v : a ∈ layer L m A k) : d=k := by
  rcases lt_trichotomy d k with h|h|h
  · exact False.elim ((mem_sdiff.mp u).2 (nested L m A h (mem_sdiff.mp v).1))
  · exact h
  exact False.elim ((mem_sdiff.mp v).2 (nested L m A h (mem_sdiff.mp u).1))

structure Filtered (L : ℕ → Submodule ℝ (I → ℝ)) (A : Finset I) : Prop where
  sep : ∀ i, separates (L i) A
  mul : ∀ i, products (L i) (L (i+1))

def price (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) (i : ℕ) :=
  m*cost (L i) (rest L m A (i+1))

lemma reserve (f : Filtered L A) (mp : 1 < m) (k : ℕ) :
    (∑ i ∈ range k, price L m A i) + 4*(rest L m A (k+1)).card ≤
    4*A.card + 3*price L m A k := by
  induction k with
  | zero =>
    rw [range_zero,sum_empty]
    have := card_le_card (rest_sub L m A (0+1))
    omega
  | succ k ih =>
    rw [sum_range_succ]
    have z : separates (L k) (rest L m A k) :=
      fun _ s => f.sep _ _ (s.trans (rest_sub ..))
    have e := transfer (chosen L m A k) (chosen L m A (k+1)) mp z (f.mul k)
    have a := card_le_card (chosen L m A (k+1)).sub
    unfold price at ih ⊢
    omega

lemma sum_price (f : Filtered L A) (mp : 1 < m) (k : ℕ) :
    ∑ i ∈ range k, price L m A i ≤ 4*A.card := by
  have e := reserve f mp k
  have t : price L m A k ≤ (rest L m A (k+1)).card := (chosen ..).le
  omega

end GreenEval
end

/- # A bounded list of layers containing every mark -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}
variable {L : ℕ → Submodule ℝ (I → ℝ)}

def steps (A : Finset I) := 4*A.card+1

lemma exhaust (f : Filtered L A) (mp : 1 < m) :
    rest L m A (steps A) = ∅ := by
  by_contra v
  obtain ⟨x,h⟩ := nonempty_iff_ne_empty.mpr v
  have t (i) (z : i ∈ range (steps A)) : 1 ≤ price L m A i := by
    have e : x ∈ rest L m A (i+1) := nested L m A (mem_range.mp z) h
    have u := f.sep i {x} (singleton_subset_iff.mpr (rest_sub L m A (i+1) e)) (by simp)
    have p := cost_mono (le_refl (L i)) (singleton_subset_iff.mpr e)
    rw [u.eq,card_singleton] at p
    exact p.trans (Nat.le_mul_of_pos_left _ (by omega))
  have b := (sum_le_sum t).trans (sum_price f mp (steps A))
  simp [steps] at b

lemma found (f : Filtered L A) (mp : 1 < m) (x : I) (h : x ∈ A) :
    ∃ j ∈ range (steps A), x ∈ layer L m A j := by
  have t (n : ℕ) (u : x ∉ rest L m A n) : ∃ j ∈ range n, x ∈ layer L m A j := by
    induction n with
    | zero => exact (u h).elim
    | succ n ih =>
      by_cases q : x ∈ rest L m A n
      · exact ⟨n,mem_range.mpr (Nat.lt_succ_self _),mem_sdiff.mpr ⟨q,u⟩⟩
      obtain ⟨j,l,b⟩ := ih q
      exact ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp l)),b⟩
  exact t _ (by rw [exhaust f mp];simp)

def index (L : ℕ → Submodule ℝ (I → ℝ)) (m : ℕ) (A : Finset I) (x : I) :=
  if h : ∃ i, x ∈ layer L m A i then h.choose else 0

lemma belongs (f : Filtered L A) (mp : 1 < m) (h : x ∈ A) :
    x ∈ layer L m A (index L m A x) := by
  obtain ⟨j,_,z⟩ := found f mp _ h
  have v : ∃ i, x ∈ layer L m A i := ⟨j,z⟩
  rw [index,dif_pos v]
  exact v.choose_spec

lemma index_eq (h : x ∈ layer L m A j) : index L m A x=j := by
  have v : ∃ i, x ∈ layer L m A i := ⟨j,h⟩
  rw [index,dif_pos v]
  exact layer_unique v.choose_spec h

lemma index_lt (f : Filtered L A) (mp : 1 < m) (h : x ∈ A) :
    index L m A x < steps A := by
  obtain ⟨j,u,z⟩ := found f mp _ h
  rw [index_eq z]
  exact mem_range.mp u

end GreenEval
end

/- # A uniform bound on the sum of ranks across layers -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}
variable {L : ℕ → Submodule ℝ (I → ℝ)}

def slow (L : ℕ → Submodule ℝ (I → ℝ)) (k : ℕ) :=
  (∀ S : Finset I, cost (L 0) S ≤ k) ∧
  ∀ (i : ℕ) (S : Finset I), cost (L (i+1)) S ≤ k*cost (L i) S

lemma next_cost (w : slow L k) (A : Finset I) (m i : ℕ) :
    m*cost (L (i+1)) (layer L m A (i+1)) ≤ k*price L m A i := by
  rw [price,mul_left_comm k m]
  exact Nat.mul_le_mul_left _ ((cost_mono le_rfl (show layer L m A (i+1) ⊆
    rest L m A (i+1) from sdiff_subset ..)).trans (w.2 i _))

theorem total (f : Filtered L A) (w : slow L k) (p : 1 < m) (l : m ≤ A.card)
    (n : ℕ) :
    (∑ i ∈ range n, cost (L i) (layer L m A i))*m ≤ 5*k*A.card := by
  rcases n with _|n
  · simp
  rw [sum_range_succ',add_mul]
  have z : (∑ i ∈ range n, cost (L (i+1)) (layer L m A (i+1)))*m ≤ k*(4*A.card) := by
    rw [mul_comm _ m,mul_sum]
    apply (sum_le_sum (fun i _ => next_cost w A m i)).trans
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (sum_price f p _)
  have e := Nat.mul_le_mul (w.1 (layer L m A 0)) l
  linarith only [z,e]

lemma later_zero {i : ℕ} (h : x ∈ layer L m A i) {j : ℕ} (e : i < j)
    (v : y ∈ layer L m A j) :
    ∃ f ∈ L i, f x ≠ 0 ∧ f y=0 := by
  obtain ⟨f,t,z,n⟩ := (chosen L m A i).separator h
  exact ⟨f,t,n,z _ (nested L m A e (mem_sdiff.mp v).1)⟩


end GreenEval
end
