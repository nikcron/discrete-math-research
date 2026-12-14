import OrderChanges

/-!
# Single changes of order and the direction of an auxiliary chord

A partial Latin table of triples is also given an auxiliary drawing.
At a pivot the endpoints agree in an ordered auxiliary value. For
each two endpoints there is a preferred orientation such that a weak
comparison in that orientation at one pivot becomes strict at every
later pivot. There is no bound on how many endpoints can tie.

Refine these orders, preserving the prescribed pairs but keeping at most
two endpoints per level. Each ordered comparison changes at most once.
The earlier GreenOrders.order_capture then gives an irreducible cubic
containing a positive fraction of the triples in the original capped
plane, with no bound on line occupancies in the auxiliary drawing.
-/

noncomputable section
open scoped Classical
open Finset
namespace GreenCrossing

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords GreenOrders
variable {A B E : Finset P} {T : Finset Triple} {x y k j : P} {n C d : ℕ}
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    {v : P → α} {b : P → β} {F : P → P → α}

/-- Pairs are disjoint at each pivot. The pivot itself is the middle entry. -/
structure Pairs (E B : Finset P) (T : Finset Triple) : Prop where
  mem : ∀ t ∈ T, t.1 ∈ E ∧ t.2.1 ∈ B ∧ t.2.2 ∈ E
  left : ∀ {i a c p : P}, (i,p,a) ∈ T → (i,p,c) ∈ T → a = c
  right : ∀ {i a c p : P}, (a,p,i) ∈ T → (c,p,i) ∈ T → a = c
  apart : ∀ {i a c p : P}, (i,p,a) ∈ T → (c,p,i) ∈ T → False

def rank (E : Finset P) (v : P → α) (x : P) := (E.filter fun y => v y < v x).card

lemma strict (hx : x ∈ E) (lt : v x < v y) : rank E v x < rank E v y := by
  apply card_lt_card
  refine ⟨?_,fun h => ?_⟩
  · intro z hz
    obtain ⟨a,u⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨a,u.trans lt⟩
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2

lemma rank_eq (hx : x ∈ E) (hy : y ∈ E) (e : rank E v x = rank E v y) : v x = v y :=
  le_antisymm (le_of_not_gt fun h => e.not_gt (strict hy h))
    (le_of_not_gt fun h => e.not_lt (strict hx h))

lemma index_lt (hx : x ∈ E) (v : P → α) : rank E v x < E.card := by
  apply card_lt_card
  exact ⟨filter_subset ..,fun h => lt_irrefl _ (mem_filter.mp (h hx)).2⟩

lemma sorted_list (ne : B.Nonempty) (inj : Set.InjOn b ↑B) :
    ∃ Y : ℕ → P, (∀ i, Y i ∈ B) ∧ Monotone (b ∘ Y) ∧
      ∀ p ∈ B, Y (rank B b p) = p := by
  let a := rank B b
  have ha : Set.InjOn a ↑B := fun _ hx _ hy e => inj hx hy (rank_eq hx hy e)
  have he : B.image a = range B.card := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun p hp =>
      mem_range.mpr (index_lt hp b)) ?_
    rw [card_range,card_image_of_injOn ha]
  have ok (i : ℕ) : ∃ p ∈ B, a p = min i (B.card-1) := by
    apply mem_image.mp
    rw [he,mem_range]
    have := card_pos.mpr ne
    omega
  choose Y hy using ok
  refine ⟨Y,fun i => (hy i).1,?_,?_⟩
  · intro i j ij
    apply le_of_not_gt
    intro ht
    have := strict (hy j).1 ht
    change a (Y j) < a (Y i) at this
    rw [(hy i).2,(hy j).2] at this
    omega
  intro p hp
  apply ha (hy _).1 hp
  exact (hy _).2.trans (min_eq_left (Nat.le_sub_one_of_lt (index_lt hp b)))

def mate (T : Finset Triple) (p x : P) : P :=
  if h : ∃ a : P, (a,p,x) ∈ T then h.choose else x

lemma pair_match (h : Pairs E B T) (t : (x,k,y) ∈ T) :
    mate T k x = mate T k y := by
  have none : ¬∃ a, (a,k,x) ∈ T := fun ⟨_,u⟩ => h.apart t u
  have some : ∃ a, (a,k,y) ∈ T := ⟨_,t⟩
  rw [mate,mate,dif_neg none,dif_pos some]
  exact h.right t some.choose_spec

lemma mate_cap (h : Pairs E B T) (p a : P) : (part E (mate T p) a).card ≤ 2 := by
  have prop (i) (hi : i ∈ part E (mate T p) a) : i = a ∨ (a,p,i) ∈ T := by
    have he := (mem_filter.mp hi).2
    unfold mate at he
    split at he
    · rename_i e
      exact Or.inr (he ▸ e.choose_spec)
    exact Or.inl he
  by_cases u : ∃ i, (a,p,i) ∈ T
  · obtain ⟨i,hi⟩ := u
    apply le_trans _ (show ({a,i} : Finset P).card ≤ 2 from card_le_two)
    apply card_le_card
    intro j hj
    exact mem_insert.mpr ((prop j hj).imp_right fun t => mem_singleton.mpr (h.left t hi))
  have sub : part E (mate T p) a ⊆ {a} := fun i hi =>
    mem_singleton.mpr ((prop i hi).resolve_right (fun g => u ⟨i,g⟩))
  exact (card_le_card sub).trans (by simp)

def code (T : Finset Triple) (F : P → P → α) (p x : P) : α ×ₗ (ℝ ×ₗ ℝ) :=
  toLex (F p x,toLex (mate T p x))

def level (T : Finset Triple) (E : Finset P) (F : P → P → α) (p x : P) : ℝ :=
  rank E (code T F p) x

lemma level_strict (T : Finset Triple) (hx : x ∈ E) {p : P} (lt : F p x < F p y) :
    level T E F p x < level T E F p y := by
  apply Nat.cast_lt.mpr
  exact strict hx (Prod.Lex.toLex_lt_toLex.mpr (.inl lt))

lemma level_cap (h : Pairs E B T) (F : P → P → α) (p : P) (u : ℝ) :
    (part E (level T E F p) u).card ≤ 2 := by
  rcases eq_empty_or_nonempty (part E (level T E F p) u) with a|⟨x,hx⟩
  · simp [a]
  obtain ⟨ex,px⟩ := mem_filter.mp hx
  refine le_trans (card_le_card ?_) (mate_cap h p (mate T p x))
  intro y hy
  obtain ⟨ey,py⟩ := mem_filter.mp hy
  have e : rank E (code T F p) y = rank E (code T F p) x :=
    Nat.cast_injective (py.trans px.symm)
  exact mem_filter.mpr ⟨ey,congrArg (fun t : α ×ₗ (ℝ ×ₗ ℝ) =>
    ofLex (ofLex t).2) (rank_eq ey ex e)⟩

def rises (B : Finset P) (b : P → β) (F : P → P → α) (x y : P) :=
  ∀ p ∈ B, ∀ q ∈ B, b p < b q → F p x ≤ F p y → F q x < F q y

def oneChange (B E : Finset P) (b : P → β) (F : P → P → α) :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → rises B b F x y ∨ rises B b F y x

lemma one_jump (g : ℕ → P → ℝ) (x y : P) (n : ℕ)
    (a : ∀ i j : ℕ, i ≤ j → g i y < g i x → g j y < g j x) :
    (swaps g n x y).card ≤ 1 := by
  have border (i) (hi : i ∈ swaps g n x y) : ¬g i y < g i x ∧ g (i+1) y < g (i+1) x := by
    have h := (mem_filter.mp hi).2
    unfold changes at h
    exact ⟨fun e => h (iff_of_true e (a _ _ (by omega) e)),
      Classical.byContradiction fun e => h (iff_of_false (fun u => e (a _ _ (by omega) u)) e)⟩
  apply card_le_one.mpr
  intro i hi j hj
  rcases lt_trichotomy i j with u|u|u
  · exact False.elim ((border _ hj).1 (a _ _ u (border _ hi).2))
  · exact u
  exact False.elim ((border _ hi).1 (a _ _ u (border _ hj).2))

lemma no_return (g : ℕ → P → ℝ) (x y : P) (n : ℕ)
    (a : ∀ i j : ℕ, i ≤ j → g j y < g j x → g i y < g i x) :
    (swaps g n x y).card ≤ 1 := by
  have border (i) (hi : i ∈ swaps g n x y) : g i y < g i x ∧ ¬g (i+1) y < g (i+1) x := by
    have h := (mem_filter.mp hi).2
    unfold changes at h
    exact ⟨Classical.byContradiction fun e => h (iff_of_false e (fun u => e (a _ _ (by omega) u))),
      fun e => h (iff_of_true (a _ _ (by omega) e) e)⟩
  apply card_le_one.mpr
  intro i hi j hj
  rcases lt_trichotomy i j with u|u|u
  · exact False.elim ((border _ hi).2 (a _ _ u (border _ hj).1))
  · exact u
  exact False.elim ((border _ hj).2 (a _ _ u (border _ hi).1))

lemma ordered_cost (b : P → β) (F : P → P → α) (T : Finset Triple)
    (inj : Set.InjOn b ↑B) (all : oneChange B E b F)
    (Y : ℕ → P) (mem : ∀ i, Y i ∈ B) (inc : Monotone (b ∘ Y))
    (hx : x ∈ E) (hy : y ∈ E) (n : ℕ) :
    (swaps (fun i => level T E F (Y i)) n x y).card ≤ 1 := by
  by_cases e : x = y
  · subst y
    apply one_jump
    exact fun _ _ _ a => (lt_irrefl _ a).elim
  rcases all x hx y hy e with a|a
  · apply no_return
    intro i j ij h
    rcases (inc ij).eq_or_lt with q|q
    · rwa [inj (mem i) (mem j) q]
    have p : F (Y i) y < F (Y i) x := by
      by_contra! contra
      exact h.not_ge (level_strict T hx (a _ (mem i) _ (mem j) q contra)).le
    exact level_strict T hy p
  apply one_jump
  intro i j ij h
  rcases (inc ij).eq_or_lt with q|q
  · rwa [←inj (mem i) (mem j) q]
  exact level_strict T hy (a _ (mem i) _ (mem j) q
    (le_of_not_gt fun g => h.not_ge (level_strict T hx g).le))

theorem refine_orders (h : Pairs E B T) (small : E.card ≤ n) (size : B.card ≤ n)
    (ne : B.Nonempty) (inj : Set.InjOn b ↑B) (all : oneChange B E b F)
    (tie : ∀ t ∈ T, F t.2.1 t.1 = F t.2.1 t.2.2) :
    ∃ a : P → ℕ, ∃ g : ℕ → P → ℝ, Displays E B T n 2 a g ∧
      ∀ x ∈ E, ∀ y ∈ E, (swaps g (2*n) x y).card ≤ 1 := by
  obtain ⟨Y,mem,inc,here⟩ := sorted_list ne inj
  let g (i) := level T E F (Y i)
  have bound (x) (hx : x ∈ E) (y) (hy : y ∈ E) : (swaps g (2*n) x y).card ≤ 1 :=
    ordered_cost b F T inj all Y mem inc hx hy (2*n)
  refine ⟨rank B b,g,⟨small,fun i hi j hj eq => inj hi hj (rank_eq hi hj eq),
    fun _ hp => (index_lt hp _).trans_le size,fun i => level_cap h F (Y i),?_,?_⟩,bound⟩
  · apply le_trans (sum_le_sum (s:=E) (fun x hx => sum_le_sum (s:=E) (bound x hx)))
    simp only [sum_const,smul_eq_mul,mul_one]
    exact (Nat.mul_le_mul small small).trans (by rw [sq];omega)
  intro t ht
  obtain ⟨l,p,r⟩ := h.mem _ ht
  refine ⟨l,p,r,?_⟩
  unfold g level
  rw [here _ p]
  have e : code T F t.2.1 t.1 = code T F t.2.1 t.2.2 := by
    unfold code
    rw [tie _ ht,pair_match h ht]
  simp only [rank,e]

/-- Every ordered comparison can change at most once in the refined
orders. The two assigned endpoints coincide in value at the pivot time. -/
theorem crossing_capture (d C : ℕ) (dp : 0 < d) (cp : 0 < C) :
    ∃ M N : ℕ, 0 < M ∧ ∀ {A B E : Finset P} {T : Finset Triple}
      {b : P → β} {F : P → P → α},
    N ≤ A.card → Green69.AtMostOnLine d A → triples A T → A.card^2 ≤ C*T.card →
    Pairs E B T → E ⊆ A → B ⊆ A → Set.InjOn b ↑B → oneChange B E b F →
    (∀ t ∈ T, F t.2.1 t.1 = F t.2.1 t.2.2) → richCopy T A.card M := by
  obtain ⟨M,N,mp,applyOrder⟩ := order_capture d C 2 dp cp
  refine ⟨M,N+1,mp,?_⟩
  intro A B E T b F big cap ot num h s u inj hc tie
  have ne : B.Nonempty := by
    have pos : 0 < A.card := by omega
    obtain ⟨t,ht⟩ := card_pos.mp
      (Nat.pos_of_mul_pos_left ((sq_pos_of_pos pos).trans_le num))
    exact ⟨_,(h.mem _ ht).2.1⟩
  obtain ⟨_,_,hd,_⟩ := refine_orders h (card_le_card s) (card_le_card u) ne inj hc tie
  exact applyOrder (by omega) cap ot num hd

/-- Auxiliary points have distinct coordinates. A record with pivot p
is a chord of direction determined by b p, unique among the pivots. -/
theorem affine_change {a c b : P → ℝ} (inj : Set.InjOn (fun i => (a i,c i)) ↑E) :
    oneChange B E b (fun p i => a i + b p*c i) := by
  intro x hx y hy ne
  have aux (i j : P) (h : c i < c j ∨ c i = c j ∧ a i < a j) :
      rises B b (fun p i => a i + b p*c i) i j := by
    intro p _ q _ pq h₀
    rcases h with t|⟨t,r⟩
    · linarith only [h₀,mul_pos (sub_pos.mpr pq) (sub_pos.mpr t)]
    change a i+b q*c i < a j+b q*c j
    rw [t]
    linarith only [r]
  rcases lt_trichotomy (c x) (c y) with i|i|i
  · exact Or.inl (aux _ _ (.inl i))
  · rcases lt_trichotomy (a x) (a y) with t|t|t
    · exact Or.inl (aux _ _ (.inr ⟨i,t⟩))
    · exact False.elim (ne (inj hx hy (Prod.ext t i)))
    exact Or.inr (aux _ _ (.inr ⟨i.symm,t⟩))
  exact Or.inr (aux _ _ (.inl i))

theorem direction_capture (d C : ℕ) (dp : 0 < d) (cp : 0 < C) :
    ∃ M N : ℕ, 0 < M ∧ ∀ {A B E : Finset P} {T : Finset Triple}
      {a c b : P → ℝ},
    N ≤ A.card → Green69.AtMostOnLine d A → triples A T → A.card^2 ≤ C*T.card →
    Pairs E B T → E ⊆ A → B ⊆ A → Set.InjOn b ↑B →
    Set.InjOn (fun i => (a i,c i)) ↑E →
    (∀ t ∈ T, a t.1 + b t.2.1*c t.1 = a t.2.2 + b t.2.1*c t.2.2) →
    richCopy T A.card M := by
  obtain ⟨M,N,mp,get⟩ := crossing_capture (α:=ℝ) (β:=ℝ) d C dp cp
  refine ⟨M,N,mp,?_⟩
  intro A B E T a c b big cap ot num h s u inj ic tie
  exact get big cap ot num h s u inj (affine_change (b:=b) ic) tie

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Separate a finite set by one linear functional. -/
lemma project (S : Finset V) : ∃ f : Module.Dual ℝ V, Set.InjOn f ↑S := by
  let I := {p : ↥S × ↥S // p.1.val ≠ p.2.val}
  let v (i : I) := i.val.1.val - i.val.2.val
  have ne (i : I) : v i ≠ 0 := sub_ne_zero.mpr i.property
  obtain ⟨f,h⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℝ) v ne
  refine ⟨f,?_⟩
  intro x hx y hy e
  by_contra n
  exact h ⟨(⟨x,hx⟩,⟨y,hy⟩),n⟩ (by change f (x-y) = 0; rw [map_sub,e,sub_self])

/-- Directions of chords may be specified in any real vector space.
The auxiliary endpoints can be arbitrarily concentrated on lines. -/
theorem vector_capture (d C : ℕ) (dp : 0 < d) (cp : 0 < C) :
    ∃ M N : ℕ, 0 < M ∧ ∀ {A B E : Finset P} {T : Finset Triple}
      {a w : P → V},
    N ≤ A.card → Green69.AtMostOnLine d A → triples A T → A.card^2 ≤ C*T.card →
    Pairs E B T → E ⊆ A → B ⊆ A → Set.InjOn a ↑E →
    (∀ p ∈ B, w p ≠ 0) →
    (∀ p ∈ B, ∀ q ∈ B, ∀ c : ℝ, w p = c • w q → p = q) →
    (∀ t ∈ T, ∃ c : ℝ, a t.1 - a t.2.2 = c • w t.2.1) →
    richCopy T A.card M := by
  obtain ⟨M,N,mp,get⟩ := direction_capture d C dp cp
  refine ⟨M,N,mp,?_⟩
  intro A B E T a w big cap ot num h s u ia nw iw chord
  let S := insert 0 (E.image a ∪ B.image w)
  obtain ⟨g,hg⟩ := project S
  have nz (p) (hp : p ∈ B) : g (w p) ≠ 0 := by
    intro e
    exact nw p hp (hg (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hp)))
      (mem_insert_self ..) (e.trans (map_zero g).symm))
  let v (p) := (g (w p))⁻¹ • w p
  obtain ⟨f,hf⟩ := project (B.image v)
  let b (p) := -f (v p)
  apply get (b:=b) (a:=fun x => f (a x)) (c:=fun x => g (a x)) big cap ot num h s u
  · intro p hp q hq e
    have d := hf (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (neg_injective e)
    apply iw p hp q hq (g (w p)*(g (w q))⁻¹)
    rw [mul_smul,show (g (w q))⁻¹ • w q = v q from rfl,←d]
    exact (smul_inv_smul₀ (nz p hp) _).symm
  · intro x hx y hy e
    exact ia hx hy (hg (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx)))
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hy))) (congrArg Prod.snd e))
  intro t ht
  obtain ⟨c,e⟩ := chord t ht
  have pair : f (a t.1-a t.2.2) + b t.2.1 * g (a t.1-a t.2.2) = 0 := by
    have nz' := nz _ (h.mem _ ht).2.1
    simp only [e,b,v,map_smul,smul_eq_mul]
    field_simp
    ring
  rw [map_sub,map_sub] at pair
  linarith only [pair]

/-- Projective formulation. In representatives X, the middle role lies
in one hyperplane and the other two roles avoid it. -/
theorem hyperplane_capture (d C : ℕ) (dp : 0 < d) (cp : 0 < C) :
    ∃ M N : ℕ, 0 < M ∧ ∀ {A B E : Finset P} {T : Finset Triple}
      {X : P → V} {u : Module.Dual ℝ V},
    N ≤ A.card → Green69.AtMostOnLine d A → triples A T → A.card^2 ≤ C*T.card →
    Pairs E B T → E ⊆ A → B ⊆ A →
    (∀ p ∈ B, X p ≠ 0) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ c : ℝ, X p = c • X q → p = q) →
    (∀ p ∈ B, u (X p) = 0) → (∀ p ∈ E, u (X p) ≠ 0) →
    (∀ t ∈ T, ∃ c e : ℝ, X t.1 = c • X t.2.1 + e • X t.2.2) →
    richCopy T A.card M := by
  obtain ⟨M,N,mp,get⟩ := vector_capture (V:=V) d C dp cp
  refine ⟨M,N,mp,?_⟩
  intro A B E T X u big cap ot num h s v nz inj hz hn equation
  let f (i) := (u (X i))⁻¹ • X i
  apply get (a:=f) (w:=X) big cap ot num h s v _ nz
    (fun p hp q hq => inj p (v hp) q (v hq))
  · intro t ht
    obtain ⟨c,e,eq⟩ := equation t ht
    have w := h.mem _ ht
    have a := hn _ w.1
    have b := hn _ w.2.2
    have id : u (X t.1) = e * u (X t.2.2) := by
      exact (congrArg u eq).trans (by rw [map_add,map_smul,hz _ w.2.1,smul_zero,
        zero_add,map_smul,smul_eq_mul])
    refine ⟨(u (X t.1))⁻¹*c,?_⟩
    have val : (u (X t.1))⁻¹*e = (u (X t.2.2))⁻¹ := by
      field_simp
      linarith only [id]
    apply sub_eq_iff_eq_add.mpr
    unfold f
    rw [eq,smul_add,←mul_smul,←mul_smul,←eq,val]
  intro p hp q hq e
  apply inj p (s hp) q (s hq) (u (X p)*(u (X q))⁻¹)
  rw [mul_smul,show (u (X q))⁻¹ • X q = f q from rfl,← e]
  exact (smul_inv_smul₀ (hn p hp) _).symm
end

end GreenCrossing
end
