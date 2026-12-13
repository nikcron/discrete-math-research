import OrderChanges

/-! # Measuring a pivot path against lines through active endpoints

Order the pivots of a dense table along any path. Sum weak crossings of
this path by all lines through pairs of active endpoints. If this costs
O(n^2) in total, one true cubic carries a positive fraction of the full
selected triples. The proof chooses a reference endpoint to order rays
projectively and charges each comparison change to three possible joining
lines. See GreenOrders.path_capture. A special case in fan_capture allows
angular order, including bounded errors in index, from every endpoint.
-/

/- # Ordering directions from a moving point with a fixed reference -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}

def axis (h p : P) : P := if h=p then (1,0) else h-p

def quarter (v : P) : P := (v.2,-v.1)

def power (v : P) := v.1^2+v.2^2

lemma power_pos (g : v ≠ 0) : 0 < power v := by
  by_cases a : v.1=0
  · have b : v.2≠0 := fun h => g (Prod.ext a h)
    unfold power
    positivity
  unfold power
  positivity

lemma axis_ne (h p : P) : axis h p ≠ 0 := by
  unfold axis
  split
  · simp
  exact sub_ne_zero.mpr (by assumption)

lemma normal_ne (g : v ≠ 0) (c : ℝ) : quarter v-c • v ≠ 0 := by
  intro l
  have e := congrArg (wedge v) l
  simp only [quarter,wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero] at e
  have z := power_pos g
  unfold power at z
  linarith only [e,z]

/-- A projective slope with the direction to the reference mark
as pole. At the pole the quotient has value zero. -/
def view (h p x : P) := wedge (x-p) (quarter (axis h p))/wedge (x-p) (axis h p)

lemma view_levels (cap : Green69.AtMostOnLine k A) (s : E ⊆ A) (h p : P) (c : ℝ) :
    (part E (view h p) c).card ≤ 2*k := by
  let v := axis h p
  let u := quarter v-c • v
  have z : part E (view h p) c ⊆ parallel A p v ∪ parallel A p u := by
    intro x h
    obtain ⟨a,b⟩ := mem_filter.mp h
    by_cases q : wedge (x-p) v=0
    · exact mem_union_left _ (mem_filter.mpr ⟨s a,by rw [wedge_swap,q,neg_zero]⟩)
    have t : wedge (x-p) (quarter v)=c*wedge (x-p) v := (div_eq_iff q).mp b
    apply mem_union_right
    refine mem_filter.mpr ⟨s a,?_⟩
    simp only [u,wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at t ⊢
    linear_combination -t
  have g : v≠0 := axis_ne _ _
  rw [two_mul]
  exact ((card_le_card z).trans (card_union_le ..)).trans
    (Nat.add_le_add (parallel_small (capped_of_green cap) p g)
      (parallel_small (capped_of_green cap) p (normal_ne g c)))

lemma view_tie (h : P) (e : z ∈ line[ℝ,x,y]) (l : y≠z) : view h y x=view h y z := by
  obtain ⟨s,rfl⟩ := of_line e
  have n : s≠0 := by
    intro q
    apply l
    simp [GreenBlocks.ray,q]
  have p : GreenBlocks.ray y x s-y=s • (x-y) := by simp [GreenBlocks.ray]
  rw [view,view,p,wedge_smul,wedge_smul,mul_div_mul_left _ _ n]

def orient (x z p : P) := wedge (x-p) (z-p)

lemma view_diff (a : orient x h p ≠ 0) (b : orient z h p ≠ 0) :
    view h p x-view h p z =
      power (axis h p)*orient x z p/(orient x h p*orient z h p) := by
  have d : h≠p := by
    intro e
    apply a
    simp [orient,e,wedge]
  unfold view axis
  rw [if_neg d]
  unfold orient at *
  rw [div_sub_div _ _ a b]
  congr 1
  simp only [power,quarter,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

end GreenOrders
end

/- # Only the joining lines of participating endpoints enter the crossing budget -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}

def sights (Y : ℕ → P) (h : P) (i : ℕ) := view h (Y i)

/-- A weak crossing also counts touching an endpoint. Repeated positions
require no charge. Include the diagonal for a uniform statement. -/
def knocks (Y : ℕ → P) (i : ℕ) (x z : P) :=
  Y i ≠ Y (i+1) ∧ orient x z (Y i)*orient x z (Y (i+1)) ≤ 0

def cuts (Y : ℕ → P) (n : ℕ) (x z : P) := (range n).filter fun i => knocks Y i x z

def load (E : Finset P) (Y : ℕ → P) (n : ℕ) :=
  ∑ z ∈ E, ∑ x ∈ E, (cuts Y n x z).card

lemma no_cut (a : 0<orient x z p*orient x z u)
    (b : 0<orient x h p*orient x h u) (c : 0<orient z h p*orient z h u) :
    (view h p z < view h p x ↔ view h u z < view h u x) := by
  have g : 0 < (view h p x-view h p z)*(view h u x-view h u z) := by
    rw [view_diff (left_ne_zero_of_mul b.ne') (left_ne_zero_of_mul c.ne'),
      view_diff (right_ne_zero_of_mul b.ne') (right_ne_zero_of_mul c.ne'),div_mul_div_comm,
      mul_mul_mul_comm (power (axis h p)),mul_mul_mul_comm (orient x h p)]
    exact div_pos (mul_pos (mul_pos (power_pos (axis_ne _ _)) (power_pos (axis_ne _ _))) a)
      (mul_pos b c)
  rcases mul_pos_iff.mp g with ⟨s,t⟩|⟨s,t⟩
  · exact iff_of_true (sub_pos.mp s) (sub_pos.mp t)
  exact iff_of_false (sub_neg.mp s).not_gt (sub_neg.mp t).not_gt

lemma swap_cost (Y : ℕ → P) (h x z : P) (n : ℕ) :
    (swaps (sights Y h) n x z).card ≤
    (cuts Y n x z).card + ((cuts Y n x h).card+(cuts Y n z h).card) := by
  have a : swaps (sights Y h) n x z ⊆ cuts Y n x z ∪ (cuts Y n x h ∪ cuts Y n z h) := by
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    have d : Y i ≠ Y (i+1) := by
      intro q
      apply e
      simp only [sights,q]
    by_contra b
    simp only [mem_union,not_or] at b
    have pos {p q : P} (t : i ∉ cuts Y n p q) : 0<orient p q (Y i)*orient p q (Y (i+1)) :=
      lt_of_not_ge (fun w => t (mem_filter.mpr ⟨m,d,w⟩))
    exact e (no_cut (pos b.1) (pos b.2.1) (pos b.2.2))
  exact ((card_le_card a).trans (card_union_le ..)).trans (Nat.add_le_add_left (card_union_le ..) _)

lemma choose_ref (E : Finset P) (Y : ℕ → P) (n : ℕ) :
    ∃ h : P, E.card*(∑ x ∈ E, (cuts Y n x h).card) ≤ load E Y n := by
  by_cases a : E.Nonempty
  · obtain ⟨h,_,c⟩ := E.exists_min_image (fun z => ∑ x ∈ E, (cuts Y n x z).card) a
    refine ⟨h,?_⟩
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum c
  exact ⟨0,by rw [not_nonempty_iff_eq_empty.mp a,card_empty,zero_mul];exact Nat.zero_le _⟩

lemma swap_total (E : Finset P) (Y : ℕ → P) (n : ℕ) :
    ∃ h : P, mass E (sights Y h) n ≤ 3*load E Y n := by
  obtain ⟨h,l⟩ := choose_ref E Y n
  refine ⟨h,?_⟩
  apply (sum_le_sum (s:=E) (fun x _ => sum_le_sum (s:=E) (fun z _ => swap_cost Y h x z n))).trans
  have w : (∑ x ∈ E, ∑ z ∈ E, (cuts Y n x z).card) = load E Y n := sum_comm
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,w]
  omega

end GreenOrders
end

/- # A low average number of line crossings by the pivot path -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}

/-- Visiting the pivots with a low total number of cuts by the
joining lines of active endpoints. The path may include other points. -/
def path (E : Finset P) (T : Finset Triple) (Y : ℕ → P) (n : ℕ) :=
  ∀ t ∈ T, t.1 ∈ E ∧ t.2.1 ∈ (range n).image Y ∧ t.2.2 ∈ E

def visit (Y : ℕ → P) (n : ℕ) (p : P) :=
  if g : ∃ i ∈ range n, Y i=p then g.choose else 0

lemma visit_spec (t : p ∈ (range n).image Y) : visit Y n p < n ∧ Y (visit Y n p)=p := by
  have g : ∃ i ∈ range n, Y i=p := mem_image.mp t
  rw [visit,dif_pos g]
  exact ⟨mem_range.mp g.choose_spec.1,g.choose_spec.2⟩

lemma visit_inj (Y : ℕ → P) (n : ℕ) :
    Set.InjOn (visit Y n) (↑((range n).image Y) : Set P) := by
  intro p t q s l
  exact (visit_spec t).2.symm.trans ((congrArg Y l).trans (visit_spec s).2)

lemma path.displays (c : path E T Y A.card) (e : E ⊆ A)
    (cap : Green69.AtMostOnLine k A) (t : triples A T) (b : load E Y (2*A.card) ≤ J*A.card^2) :
    ∃ h : P, Displays E ((range A.card).image Y) T A.card (2*k+3*J) (visit Y A.card) (sights Y h) := by
  obtain ⟨h,f⟩ := swap_total E Y (2*A.card)
  refine ⟨h,card_le_card e,visit_inj ..,fun _ l => (visit_spec l).1,?_,?_,?_⟩
  · intro i z
    exact (view_levels cap e h (Y i) z).trans (Nat.le_add_right ..)
  · apply (f.trans (Nat.mul_le_mul_left 3 b)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  intro w r
  obtain ⟨x,p,z⟩ := c w r
  obtain ⟨_,_,_,_,_,l,u⟩ := t w r
  refine ⟨x,p,z,?_⟩
  unfold sights
  rw [(visit_spec p).2]
  exact view_tie h u l

/-- Only the average number of weak crossings of the pivot tour by
lines through pairs of active endpoints is required to be bounded. -/
theorem path_capture (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A E : Finset P} {T : Finset Triple} {Y : ℕ → P},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      E ⊆ A → path E T Y A.card → load E Y (2*A.card) ≤ J*A.card^2 →
      richCopy T A.card K := by
  obtain ⟨K,N,z,u⟩ := order_capture k C (2*k+3*J) kp cp
  refine ⟨K,N,z,?_⟩
  intro A E T Y big cap t den e p l
  obtain ⟨h,d⟩ := p.displays e cap t l
  exact u big cap t den d

end GreenOrders
end

/- # Two separated segments cannot both cross the same line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}
variable {q : P}

def mix (p q : P) (t : ℝ) : P := ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

lemma mix_last (x z p q : P) (t : ℝ) :
    orient x z (mix p q t)=(1-t)*orient x z p+t*orient x z q := by
  simp only [orient,mix,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma mix_mid (x z p q : P) (t : ℝ) :
    orient x (mix p q t) z=(1-t)*orient x p z+t*orient x q z := by
  simp only [orient,mix,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma mix_zero (g : orient x z p*orient x z q ≤ 0) :
    ∃ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ orient x z (mix p q t)=0 := by
  let f (t : ℝ) := (1-t)*orient x z p+t*orient x z q
  have a : Continuous f := by unfold f;fun_prop
  have b : (0:ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rcases mul_nonpos_iff.mp g with h|h
    · exact Set.mem_uIcc.mpr (Or.inr (by simpa [f] using h.symm))
    exact Set.mem_uIcc.mpr (Or.inl (by simpa [f] using h))
  obtain ⟨t,c,d⟩ := intermediate_value_uIcc (a.continuousOn : ContinuousOn f (Set.uIcc 0 1)) b
  exact ⟨t,by simpa using c,(mix_last ..).trans d⟩

lemma mix_pos {a b s t : ℝ} (p : 0<s*a) (q : 0<s*b) (u : t ∈ Set.Icc (0:ℝ) 1) :
    0<s*((1-t)*a+t*b) := by
  rw [show s*((1-t)*a+t*b)=(1-t)*(s*a)+t*(s*b) by ring]
  rcases u.1.eq_or_lt with h|h
  · rw [← h]
    simpa using p
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u.2) p.le) (mul_pos h q)

lemma lie_together (l : x≠z) (a : orient x z p=0) (b : orient x z q=0) :
    orient x p q=0 := by
  obtain ⟨t,rfl⟩ := det_line l a
  obtain ⟨s,rfl⟩ := det_line l b
  simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma cut_contra {s : ℝ} (l : x≠z)
    (a : orient x z p*orient x z q ≤ 0) (b : orient x z u*orient x z v ≤ 0)
    (e : 0<s*orient x p u) (f : 0<s*orient x p v)
    (g : 0<s*orient x q u) (h : 0<s*orient x q v) : False := by
  obtain ⟨t,m,c⟩ := mix_zero a
  obtain ⟨r,n,d⟩ := mix_zero b
  have y : 0<s*orient x (mix p q t) (mix u v r) := by
    rw [mix_mid,mix_last,mix_last]
    exact mix_pos (mix_pos e f n) (mix_pos g h n) m
  rw [lie_together l c d,mul_zero] at y
  exact lt_irrefl _ y

end GreenOrders
end

/- # Angular orders with bounded errors in index -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d q i j : ℕ} {L : Latin}
    {T U : Finset Triple} {f a : P → ℕ} {x y z : P} {t : Triple}
variable {r : ℕ → P → ℕ} {l : ℕ}
variable {F : ℕ → P → ℝ} {Y : ℕ → P} {h p u v w : P}

/-- As seen from each endpoint, distant pivots are in angular order.
The orientation of the order can depend on that endpoint. -/
def fanOrder (Y : ℕ → P) (x : P) (l J : ℕ) :=
  ∃ s : ℝ, ∀ i j : ℕ, i+J<j → j<l → 0<s*orient x (Y i) (Y j)

def stops (Y : ℕ → P) (l : ℕ) := ∀ i, l ≤ i+1 → Y i=Y (i+1)

lemma fanOrder.width (b : fanOrder Y x l J) (e : stops Y l) (d : x≠z)
    (u : i ∈ cuts Y n x z) (v : j ∈ cuts Y n x z) : j ≤ i+1+J := by
  obtain ⟨s,w⟩ := b
  obtain ⟨_,p,q⟩ := mem_filter.mp u
  obtain ⟨_,f,g⟩ := mem_filter.mp v
  have t : j+1<l := lt_of_not_ge (fun h => f (e j h))
  by_contra! a
  exact cut_contra d q g (w i j (by omega) (by omega)) (w i (j+1) (by omega) t)
    (w (i+1) j a (by omega)) (w (i+1) (j+1) (by omega) t)

lemma fanOrder.few (b : fanOrder Y x l J) (e : stops Y l) (d : x≠z) (n : ℕ) :
    (cuts Y n x z).card ≤ J+2 := by
  by_cases ne : (cuts Y n x z).Nonempty
  · obtain ⟨i,p,r⟩ := (cuts Y n x z).exists_min_image id ne
    have q : cuts Y n x z ⊆ Icc i (i+1+J) := fun j v =>
      mem_Icc.mpr ⟨r j v,b.width e d p v⟩
    apply (card_le_card q).trans
    rw [Nat.card_Icc]
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

lemma fan_cost (a : E.card ≤ n) (e : stops Y l) (b : ∀ x ∈ E, fanOrder Y x l J) :
    load E Y (2*n) ≤ (J+4)*n^2 := by
  have r (x) (u : x ∈ E) : (∑ z ∈ E, (cuts Y (2*n) x z).card) ≤ (J+4)*n := by
    have t : (cuts Y (2*n) x x).card ≤ 2*n := (card_filter_le ..).trans_eq (card_range _)
    have h : (∑ z ∈ E.erase x, (cuts Y (2*n) x z).card) ≤ n*(J+2) :=
      (sum_le_card_nsmul _ _ _ (fun z hz => (b x u).few e (ne_of_mem_erase hz).symm _)).trans
        (Nat.mul_le_mul_right _ ((card_erase_le ..).trans a))
    rw [← add_sum_erase E _ u]
    linarith only [t,h]
  rw [load,sum_comm]
  exact (sum_le_card_nsmul _ _ _ r).trans ((Nat.mul_le_mul_right _ a).trans_eq (by ring))

theorem fan_capture (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A E : Finset P} {T : Finset Triple} {Y : ℕ → P} {l : ℕ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      E ⊆ A → path E T Y A.card → stops Y l → (∀ x ∈ E, fanOrder Y x l J) →
      richCopy T A.card K := by
  obtain ⟨K,N,z,u⟩ := path_capture k C (J+4) kp cp
  exact ⟨K,N,z,fun h cap t den e p l b => u h cap t den e p (fan_cost (card_le_card e) l b)⟩

end GreenOrders
end
