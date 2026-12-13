import EvaluationRanks

/-! # An algebraic criterion for a cubic in a prescribed family of records

Use two sequences of spaces of functions, one on the second marks
and one on the last. Assume products go up one level, the ranks have
bounded doubling, and the rank of the mixed tests on every subset
of each row is comparable to the single-coordinate ranks. Then a
positive proportion of the selected triples are on one common
irreducible cubic. See GreenEval.Model and model_capture.

The proof uses normalized vectors on disjoint sample layers.
Triangular interpolation charges different layers to a single
rank at the larger of the two scales.
-/

/- # A finite list of features realizing every subset rank -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

open GreenBalance
open scoped Matrix

lemma features (V : Submodule ℝ (I → ℝ)) (S : Finset I) :
    let ι := ↥(S.powerset.filter (free V)) × ↥S
    ∃ (X : I → ι → ℝ),
      (∀ w : ι → ℝ, (fun i => (X i) ⬝ᵥ w) ∈ V) ∧
      ∀ B ⊆ S, cost V B ≤ vRank X B := by
  let L := S.powerset.filter (free V)
  let ι := ↥L × ↥S
  have pick (i : ι) := (mem_filter.mp i.1.property).2
    (fun x => if x=i.2.val then 1 else 0)
  choose Y u y using pick
  let X (a : I) (i : ι) := Y i a
  refine ⟨X,?_,?_⟩
  · intro w
    have e : (fun i => X i ⬝ᵥ w)=∑ j, w j • Y j := by
      ext a
      simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,mul_comm]
      rfl
    rw [e]
    exact V.sum_mem fun i _ => V.smul_mem _ (u _)
  intro B b
  obtain ⟨T,t,z,c⟩ := exists_basis V B
  have j : T ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (t.trans b),z⟩
  have ind : LinearIndepOn ℝ X (↑T : Set I) := by
    apply Fintype.linearIndependent_iff.mpr
    intro q g i
    let a : ι := (⟨T,j⟩,⟨i.val,b (t i.property)⟩)
    have va (k : ↥T) : X k.val a=if k=i then 1 else 0 := by
      simp only [X,y a _ k.property,a,Subtype.val_inj]
    have w := congrFun g a
    simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,va,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,if_true,Pi.zero_apply] using w
  apply (c.card t).trans
  rw [← vRank_eq ind]
  exact Submodule.finrank_mono (Submodule.span_mono
    (Set.image_mono (show (↑T : Set I) ⊆ ↑B from t)))

end GreenEval
end

/- # Building a normalized kernel separately at every degree -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web GreenFrames
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}
variable {L : ℕ → Submodule ℝ (I → ℝ)}
variable {M N : Finset P} {U' : Submodule ℝ (P → ℝ)}
    {E : ℕ → Submodule ℝ (P → ℝ)} {p q : P → P → ℝ} {a' b' : P}

structure Fits (U' : Submodule ℝ (P → ℝ)) (M : Finset P) (m : ℕ)
    (p : P → P → ℝ) (r : P → ℝ) : Prop where
  frame : IsFrame M m p
  pos : ∀ a ∈ M, 0 < r a
  form : ∀ a, ∃ f ∈ U', ∀ b, p a b=r b*f b

lemma fit (mp : 0 < m) (t : ∀ B ⊆ M, B.card ≤ m*cost U' B) :
    ∃ p r, Fits U' M m p r := by
  obtain ⟨X,l,b⟩ := features U' M
  have v : GreenBalance.spread X M m := fun B s => (t _ s).trans (Nat.mul_le_mul_left _ (b _ s))
  obtain ⟨p,r,z,y,g⟩ := GreenBalance.frame mp v
  refine ⟨p,r,z,y,?_⟩
  intro a
  obtain ⟨w,h⟩ := g a
  exact ⟨_,l w,h⟩

lemma fit_all (E : ℕ → Submodule ℝ (P → ℝ)) (M : Finset P) (mp : 0 < m) :
    ∃ (p : ℕ → P → P → ℝ) (r : ℕ → P → ℝ), ∀ i, Fits (E i) (layer E m M i) m (p i) (r i) := by
  have v (i) := fit mp (show ∀ B ⊆ layer E m M i, B.card ≤ m*cost (E i) B from
    fun _ s => (chosen E m M i).thin s)
  choose p r h using v
  exact ⟨p,r,h⟩

end GreenEval
end

/- # Putting the layers into mutually orthogonal spaces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web GreenFrames
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}
variable {L : ℕ → Submodule ℝ (I → ℝ)}
variable {M N : Finset P} {U' : Submodule ℝ (P → ℝ)}
    {E : ℕ → Submodule ℝ (P → ℝ)} {p q : P → P → ℝ} {a' b' : P}

def join (E : ℕ → Submodule ℝ (P → ℝ)) (m : ℕ) (M : Finset P)
    (p : ℕ → P → P → ℝ) (a b : P) :=
  if index E m M a=index E m M b then p (index E m M a) a b else 0

def aligned (E : ℕ → Submodule ℝ (P → ℝ)) (m : ℕ) (M : Finset P) (p : P → P → ℝ) :=
  ∃ r : P → ℝ, (∀ a ∈ M, 0 < r a) ∧
    ∀ a i, ∃ f ∈ E i, ∀ b ∈ layer E m M i, p a b=r b*f b

variable {c : ℕ → P → P → ℝ} {r : ℕ → P → ℝ}

lemma join_aligned (F : Filtered E M) (mp : 1 < m)
    (h : ∀ i, Fits (E i) (layer E m M i) m (c i) (r i)) :
    aligned E m M (join E m M c) := by
  refine ⟨fun a => r (index E m M a) a,fun _ u => (h _).pos _ (belongs F mp u),?_⟩
  intro a i
  by_cases z : index E m M a=i
  · obtain ⟨g,b,f⟩ := (h i).form a
    refine ⟨g,b,?_⟩
    intro w u
    simp only [join,index_eq u,z,if_true,f w]
  exact ⟨0,(E i).zero_mem,fun w u => by simp [join,index_eq u,z]⟩

lemma join_frame (F : Filtered E M) (mp : 1 < m)
    (h : ∀ i, IsFrame (layer E m M i) m (c i)) :
    IsFrame M m (join E m M c) := by
  let l := index E m M
  have v (a) (u : a ∈ M) : a ∈ layer E m M (l a) := belongs F mp u
  have j (a) (b) : join E m M c a b = if l a=l b then c (l a) a b else 0 := rfl
  constructor
  · intro a u
    rw [j,if_pos rfl]
    exact (h _).diag _ (v _ u)
  · intro a u b t
    rw [j,j]
    by_cases q : l a=l b
    · rw [← q,if_pos rfl,if_pos rfl]
      exact (h _).sym _ (v _ u) _ (q.symm ▸ v _ t)
    rw [if_neg q,if_neg (Ne.symm q)]
  · intro a u b t
    rw [j]
    split
    next q => exact (h _).le _ (v _ u) _ (q.symm ▸ v _ t)
    norm_num
  · intro a u
    have e : M.filter (fun b => l a=l b) = layer E m M (l a) := by
      ext b
      exact ⟨fun g => (mem_filter.mp g).2.symm ▸ v b (mem_filter.mp g).1,
        fun g => mem_filter.mpr ⟨layer_sub E m M _ g,(index_eq g).symm⟩⟩
    simp only [j,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,e]
    exact (h _).mass _ (v _ u)
  intro a u b t d z f g
  rw [j] at f g ⊢
  have x : l a=l b := by by_contra x;rw [if_neg x] at f;norm_num at f
  have y : l a=l d := by by_contra y;rw [if_neg y] at g;norm_num at g
  rw [if_pos x] at f
  rw [if_pos y] at g
  rw [← x,← y,if_pos rfl]
  exact (h _).meet _ (v _ u) _ (x.symm ▸ v _ t) _ (y.symm ▸ v _ z) f g

theorem make_kernel (F : Filtered E M) (mp : 1 < m) :
    ∃ p, IsFrame M m p ∧ aligned E m M p := by
  obtain ⟨c,r,h⟩ := fit_all E M (show 0 < m by omega)
  exact ⟨join E m M c,join_frame F mp (fun i => (h i).frame),join_aligned F mp h⟩

end GreenEval
end

/- # An upper bound for a matrix rank by triangular interpolation -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
variable {I J : Type} {A B S T W U : Finset I} {V F G : Submodule ℝ (I → ℝ)}
    {m d n k r j : ℕ} {a b x y : I} {f g : I → ℝ}

def rows (p : I → I → ℝ) := Submodule.span ℝ (Set.range p)

lemma matrix_cost (p : I → I → ℝ) (S : Finset I) :
    (GreenFrames.onSet S p).rank ≤ cost (rows p) S := by
  rw [Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨p i.val,Submodule.subset_span (Set.mem_range_self _),rfl⟩

def factors (V : Submodule ℝ (I → ℝ)) (r : I → ℝ) (S : Finset I) :
    Submodule ℝ (I → ℝ) where
  carrier := {f | ∃ g ∈ V, ∀ b ∈ S, g b=r b*f b}
  zero_mem' := ⟨0,V.zero_mem,by simp⟩
  add_mem' := by
    rintro f h ⟨g,u,s⟩ ⟨t,z,w⟩
    exact ⟨g+t,V.add_mem u z,fun b e => by rw [Pi.add_apply,Pi.add_apply,s b e,w b e,mul_add]⟩
  smul_mem' := by
    rintro c f ⟨g,u,s⟩
    exact ⟨c • g,V.smul_mem _ u,fun b e => by
      rw [Pi.smul_apply,Pi.smul_apply,s b e,smul_eq_mul,smul_eq_mul];ring⟩

lemma triangular {l : I → ℕ} (u : free F S)
    (h : ∀ a ∈ S, ∃ r : I → ℝ, r a ≠ 0 ∧
      F ≤ factors V r (S.filter fun i => l a ≤ l i)) :
    free V S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with z|w
    · rw [z]; exact empty_free V
    obtain ⟨a,g,b⟩ := S.exists_min_image l w
    have q : free V (S.erase a) := by
      apply ih _ (erase_ssubset g) (u.mono le_rfl (erase_subset ..))
      intro i e
      obtain ⟨r,n,m⟩ := h i (mem_of_mem_erase e)
      refine ⟨r,n,?_⟩
      intro f t
      obtain ⟨v,p,k⟩ := m t
      exact ⟨v,p,fun _ e => k _ (filter_subset_filter _ (erase_subset ..) e)⟩
    obtain ⟨r,n,c⟩ := h _ g
    obtain ⟨f,t,z⟩ := u (fun i => if i=a then 1 else 0)
    obtain ⟨v,p,k⟩ := c t
    have e (i) (d : i ∈ S) : v i=r i*(if i=a then 1 else 0) := by
      rw [k _ (mem_filter.mpr ⟨d,b i d⟩),z i d]
    have ne : v a ≠ 0 := by simpa [e _ g] using n
    have l (i) (d : i ∈ S.erase a) : v i=0 := by
      simp [e _ (mem_of_mem_erase d),(mem_erase.mp d).1]
    exact (insert_erase g) ▸ q.extend p l ne

end GreenEval
end

/- # Charging the rank of one part of a matching to the larger scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web GreenFrames
variable {I : Type} {A : Finset P} {T B W U S : Finset I}
    {E G : ℕ → Submodule ℝ (P → ℝ)} {V : Submodule ℝ (I → ℝ)}
    {x y : I → P} {r : I → ℝ} {p q : P → P → ℝ} {Z : I → I → ℝ}
    {k m i j t s d J n : ℕ}

def sliced (E G : ℕ → Submodule ℝ (P → ℝ)) (m : ℕ) (A : Finset P)
    (x y : I → P) (r : I → ℝ) (Z : I → I → ℝ) (k s : ℕ) :=
  ∀ i j a, ∃ f ∈ E i, ∃ g ∈ G j, ∀ b : I, x b ∈ layer E m A i → y b ∈ layer G m A j →
    Z a b=r b*f (x b)^k*g (y b)^s

def tests (E G : ℕ → Submodule ℝ (P → ℝ)) (x y : I → P)
    (i k s : ℕ) (V : Submodule ℝ (I → ℝ)) :=
  ∀ j ≤ i, ∀ f ∈ E i, ∀ g ∈ G j, ∀ w ∈ G j,
    (fun b => f (x b)^k*g (y b)^s*w (y b)) ∈ V

lemma layer_mem {Y : ℕ → Submodule ℝ (I → ℝ)} {a : I} (h : a ∈ layer Y m S j) :
    a ∈ rest Y m S j := (mem_sdiff.mp h).1

lemma charge (c : sliced E G m A x y r Z k s) (f : free (rows Z) B)
    (sel : ∀ a ∈ B, x a ∈ layer E m A i)
    (other : ∀ b ∈ B, ∃ j ≤ i, y b ∈ layer G m A j)
    (nz : ∀ b ∈ B, r b ≠ 0) (v : tests E G x y i k s V) :
    B.card ≤ cost V B := by
  apply ge_of_eq
  apply free.eq
  apply triangular (l:=fun b => index G m A (y b)) f
  intro a ha
  obtain ⟨j,l,e⟩ := other a ha
  obtain ⟨w,h,z,q⟩ := (chosen G m A j).separator e
  refine ⟨fun b => w (y b)/r b,div_ne_zero q (nz a ha),?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  obtain ⟨u,n,g,t,eq⟩ := c i j b
  refine ⟨_,v j l u n g t w h,?_⟩
  intro a' h'
  obtain ⟨b',j'⟩ := mem_filter.mp h'
  obtain ⟨d,_,p⟩ := other _ b'
  change index G m A (y a) ≤ index G m A (y a') at j'
  rw [index_eq e,index_eq p] at j'
  rcases j'.eq_or_lt with rfl|u'
  · rw [eq a' (sel _ b') p]
    have := nz _ b'
    field_simp
  have zero := z (y a') (nested G m A u' (layer_mem p))
  simp [zero]

end GreenEval
end

/- # Summing the pieces on one side of the comparison -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web GreenFrames
variable {I : Type} {A : Finset P} {T B W U S : Finset I}
    {E G : ℕ → Submodule ℝ (P → ℝ)} {V : Submodule ℝ (I → ℝ)}
    {x y : I → P} {r : I → ℝ} {p q : P → P → ℝ} {Z : I → I → ℝ}
    {k m i j t s d J n : ℕ}

def pays (E G : ℕ → Submodule ℝ (P → ℝ)) (T : Finset I) (x y : I → P)
    (k s J : ℕ) :=
  ∀ i : ℕ, ∀ B ⊆ T, ∃ V, tests E G x y i k s V ∧ cost V B ≤ J*cost (E i) (B.image x)

def side (T : Finset I) (E G : ℕ → Submodule ℝ (P → ℝ)) (m : ℕ)
    (A : Finset P) (x y : I → P) :=
  T.filter fun b => index G m A (y b) ≤ index E m A (x b)

lemma side_le (c : sliced E G m A x y r Z k s) (f : free (rows Z) B)
    (sel : ∀ a ∈ B, x a ∈ A) (other : ∀ a ∈ B, y a ∈ A)
    (nz : ∀ b ∈ B, r b ≠ 0) (v : pays E G T x y k s J) (b : B ⊆ T)
    (e : Filtered E A) (g : Filtered G A) (w : slow E d)
    (mp : 1 < m) (l : m ≤ A.card) :
    (side B E G m A x y).card*m ≤ J*(5*d*A.card) := by
  let L := side B E G m A x y
  let j (p) := index E m A (x p)
  let U (i) := L.filter fun p => j p=i
  have t : L ⊆ B := filter_subset ..
  have h (i) : (U i).card ≤ J*cost (E i) (layer E m A i) := by
    have q : U i ⊆ B := (filter_subset ..).trans t
    obtain ⟨V,u,a⟩ := v i _ (q.trans b)
    have mem (p) (hp : p ∈ U i) : x p ∈ layer E m A i := by
      have z : j p=i := (mem_filter.mp hp).2
      rw [← z]
      exact belongs e mp (sel p (q hp))
    have l (p) (hp : p ∈ U i) : ∃ t ≤ i, y p ∈ layer G m A t := by
      obtain ⟨a,z⟩ := mem_filter.mp hp
      exact ⟨_,(mem_filter.mp a).2.trans_eq z,belongs g mp (other _ (t a))⟩
    exact (charge c (f.mono le_rfl q) mem l (fun _ z => nz _ (q z)) u).trans
      (a.trans (Nat.mul_le_mul_left _ (cost_mono le_rfl (image_subset_iff.mpr mem))))
  have maps (p) (hp : p ∈ L) : j p ∈ range (steps A) := mem_range.mpr
    (index_lt e mp (sel _ (t hp)))
  rw [card_eq_sum_card_fiberwise maps]
  apply (Nat.mul_le_mul_right _ (sum_le_sum (s:=range (steps A)) (fun i _ => h i))).trans
  rw [← mul_sum,mul_assoc]
  exact Nat.mul_le_mul_left _ (total e w mp l _)

end GreenEval
end

/- # A rank bound on the matrix of products -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web GreenFrames
variable {I : Type} {A : Finset P} {T B W U S : Finset I}
    {E G : ℕ → Submodule ℝ (P → ℝ)} {V : Submodule ℝ (I → ℝ)}
    {x y : I → P} {r : I → ℝ} {p q : P → P → ℝ} {Z : I → I → ℝ}
    {k m i j t s d J n : ℕ}

lemma full_rank (e : Filtered E A) (g : Filtered G A) (u : slow E d) (w : slow G d)
    (mp : 1 < m) (l : m ≤ A.card)
    (a : ∀ i ∈ T, x i ∈ A) (b : ∀ i ∈ T, y i ∈ A)
    (p : pays E G T x y k s J) (q : pays G E T y x s k J)
    (c : sliced E G m A x y r Z k s) (h : sliced G E m A y x r Z s k)
    (z : ∀ i ∈ T, r i ≠ 0) :
    (onSet T Z).rank*m ≤ (10*J*d)*A.card := by
  obtain ⟨B,hb,f,v⟩ := exists_basis (rows Z) T
  have t := side_le c f (fun _ x => a _ (hb x)) (fun _ x => b _ (hb x))
    (fun _ x => z _ (hb x)) p hb e g u mp l
  have r := side_le h f (fun _ x => b _ (hb x)) (fun _ x => a _ (hb x))
    (fun _ x => z _ (hb x)) q hb g e w mp l
  have s : B ⊆ side B E G m A x y ∪ side B G E m A y x := by
    intro i hi
    simp only [side,mem_union,mem_filter,hi,true_and]
    exact le_total ..
  have j := ((matrix_cost Z T).trans (v.card hb)).trans
    ((card_le_card s).trans (card_union_le ..))
  linarith only [t,r,Nat.mul_le_mul_right m j]

lemma realize {s k : ℕ} (a : aligned E m A p) (b : aligned G m A q)
    (x y : I → P) :
    let Z := fun i j => p (x i) (x j)^k * q (y i) (y j)^s
    ∃ r : I → ℝ, (∀ i, x i ∈ A → y i ∈ A → r i ≠ 0) ∧
      sliced E G m A x y r Z k s ∧ sliced G E m A y x r Z s k := by
  obtain ⟨v,u,g⟩ := a
  obtain ⟨w,z,h⟩ := b
  intro Z
  refine ⟨fun i => (v (x i))^k*(w (y i))^s,
    fun i a b => mul_ne_zero (pow_ne_zero _ (u _ a).ne') (pow_ne_zero _ (z _ b).ne'),?_,?_⟩
  · intro i j a
    obtain ⟨F,t,f⟩ := g (x a) i
    obtain ⟨G,l,r⟩ := h (y a) j
    refine ⟨F,t,G,l,?_⟩
    intro b a b'
    unfold Z
    rw [f _ a,r _ b',mul_pow,mul_pow]
    ring
  intro i j a
  obtain ⟨F,t,f⟩ := h (y a) i
  obtain ⟨H,l,r⟩ := g (x a) j
  refine ⟨F,t,H,l,?_⟩
  intro b a b'
  unfold Z
  rw [r _ b',f _ a,mul_pow,mul_pow]
  ring

end GreenEval
end

/- # Evaluation ranks on the matchings of a table -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web GreenFrames
open GreenRect GreenChanges GreenRecords GreenFreeze
open OrchardRoots.Energy (Planar)
variable {I : Type} {A : Finset P} {T B W U S : Finset I}
    {E G : ℕ → Submodule ℝ (P → ℝ)} {V : Submodule ℝ (I → ℝ)}
    {x y : I → P} {r : I → ℝ} {p q : P → P → ℝ} {Z : I → I → ℝ}
    {k m i j t s d J n : ℕ}
variable {C D : ℕ} {L : Latin} {Y : Finset Triple}

def middle (u : Triple) := u.2.1
def last (u : Triple) := u.2.2

structure Model (A : Finset P) (Y : Finset Triple)
    (E G : ℕ → Submodule ℝ (P → ℝ)) (J d D : ℕ) : Prop where
  left : Filtered E A
  right : Filtered G A
  low : slow E d
  high : slow G d
  first : ∀ a s, 0 < s → pays E G (leftStar Y a) middle last 1 s (J*s^D)
  second : ∀ a s, 0 < s → pays G E (leftStar Y a) last middle s 1 (J*s^D)

lemma Model.polynomial (t : Model A L.T E G J d D) (o : Planar A k L)
    (mp : 1 < m) (l : m ≤ A.card) :
    polynomialCost A L.T (10*J*d) D m := by
  intro s sp
  obtain ⟨p,z,a⟩ := make_kernel t.left mp
  obtain ⟨q,h,b⟩ := make_kernel t.right mp
  refine ⟨p,q,z,h,?_⟩
  intro u _
  obtain ⟨r,n,c,y⟩ := realize (k:=1) (s:=s) a b middle last
  have v (i) (hi : i ∈ leftStar L.T u) := valid_all o (mem_filter.mp hi).1
  have j := full_rank t.left t.right t.low t.high mp l
    (fun i hi => (v i hi).2.1) (fun i hi => (v i hi).2.2)
    (t.first u s sp) (t.second u s sp) c y
    (fun i hi => n i (v i hi).2.1 (v i hi).2.2)
  rw [show 10*J*d*s^D=10*(J*s^D)*d from by ring]
  rw [rowRank,show kernel p q s = (fun i j => p i.2.1 j.2.1 * q i.2.2 j.2.2 ^ s) from rfl]
  simpa only [middle,last,pow_one] using j

/-- A rank bound for mixed tests on every subset of each row forces
a positive proportion of the complete triples onto one irreducible cubic. -/
theorem model_core (k C J d D : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) (hd : 0 < d) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin}
      {E G : ℕ → Submodule ℝ (P → ℝ)},
      N ≤ A.card → Planar A k L → A.card^2 ≤ C*L.T.card → core A L.T C →
      Model A L.T E G J d D → richCopy L.T A.card K := by
  obtain ⟨b,h⟩ := poly_core k C (10*J*d) D hk hc (by positivity)
  obtain ⟨K,N,z,a⟩ := h (b+2) (by omega)
  refine ⟨K,N+(b+2),z,?_⟩
  intro A L E G n o u g t
  exact a (by omega) o u g (t.polynomial o (by omega) (by omega))


end GreenEval
end

/- # Mixed ranks on any prescribed dense family of collinear triples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenEval

open Module
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web GreenFrames
open GreenRect GreenChanges GreenRecords GreenFreeze
open OrchardRoots.Energy (Planar)
variable {I : Type} {A : Finset P} {T B W U S : Finset I}
    {E G : ℕ → Submodule ℝ (P → ℝ)} {V : Submodule ℝ (I → ℝ)}
    {x y : I → P} {r : I → ℝ} {p q : P → P → ℝ} {Z : I → I → ℝ}
    {k m i j t s d J n : ℕ}
variable {C D : ℕ} {L : Latin} {Y : Finset Triple}

lemma Model.sub (f : Model A Y E G J d D) {B : Finset P} {T : Finset Triple}
    (b : B ⊆ A) (t : T ⊆ Y) : Model B T E G J d D := by
  refine ⟨⟨fun i S s => f.left.sep i S (s.trans b),f.left.mul⟩,
    ⟨fun i S s => f.right.sep i S (s.trans b),f.right.mul⟩,f.low,f.high,?_,?_⟩
  · intro a s sp i W u
    exact f.first a s sp i W (u.trans (filter_subset_filter _ t))
  intro a s sp i W u
  exact f.second a s sp i W (u.trans (filter_subset_filter _ t))

theorem model_capture (k C J d D : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) (hd : 0 < d) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {Y : Finset Triple}
      {E G : ℕ → Submodule ℝ (P → ℝ)},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A Y → A.card^2 ≤ C*Y.card →
      Model A Y E G J d D → richCopy Y A.card K := by
  let R := 2*(C*extraction k)
  have p : 0 < R := by unfold R;have := extraction_pos hk;positivity
  obtain ⟨K,N,kp,q⟩ := model_core k R J d D hk p hj hd
  refine ⟨R^2*K,R*N,by positivity,?_⟩
  intro A Y E G n cap t den e
  obtain ⟨L,o,sub,sz⟩ := t.extract cap
  have a : A.card^2 ≤ C*extraction k*L.T.card := by
    rw [mul_assoc]
    exact den.trans (Nat.mul_le_mul_left _ sz)
  obtain ⟨W,ws,b,c⟩ := find_core o a
  have w : A.card ≤ R*W.card := spread_core o ws b
  have z : N ≤ W.card := Nat.le_of_mul_le_mul_left (n.trans w) p
  have incl : (trimTable L W).T ⊆ Y := (filter_subset ..).trans sub
  have g : W.card^2 ≤ R*(trimTable L W).T.card :=
    (Nat.pow_le_pow_left (card_le_card ws) _).trans b
  exact GreenPrivate.rich_enlarge (q z (trim_planar o ws) g c (e.sub ws incl)) incl w


end GreenEval
end
