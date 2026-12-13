import RationalHeight

/-! # Four-cycles from one relation on endpoint pairs

For many selected collinear triples (x,y,z), give y,z two block
labels, leaving x ungrouped. If there are only O(n²/m) distinct
resulting keys with blocks of size m, then a cubic contains all
three marks of many input triples. It suffices to do this at any
one sufficiently large fixed scale. See block_capture.

The main calculation needs only one block of y marks and a sparse
relation on pairs of z marks. See linked_curve for that formulation.
This approach uses the earlier GreenRect criterion directly.
-/

/- # From many pairs at a center to many four-cycles -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
variable {A B W : Finset P} {k C H J K D m n d : ℕ} {L : Latin} {T U : Finset Triple}
    {f g : P → ℕ} {R : Finset (P × P)}

/-- Two records start at the same mark and their last marks form
an ordered pair in the prescribed relation. -/
def linked (T : Finset Triple) (R : Finset (P × P)) :=
  (twins T Prod.fst).filter fun r => tipsRight r ∈ R

lemma paid (s : T ⊆ L.T) :
    (linked T R).card^2 ≤ R.card*(rectangles T).card := by
  have v := count_twins (S:=linked T R) (V:=R) tipsRight (fun _ h => (mem_filter.mp h).2)
  apply v.trans
  apply Nat.mul_le_mul_left _
  apply le_trans _ (twins_pay s)
  apply card_le_card
  have a : linked T R ⊆ twins T Prod.fst := filter_subset ..
  exact filter_subset_filter _ (product_subset_product a a)

lemma many_rectangles (s : T ⊆ L.T) (np : 0 < n) (mp : 0 < m)
    (budget : R.card ≤ J*(n*m)) (den : n*m^2 ≤ C*(linked T R).card) :
    n*m^3 ≤ C^2*J*(rectangles T).card := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos np mp)
  calc
    _ = (n*m^2)^2 := by ring
    _ ≤ (C*(linked T R).card)^2 := Nat.pow_le_pow_left den _
    _ ≤ C^2*(J*(n*m)*(rectangles T).card) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ ((paid s).trans (Nat.mul_le_mul_right _ budget))
    _ = _ := by ring

/-- Only one relation on the last marks is needed, and only in
one class of the second marks. -/
theorem linked_curve (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ d : ℕ, ∀ {A B : Finset P} {L : Latin}
      {T : Finset Triple} {R : Finset (P × P)},
      Planar A k L → T ⊆ L.T → (∀ t ∈ T, t.2.1 ∈ B) → B ⊆ A → B.card ≤ m →
      R.card ≤ J*(A.card*m) → A.card*m^2 ≤ C*(linked T R).card →
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        A.card ≤ 4*(C^2*J)*(GreenRect.zerosIn A F).card := by
  obtain ⟨b,h⟩ := rect_curve k (C^2*J) hk (by positivity)
  refine ⟨b+1,?_⟩
  intro m big
  obtain ⟨d,q⟩ := h m (by omega)
  refine ⟨d,?_⟩
  intro A B L T R o s u a sm cost size
  apply q o s u a sm
  rcases Nat.eq_zero_or_pos A.card with z|p
  · simp [z]
  exact many_rectangles s p (by omega) cost size

end GreenPrivate
end

/- # Counting equal block labels in two positions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
variable {A B W : Finset P} {k C H J K D m n d : ℕ} {L : Latin} {T U : Finset Triple}
    {f g : P → ℕ} {R : Finset (P × P)}

def key (f g : P → ℕ) (t : Triple) := (t.1,f t.2.1,g t.2.2)

def paired (T : Finset Triple) (f g : P → ℕ) := twins T (key f g)

def members (A : Finset P) (f : P → ℕ) (i : ℕ) := A.filter fun x => f x=i

def classes (A : Finset P) (g : P → ℕ) := twins A g

lemma classes_le (bound : ∀ i, (members A g i).card ≤ m) :
    (classes A g).card ≤ A.card*m := by
  apply part_le (f:=Prod.fst) (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  intro x _
  apply le_trans _ (bound (g x))
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨v,e⟩ := mem_filter.mp hz
    obtain ⟨u,h⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨(mem_product.mp u).2,h.symm.trans (congrArg g e)⟩
  exact fun _ h _ g e => Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) e

lemma all_paired (sup : supported T A) (f g : P → ℕ) :
    (paired T f g).card ≤ ∑ i ∈ A.image f,
      (linked (palette T (members A f i)) (classes A g)).card := by
  let atLabel (r : Triple × Triple) := f r.1.2.1
  have maps (r) (h : r ∈ paired T f g) : atLabel r ∈ A.image f :=
    mem_image_of_mem f (sup _ (mem_product.mp (mem_filter.mp h).1).1).2.1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro r hr
  obtain ⟨v,ai⟩ := mem_filter.mp hr
  obtain ⟨u,e⟩ := mem_filter.mp v
  obtain ⟨x,y⟩ := mem_product.mp u
  simp only [key,Prod.mk.injEq] at e
  have hx := sup _ x
  have hy := sup _ y
  have t : r.1 ∈ palette T (members A f i) :=
    mem_filter.mpr ⟨x,mem_filter.mpr ⟨hx.2.1,ai⟩⟩
  have p : r.2 ∈ palette T (members A f i) :=
    mem_filter.mpr ⟨y,mem_filter.mpr ⟨hy.2.1,e.2.1.symm.trans ai⟩⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨t,p⟩,e.1⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨hx.2.2,hy.2.2⟩,e.2.2⟩⟩

lemma many_paired (np : 0 < A.card) (den : A.card^2 ≤ C*T.card)
    (low : (T.image (key f g)).card*m ≤ J*A.card^2) :
    A.card^2*m ≤ C^2*J*(paired T f g).card := by
  have cs : T.card^2 ≤ (T.image (key f g)).card*(paired T f g).card :=
    count_twins _ (fun _ h => mem_image_of_mem _ h)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos np 2)
  calc
    _ = (A.card^2)^2*m := by ring
    _ ≤ (C*T.card)^2*m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left den _)
    _ = C^2*T.card^2*m := by rw [mul_pow]
    _ ≤ C^2*((T.image (key f g)).card*(paired T f g).card)*m := by gcongr
    _ = C^2*((T.image (key f g)).card*m)*(paired T f g).card := by ring
    _ ≤ C^2*(J*A.card^2)*(paired T f g).card := by gcongr
    _ = _ := by ring

end GreenPrivate
end

/- # One block yields a popular relation on pairs of last marks -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
variable {A B W : Finset P} {k C H J K D m n d : ℕ} {L : Latin} {T U : Finset Triple}
    {f g : P → ℕ} {R : Finset (P × P)}

/-- Count distinct (first mark, second block, last block) keys.
The blocks at the two latter positions need not be the same. -/
def efficient (A : Finset P) (T : Finset Triple) (m J : ℕ) :=
  ∃ f g : P → ℕ, (A.image f).card*m ≤ J*A.card ∧
    (∀ i, (members A f i).card ≤ m) ∧ (∀ i, (members A g i).card ≤ m) ∧
    (T.image (key f g)).card*m ≤ J*A.card^2

lemma efficient.sub (h : efficient A T m J) (s : U ⊆ T) : efficient A U m J := by
  obtain ⟨f,g,a,b,c,d⟩ := h
  exact ⟨f,g,a,b,c,(Nat.mul_le_mul_right _ (card_le_card (image_mono _ s))).trans d⟩

def toll (C J : ℕ) := C^2*J*J

lemma efficient.pick (h : efficient A T m J) (sup : supported T A)
    (np : 0 < A.card) (den : A.card^2 ≤ C*T.card) :
    ∃ B ⊆ A, ∃ R : Finset (P × P), B.card ≤ m ∧ R.card ≤ A.card*m ∧
      A.card*m^2 ≤ toll C J*(linked (palette T B) R).card := by
  obtain ⟨f,g,a,b,c,d⟩ := h
  let R := classes A g
  let cost (i : ℕ) := (linked (palette T (members A f i)) R).card
  obtain ⟨i,_,best⟩ := exists_max_image _ cost ((card_pos.mp np).image f)
  refine ⟨members A f i,filter_subset ..,R,b i,classes_le c,?_⟩
  have bound : (paired T f g).card*m ≤ J*A.card*cost i := by
    have e : (paired T f g).card ≤ (A.image f).card*cost i := by
      apply (all_paired sup f g).trans
      exact sum_le_card_nsmul _ cost _ best
    apply (Nat.mul_le_mul_right _ e).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ a
  apply Nat.le_of_mul_le_mul_left _ np
  calc
    _ = (A.card^2*m)*m := by ring
    _ ≤ C^2*J*(paired T f g).card*m := Nat.mul_le_mul_right _ (many_paired np den d)
    _ ≤ C^2*J*(J*A.card*cost i) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ bound
    _ = _ := by unfold toll cost;ring

theorem private_curve (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ d : ℕ, ∀ {A : Finset P} {L : Latin} {T : Finset Triple},
      0 < A.card → Planar A k L → T ⊆ L.T → A.card^2 ≤ C*T.card → efficient A T m J →
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        A.card ≤ 4*(toll C J)^2*(GreenRect.zerosIn A F).card := by
  obtain ⟨b,h⟩ := linked_curve k (toll C J) 1 hk (by unfold toll;positivity) (by decide)
  refine ⟨b,?_⟩
  intro m big
  obtain ⟨d,q⟩ := h m big
  refine ⟨d,?_⟩
  intro A L T np o sub den e
  obtain ⟨B,bs,R,sm,bd,w⟩ := e.pick (triples.of_table o sub).support np den
  simpa only [mul_one] using q o ((show palette T B ⊆ T from filter_subset ..).trans sub)
    (fun _ z => (mem_filter.mp z).2) bs sm (by rwa [one_mul]) w

end GreenPrivate
end

/- # Turning a bound on the number of keys into complete cubic capture -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges
variable {A B W : Finset P} {k C H J K D m n d : ℕ} {L : Latin} {T U : Finset Triple}
    {f g : P → ℕ} {R : Finset (P × P)}

def expense (C J : ℕ) := 4*toll C J ^ 2*C

lemma many_incident (a : core A L.T C) {F : Curve}
    (ct : A.card ≤ 4*toll C J ^ 2*(GreenRect.zerosIn A F).card) :
    A.card^2 ≤ expense C J*(incident L.T (GreenRect.zerosIn A F)).card := by
  have g := a _ (show GreenRect.zerosIn A F ⊆ A from filter_subset ..)
  unfold expense
  linarith only [Nat.mul_le_mul_right A.card ct,Nat.mul_le_mul_left (4*toll C J ^ 2) g]

/-- An efficient representation of any dense part of a core forces a
cubic carrying many complete triples of the core. -/
theorem core_capture (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple},
      N ≤ A.card → Planar A k L → core A L.T C → T ⊆ L.T → A.card^2 ≤ C*T.card →
      efficient A T m J → richCopy L.T A.card K := by
  obtain ⟨b,h⟩ := private_curve k C J hk hc hj
  refine ⟨b,?_⟩
  intro m big
  obtain ⟨d,q⟩ := h m big
  obtain ⟨K,N,kp,r⟩ := factor_capture k (expense C J) d hk (by unfold expense toll;positivity)
  refine ⟨K,N+1,kp,?_⟩
  intro A L T n o a sub den e
  obtain ⟨F,nf,fd,z⟩ := q (by omega) o sub den e
  obtain ⟨G,ir,_,v⟩ := r (by omega) o Subset.rfl nf fd (many_incident a z)
  exact ⟨G,ir,v⟩

lemma efficient.restrict (h : efficient A T m J) (s : W ⊆ A) (small : A.card ≤ C*W.card)
    (hc : 0 < C) (sub : U ⊆ T) : efficient W U m (J*C^2) := by
  obtain ⟨f,g,a,b,c,d⟩ := h.sub sub
  have u (p : P → ℕ) (i : ℕ) : members W p i ⊆ members A p i := filter_subset_filter _ s
  refine ⟨f,g,?_,fun i => (card_le_card (u f i)).trans (b i),
    fun i => (card_le_card (u g i)).trans (c i),?_⟩
  · apply (Nat.mul_le_mul_right _ (card_le_card (image_mono f s))).trans
    apply a.trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (small.trans (Nat.mul_le_mul_right _
      (by simpa using Nat.pow_le_pow_right hc (by decide : 1 ≤ 2))))
  apply d.trans
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)

lemma rich_enlarge (u : richCopy U W.card K) (sub : U ⊆ T) (small : A.card ≤ C*W.card) :
    richCopy T A.card (C^2*K) := by
  obtain ⟨F,h,v⟩ := u
  refine ⟨F,h,(Nat.pow_le_pow_left small 2).trans ?_⟩
  rw [mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  exact v.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub)))

end GreenPrivate
end

/- # An arbitrary chosen family and a one-sided partition hypothesis -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges
variable {A B W : Finset P} {k C H J K D m n d : ℕ} {L : Latin} {T U : Finset Triple}
    {f g : P → ℕ} {R : Finset (P × P)}

/-- If at one sufficiently large constant block size m, the average
first mark meets only O(n/m) pairs of blocks in the other two roles,
one irreducible cubic contains all three marks of many input records. -/
theorem block_capture (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ b : ℕ, ∀ m ≥ b, ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Triple},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      efficient A T m J → richCopy T A.card K := by
  let D := 2*(C*extraction k)
  have p : 0 < D := by unfold D;have := extraction_pos hk;positivity
  obtain ⟨b,h⟩ := core_capture k D (J*D^2) hk p (by positivity)
  refine ⟨b,?_⟩
  intro m big
  obtain ⟨K,N,kp,q⟩ := h m big
  refine ⟨D^2*K,D*N,by positivity,?_⟩
  intro A T n cap t den e
  obtain ⟨L,o,sub,sz⟩ := t.extract cap
  have a : A.card^2 ≤ C*extraction k*L.T.card := by
    rw [mul_assoc]
    exact den.trans (Nat.mul_le_mul_left _ sz)
  obtain ⟨W,ws,d,c⟩ := find_core o a
  have w : A.card ≤ D*W.card := spread_core o ws d
  have z : N ≤ W.card := Nat.le_of_mul_le_mul_left (n.trans w) p
  have incl : (trimTable L W).T ⊆ T := (filter_subset ..).trans sub
  have g : W.card^2 ≤ D*(trimTable L W).T.card :=
    (Nat.pow_le_pow_left (card_le_card ws) _).trans d
  exact rich_enlarge (q z (trim_planar o ws) c Subset.rfl g (e.restrict ws w p incl)) incl w


end GreenPrivate
end
