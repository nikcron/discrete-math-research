import Mathlib

/-!
# Shared marks on two cubics with no four collinear

This file formalizes the finite part of an obstruction in Green 69.
The final statement GreenNine.tangent_orders assumes the group laws
GreenNine.Rules on nine labels and the normalized chart property
GreenNine.Charts. The geometric derivation of the inputs on two smooth
or acnodal plane cubics and the asymptotic applications are written
in Tangent-orders.pdf. No global inverse theorem is used in this file.

The classification includes an exhaustive proof certificate. Starting
from the empty list of triples it tests every possible additional
triple of distinct indices, using permutations and integer combinations
of known equations. Once the list is exact it branches on the four
tangent alternatives at a missing pair. The data in sections 7 and 9
are checked in the kernel. No external enumeration needs to be trusted.
The last exceptional pattern is excluded by two real determinants.
The stronger GreenNine.grid13_only also supplies the normalized parameters
forced in the remaining order-13 case, treated in Thirteen.pdf.
GreenNine.axis13_facts and GreenNine.axis_triple prove the coordinate
and finite group inputs to the parity argument in that note.
GreenNine.full_geometry gives all three rigid pairs and the variable
pencil with the additional label equations in GreenNine.nine_labels.
-/

/- ## 1. Nine simple common points with no four collinear -/

noncomputable section
open Finset

namespace GreenNine

abbrev Ix := Fin 9
abbrev Pair := Ix × Ix
abbrev Block := Ix × Ix × Ix

def increasing (t : Block) : Bool :=
  t.1 < t.2.1 && t.2.1 < t.2.2

def ordered : List Block :=
  (List.finRange 9).flatMap fun i =>
    (List.finRange 9).flatMap fun j =>
     ((List.finRange 9).map fun k => (i,j,k)).filter increasing

def key (i j : Ix) : Pair := (min i j,max i j)

def covers (t : Block) : List Pair :=
  [key t.1 t.2.1,key t.1 t.2.2,key t.2.1 t.2.2]

def admitOne (m l : ℕ) : Prop :=
  (9 ∣ m ∧ 3 ∣ l) ∨ (10 ∣ m ∧ (10 ∣ l ∨ 11 ∣ l ∨ 13 ∣ l))

def ordersAllowed (m l : ℕ) : Prop := admitOne m l ∨ admitOne l m

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}

def lineSum (a : Ix → A) (t : Block) : A := a t.1 + a t.2.1 + a t.2.2

def Holds (a : Ix → A) (T : List Block) : Prop := ∀ t ∈ T, lineSum a t = 0

def Exact (a : Ix → A) (T : List Block) : Prop :=
  Holds a T ∧ ∀ t ∈ ordered, lineSum a t = 0 → t ∈ T

def arrow (a : Ix → A) (i j : Ix) : Prop := a i + a i + a j = 0

def grid : List Block := [(0,2,4),(0,6,8),(1,2,3),(1,6,7),(2,5,6),(3,4,6),(3,5,8),(4,5,7)]

/-- This pattern of four prescribed tangencies is impossible over the reals.
The two determinant identities are treated separately. -/
def special (a : Ix → A) (b : Ix → B) : Prop :=
  Holds a grid ∧ Holds b grid ∧ arrow a 0 1 ∧ arrow a 1 4 ∧ arrow b 0 7 ∧ arrow b 1 5

def exceptGrid (a : Ix → A) (b : Ix → B) : Prop :=
  ∃ σ : Equiv.Perm Ix, special (a ∘ σ) (b ∘ σ) ∨ special (b ∘ σ) (a ∘ σ)

def model13 (a : Ix → A) (b : Ix → B) : Prop :=
  Holds a grid ∧ Holds b grid ∧ arrow a 0 1 ∧ arrow a 1 8 ∧ arrow b 0 3 ∧ arrow b 1 5

def witnessed13 (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  10 ∣ m ∧ 13 ∣ l ∧ ∃ σ : Equiv.Perm Ix, model13 (a ∘ σ) (b ∘ σ)

def ordinaryOrders (m l : ℕ) : Prop :=
  (9 ∣ m ∧ 3 ∣ l) ∨ (10 ∣ m ∧ (10 ∣ l ∨ 11 ∣ l))

def classified (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  (ordinaryOrders m l ∨ ordinaryOrders l m) ∨ witnessed13 m l a b ∨ witnessed13 l m b a

lemma classified.orders (h : classified m l a b) : ordersAllowed m l := by
  rcases h with d|⟨u,v,_⟩|⟨u,v,_⟩
  · unfold ordersAllowed admitOne
    unfold ordinaryOrders at d
    tauto
  · exact .inl (.inr ⟨u,.inr (.inr v)⟩)
  · exact .inr (.inr ⟨u,.inr (.inr v)⟩)

/-- The extra relations on top of the eight common grid triples.
A row (i,i,j) prescribes a tangent from i to j. -/
inductive Kind where
  | nine | ten | eleven | thirteen

def sizes : Kind → ℕ × ℕ
  | .nine => (9,3)
  | .ten => (10,10)
  | .eleven => (10,11)
  | .thirteen => (10,13)

def additions : Kind → (Block × Block) × (Block × Block)
  | .nine => (((0,3,7),(2,2,8)),((0,3,7),(1,4,8)))
  | .ten => (((0,0,1),(1,1,8)),((0,0,7),(1,1,0)))
  | .eleven => (((0,0,7),(1,1,0)),((0,0,1),(1,1,4)))
  | .thirteen => (((0,0,1),(1,1,8)),((0,0,3),(1,1,5)))

def extraRows (c : Block × Block) : List Block := c.1 :: c.2 :: grid

def embedded (j : Kind) (a : Ix → A) (b : Ix → B) : Prop :=
  Holds a (extraRows (additions j).1) ∧ Holds b (extraRows (additions j).2)

def found (j : Kind) (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  (sizes j).1 ∣ m ∧ (sizes j).2 ∣ l ∧
    ∃ σ : Equiv.Perm Ix, embedded j (a ∘ σ) (b ∘ σ)

def recorded (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  ∃ j, found j m l a b ∨ found j l m b a

lemma recorded.recover {σ : Equiv.Perm Ix} (h : recorded m l (a ∘ σ) (b ∘ σ)) :
    recorded m l a b := by
  rcases h with ⟨j,⟨u,v,τ,e⟩|⟨u,v,τ,e⟩⟩
  · exact ⟨j,.inl ⟨u,v,τ.trans σ,e⟩⟩
  · exact ⟨j,.inr ⟨u,v,τ.trans σ,e⟩⟩

lemma grid_rows {p : Block × Block} (h : Holds a (extraRows p)) : Holds a grid :=
  fun _t m => h _ (.tail _ (.tail _ m))

lemma found.thirteen (h : found .thirteen m l a b) : witnessed13 m l a b := by
  obtain ⟨u,v,σ,p,q⟩ := h
  exact ⟨u,v,σ,grid_rows p,grid_rows q,p _ (.head _),p _ (.tail _ (.head _)),
    q _ (.head _),q _ (.tail _ (.head _))⟩

lemma recorded.trim (h : recorded m l a b) : classified m l a b := by
  obtain ⟨j,e⟩ := h
  cases j
  · left
    exact e.imp (fun v => .inl ⟨v.1,v.2.1⟩) (fun v => .inl ⟨v.1,v.2.1⟩)
  · left
    exact e.imp (fun v => .inr ⟨v.1,.inl v.2.1⟩) (fun v => .inr ⟨v.1,.inl v.2.1⟩)
  · left
    exact e.imp (fun v => .inr ⟨v.1,.inr v.2.1⟩) (fun v => .inr ⟨v.1,.inr v.2.1⟩)
  · exact .inr (e.imp found.thirteen found.thirteen)

/-- Group conditions on the nine points of one cubic. -/
structure Side (m : ℕ) (a : Ix → A) : Prop where
  inj : Function.Injective a
  total : ∑ i, a i = 0
  exp : ∀ i j, m • (a i - a j) = 0
  three : ∀ i j k l : Ix, [i,j,k,l].Nodup →
    (3 : ℕ) • (a j-a i) = 0 → (3 : ℕ) • (a k-a i) = 0 → (3 : ℕ) • (a l-a i) = 0 → False

/-- The triple sets coincide. Every other pair has a tangent on at least
one side. The two sides need not specify unique arrows for an uncovered pair. -/
structure Rules (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop where
  first : Side m a
  second : Side l b
  both : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (a i+a j+a k = 0 ↔ b i+b j+b k = 0)
  gap : ∀ i j, i ≠ j →
    arrow a i j ∨ arrow a j i ∨ arrow b i j ∨ arrow b j i ∨
    ∃ k, i ≠ k ∧ j ≠ k ∧ a i+a j+a k = 0

structure Bad (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop extends Rules m l a b where
  forb : ¬recorded m l a b
  geo : ¬exceptGrid a b

lemma Side.relabel (s : Side m a) (σ : Equiv.Perm Ix) : Side m (a ∘ σ) where
  inj := s.inj.comp σ.injective
  total := (Equiv.sum_comp σ a).trans s.total
  exp _ _ := s.exp _ _
  three i j k l h := s.three (σ i) (σ j) (σ k) (σ l) (h.map σ.injective)

lemma Bad.relabel (s : Bad m l a b) (σ : Equiv.Perm Ix) : Bad m l (a ∘ σ) (b ∘ σ) where
  first := s.first.relabel σ
  second := s.second.relabel σ
  both _ _ _ hij hik hjk :=
    s.both _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)
  gap i j hij := by
    rcases s.gap (σ i) (σ j) (σ.injective.ne hij) with e|e|e|e|⟨k,ik,jk,h⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inl e)))
    · refine .inr (.inr (.inr (.inr ⟨σ.symm k, ?_, ?_, ?_⟩)))
      · simpa [← σ.eq_symm_apply] using ik
      · simpa [← σ.eq_symm_apply] using jk
      · simpa using h
  forb := fun h => s.forb (recorded.recover (σ:=σ) h)
  geo := by
    rintro ⟨τ,h⟩
    exact s.geo ⟨τ.trans σ,h⟩

lemma mem_ord {i j k : Ix} : (i,j,k) ∈ ordered ↔ i < j ∧ j < k := by
  simp [ordered, List.mem_flatMap, List.mem_map, increasing]

lemma Rules.mirror (s : Rules m l a b) (h : Exact a T) (v : ∀ t ∈ T, increasing t = true) :
    Exact b T := by
  have bi (i j k : Ix) (p : i < j ∧ j < k) : lineSum a (i,j,k) = 0 ↔ lineSum b (i,j,k) = 0 :=
    s.both i j k p.1.ne (p.1.trans p.2).ne p.2.ne
  constructor
  · rintro ⟨i,j,k⟩ h1
    have hh := v _ h1
    exact (bi i j k (by simpa [increasing] using hh)).mp (h.1 _ h1)
  · rintro ⟨i,j,k⟩ ht hx
    exact h.2 _ ht ((bi i j k (mem_ord.mp ht)).mpr hx)

end GreenNine
end

/- ## 2. A minimum of six common triples and the four alternatives at a gap -/

noncomputable section
open Finset

namespace GreenNine

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}
variable {i j : Ix}

def pairSet : Finset Pair := univ.filter (fun p => p.1 < p.2)

lemma pairs36 : pairSet.card = 36 := by decide +kernel

def lineEdges (T : List Block) : Finset Pair := (T.flatMap covers).toFinset

lemma lines3 (T : List Block) : (lineEdges T).card ≤ 3*T.length := by
  refine (List.toFinset_card_le (T.flatMap covers)).trans ?_
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.flatMap_cons,List.length_append, List.length_cons]
    have h : (covers t).length=3 := rfl
    omega

open scoped Classical in
def arrowEdges (a : Ix → A) : Finset Pair :=
  univ.biUnion fun i => (univ.filter (arrow a i)).image (key i)

lemma arrows9 (s : Side m a) : (arrowEdges a).card ≤ 9 := by
  classical
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Ix, 1 := by
      refine sum_le_sum ?_
      intro i _
      apply card_image_le.trans
      apply card_le_one_iff.mpr
      intro j k uj uk
      have fj := (mem_filter.mp uj).2
      have fk := (mem_filter.mp uk).2
      exact s.inj (add_left_cancel (fj.trans fk.symm))
    _ = 9 := by simp [Ix]

lemma arrow_marked (h : arrow a i j) : key i j ∈ arrowEdges a := by
  classical
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩

lemma sorted_marked (h : Exact a T) (lt : i < j)
    (u : ∃ k, i ≠ k ∧ j ≠ k ∧ a i+a j+a k = 0) : key i j ∈ lineEdges T := by
  obtain ⟨k,ik,jk,eq⟩ := u
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  rcases ik.lt_or_gt with ki|ki
  · rcases jk.lt_or_gt with kj|kj
    · exact ⟨(i,j,k),h.2 _ (mem_ord.mpr ⟨lt,kj⟩) eq,by simp [covers]⟩
    · refine ⟨(i,k,j),h.2 _ (mem_ord.mpr ⟨ki,kj⟩) ?_,by simp [covers]⟩
      change a i+a k+a j = 0
      rwa [add_right_comm]
  · refine ⟨(k,i,j),h.2 _ (mem_ord.mpr ⟨ki,lt⟩) ?_,by simp [covers]⟩
    change a k+a i+a j = 0
    rw [add_assoc,add_comm]
    exact eq

lemma alternatives (s : Rules m l a b) (h : Exact a T) (lt : i < j)
    (gap : key i j ∉ lineEdges T) :
    arrow a i j ∨ arrow a j i ∨ arrow b i j ∨ arrow b j i := by
  rcases s.gap i j lt.ne with e|e|e|e|e
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr e))
  · exact (gap (sorted_marked h lt e)).elim

lemma six (s : Rules m l a b) (h : Exact a T) : 6 ≤ T.length := by
  have sub : pairSet ⊆ lineEdges T ∪ (arrowEdges a ∪ arrowEdges b) := by
    rintro ⟨i,j⟩ hm
    have ij : i < j := (mem_filter.mp hm).2
    have t : key i j = (i,j) := by simp [key,min_eq_left ij.le,max_eq_right ij.le]
    have v : key j i = (i,j) := by simp [key,min_eq_right ij.le,max_eq_left ij.le]
    by_cases hh : key i j ∈ lineEdges T
    · exact mem_union.mpr (.inl (t ▸ hh))
    apply mem_union.mpr
    right
    apply mem_union.mpr
    rcases alternatives s h ij hh with e|e|e|e
    · exact .inl (t ▸ arrow_marked e)
    · exact .inl (v ▸ arrow_marked e)
    · exact .inr (t ▸ arrow_marked e)
    · exact .inr (v ▸ arrow_marked e)
  have low := (card_le_card sub).trans (card_union_le _ _)
  have up := card_union_le (arrowEdges a) (arrowEdges b)
  have e := arrows9 s.first
  have f := arrows9 s.second
  have z := lines3 T
  have u := pairs36
  omega

end GreenNine
end

/- ## 3. Checking short integer combinations of the line equations -/

noncomputable section
open Finset

namespace GreenNine

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}

abbrev Row := Ix → ℤ
abbrev Weights := List (ℤ × ℕ)

def unitRow (j : Ix) (i : Ix) : ℤ := if i=j then 1 else 0

def tripleRow (t : Block) (i : Ix) : ℤ :=
  unitRow t.1 i + unitRow t.2.1 i + unitRow t.2.2 i

def minusRow (e : Pair) (i : Ix) : ℤ := unitRow e.1 i - unitRow e.2 i

def evalRow (a : Ix → A) (v : Row) : A := ∑ i, v i • a i

lemma eval_add (a : Ix → A) (u v : Row) :
    evalRow a (fun i => u i+v i) = evalRow a u+evalRow a v := by
  simp [evalRow,add_smul,sum_add_distrib]

lemma eval_sub (a : Ix → A) (u v : Row) :
    evalRow a (fun i => u i-v i) = evalRow a u-evalRow a v := by
  simp [evalRow,sub_smul,sum_sub_distrib]

lemma eval_scale (a : Ix → A) (n : ℤ) (u : Row) :
    evalRow a (fun i => n*u i) = n • evalRow a u := by
  simp [evalRow,mul_smul,smul_sum]

lemma eval_unit (a : Ix → A) (i : Ix) : evalRow a (unitRow i) = a i := by
  simp [evalRow,unitRow,ite_smul]

lemma eval_triple (a : Ix → A) (t : Block) : evalRow a (tripleRow t) = lineSum a t := by
  unfold tripleRow
  simp only [eval_add,eval_unit,lineSum]

lemma eval_minus (a : Ix → A) (e : Pair) : evalRow a (minusRow e) = a e.1 - a e.2 := by
  unfold minusRow
  rw [eval_sub,eval_unit,eval_unit]

/-- Row zero is the sum of the nine points. A missing row is also interpreted
as this sum. Ordinary rows are numbered starting at one. -/
def source (T : List Block) : ℕ → Row
  | 0 => fun _ => 1
  | n+1 => match T[n]? with
    | none => fun _ => 1
    | some t => tripleRow t

def addRows (T : List Block) : Weights → Row
  | [] => fun _ => 0
  | (c,n)::ws => fun i => c * source T n i + addRows T ws i

def proves (T : List Block) (w : Weights) (v : Row) : Bool :=
  (List.finRange 9).all fun i => addRows T w i == v i

lemma source_zero (s : Side m a) (h : Holds a T) (n : ℕ) :
    evalRow a (source T n) = 0 := by
  have one : evalRow a (fun _ => 1) = 0 := by simpa [evalRow] using s.total
  cases n with
  | zero => exact one
  | succ n =>
    rw [source]
    split
    · exact one
    · rename_i t e
      rw [eval_triple]
      exact h _ (List.mem_of_getElem? e)

lemma combination (s : Side m a) (h : Holds a T) (w : Weights) :
    evalRow a (addRows T w) = 0 := by
  induction w with
  | nil => simp [evalRow,addRows]
  | cons u w ih =>
    obtain ⟨c,n⟩ := u
    rw [addRows,eval_add,eval_scale,source_zero s h,ih,smul_zero,zero_add]

lemma proved {w : Weights} {v : Row} (s : Side m a) (h : Holds a T)
    (test : proves T w v = true) : evalRow a v = 0 := by
  have eq : addRows T w = v := by
    funext i
    exact eq_of_beq (List.all_eq_true.mp test i (by simp))
  rw [←eq,combination s h]

lemma triple_proved {w : Weights} {t : Block} (s : Side m a) (h : Holds a T)
    (test : proves T w (tripleRow t) = true) : lineSum a t = 0 := by
  rw [← eval_triple]
  exact proved s h test

lemma collision {w : Weights} {e : Pair} (s : Side m a) (h : Holds a T)
    (ne : e.1 ≠ e.2) (test : proves T w (minusRow e) = true) : False := by
  have z := proved s h test
  rw [eval_minus] at z
  exact ne (s.inj (sub_eq_zero.mp z))

lemma Holds.appendLine {t : Block} (s : Holds a T) (h : lineSum a t = 0) : Holds a (T ++ [t]) := by
  intro u hu
  rcases List.mem_append.mp hu with ok|one
  · exact s _ ok
  · rwa [List.mem_singleton.mp one]

end GreenNine
end

/- ## 4. Certifying orders of differences in any additive abelian group -/

noncomputable section
open Finset

namespace GreenNine

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}

def multiple (u : ℕ) (e : Pair) : Row := fun i => (u:ℤ)*minusRow e i

lemma eval_multiple (a : Ix → A) (u : ℕ) (e : Pair) :
    evalRow a (multiple u e) = u • (a e.1-a e.2) := by
  unfold multiple
  rw [eval_scale,eval_minus]
  simp

/-- Each positive multiple below the claimed order is equal to a
difference of distinct entries. -/
def remains (T : List Block) (e : Pair) (r : ℕ) (p : Pair × Weights) : Bool :=
  p.1.1 != p.1.2 && proves T p.2 (fun i => multiple r e i - minusRow p.1 i)

structure Period where
  size : ℕ
  diff : Pair
  killed : Weights
  rest : List (Pair × Weights)

def periodTest (T : List Block) (p : Period) : Bool :=
  0 < p.size && proves T p.killed (multiple p.size p.diff) &&
  (List.range p.size).all (fun r => r == 0 || remains T p.diff r (p.rest.getD (r-1) ((0,0),[])))

lemma period_sound (s : Side m a) (h : Holds a T)
    {p : Period} (test : periodTest T p = true) : p.size ∣ m := by
  simp only [periodTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at test
  obtain ⟨⟨pos,ff⟩,ok⟩ := test
  have kill := proved s h ff
  rw [eval_multiple] at kill
  apply Nat.dvd_of_mod_eq_zero
  have rem := ok (m%p.size) (Nat.mod_lt _ pos)
  simp only [Bool.or_eq_true] at rem
  rcases rem with e1|e2
  · exact eq_of_beq e1
  have z : (m % p.size) • (a p.diff.1-a p.diff.2) = 0 := by
    have e := s.exp p.diff.1 p.diff.2
    conv at e => lhs; lhs; rw [←Nat.mod_add_div' m p.size]
    rwa [add_smul,mul_smul,kill,smul_zero,add_zero] at e
  unfold remains at e2
  simp only [Bool.and_eq_true] at e2
  obtain ⟨ne,te⟩ := e2
  have claim := proved s h te
  rw [eval_sub,eval_multiple,eval_minus,z,zero_sub,neg_eq_zero,sub_eq_zero] at claim
  exact False.elim ((bne_iff_ne.mp ne) (s.inj claim))

structure Quad where
  x : Ix
  y : Ix
  z : Ix
  wx : Weights
  wy : Weights
  wz : Weights

def fourTest (T : List Block) (q : Quad) : Bool :=
  decide ([0,q.x,q.y,q.z].Nodup) &&
  proves T q.wx (multiple 3 (q.x,0)) && proves T q.wy (multiple 3 (q.y,0)) &&
  proves T q.wz (multiple 3 (q.z,0))

lemma four_impossible (s : Side m a) (h : Holds a T)
    {q : Quad} (test : fourTest T q = true) : False := by
  simp only [fourTest,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨d,x⟩,y⟩,z⟩ := test
  exact s.three _ _ _ _ d
    ((eval_multiple a 3 (q.x,0)).symm.trans (proved s h x))
    ((eval_multiple a 3 (q.y,0)).symm.trans (proved s h y))
    ((eval_multiple a 3 (q.z,0)).symm.trans (proved s h z))

end GreenNine
end

/- ## 5. Transporting a finite set of consequences through a permutation -/

noncomputable section
open Finset

namespace GreenNine

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}
variable {U : List Block}

def swaps : List Pair → Equiv.Perm Ix
  | [] => Equiv.refl Ix
  | p :: ps => (swaps ps).trans (Equiv.swap p.1 p.2)

def renameBlock (σ : Equiv.Perm Ix) (t : Block) : Block :=
  (σ t.1,σ t.2.1,σ t.2.2)

def importsAll (T : List Block) (σ : Equiv.Perm Ix) :
    List Block → List Weights → Bool
  | [],_ => true
  | _::_,[] => false
  | t::ts,w::ws =>
    proves T w (tripleRow (renameBlock σ t)) && importsAll T σ ts ws

lemma use_imports (s : Side m a) (h : Holds a T)
    {σ : Equiv.Perm Ix} {ws : List Weights}
    (te : importsAll T σ U ws = true) : Holds (a ∘ σ) U := by
  induction U generalizing ws with
  | nil => simp [Holds]
  | cons u us ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [importsAll,Bool.and_eq_true] at te
      intro t ht
      rcases List.mem_cons.mp ht with eq|ok
      · subst t
        exact triple_proved (a:=a) (t:=renameBlock σ u) s h te.1
      · exact ih te.2 _ ok

structure Exhibit where
  moves : List Pair
  fst : List Weights
  snd : List Weights

def gridTest (T U : List Block) (v : Exhibit) : Bool :=
  importsAll T (swaps v.moves) ((0,0,1)::(1,1,4)::grid) v.fst &&
  importsAll U (swaps v.moves) ((0,0,7)::(1,1,5)::grid) v.snd

lemma use_grid (s : Side m a) (z : Side l b)
    (h : Holds a T) (k : Holds b U) {v : Exhibit} (te : gridTest T U v = true) :
    special (a ∘ swaps v.moves) (b ∘ swaps v.moves) := by
  simp only [gridTest,Bool.and_eq_true] at te
  have ha := use_imports s h te.1
  have hb := use_imports z k te.2
  exact ⟨fun t m => ha _ (.tail _ (.tail _ m)),fun t m => hb _ (.tail _ (.tail _ m)),
    ha _ (.head _),ha _ (.tail _ (.head _)),hb _ (.head _),hb _ (.tail _ (.head _))⟩

def labelTest (j : Kind) (T U : List Block) (v : Exhibit) : Bool :=
  importsAll T (swaps v.moves) (extraRows (additions j).1) v.fst &&
  importsAll U (swaps v.moves) (extraRows (additions j).2) v.snd

lemma use_labels (s : Side m a) (z : Side l b)
    (h : Holds a T) (k : Holds b U) {j : Kind} {v : Exhibit}
    (te : labelTest j T U v = true) :
    embedded j (a ∘ swaps v.moves) (b ∘ swaps v.moves) := by
  simp only [labelTest,Bool.and_eq_true] at te
  exact ⟨use_imports s h te.1,use_imports z k te.2⟩

inductive Reject
  | equal (e : Pair) (w : Weights)
  | extra (t : Block) (w : Weights)
  | four (v : Quad)

def sideTest (base T : List Block) : Reject → Bool
  | .equal e w => e.1 != e.2 && proves T w (minusRow e)
  | .extra t w => increasing t && !(base.contains t) && proves T w (tripleRow t)
  | .four v => fourTest T v

lemma inc_mem {t : Block} (h : increasing t = true) : t ∈ ordered := by
  obtain ⟨i,j,k⟩ := t
  exact mem_ord.mpr (by simpa [increasing] using h)

lemma reject_side (s : Side m a) (ext : Exact a U)
    (h : Holds a T) {c : Reject} (te : sideTest U T c = true) : False := by
  cases c with
  | equal e w =>
    simp only [sideTest,Bool.and_eq_true,bne_iff_ne] at te
    exact collision s h te.1 te.2
  | extra t w =>
    simp only [sideTest,Bool.and_eq_true,Bool.not_eq_true'] at te
    have miss : t ∉ U := by simpa using te.1.2
    exact miss (ext.2 _ (inc_mem te.1.1) (triple_proved s h te.2))
  | four v => exact four_impossible s h te

end GreenNine
end

/- ## 6. Soundness of the branches for a fixed triple set -/

noncomputable section
open Finset

namespace GreenNine

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}
variable {U V : List Block}

inductive Tree where
  | left (c : Reject)
  | right (c : Reject)
  | hit (j : Kind) (swap : Bool) (x : Exhibit) (u v : Period)
  | pattern (swap : Bool) (x : Exhibit)
  | split (e : Pair) (p q r s : Tree)

def flag (i j : Ix) : Block := (i,i,j)

def checkTree (T : List Block) : Tree → List Block → List Block → Bool
  | .left c,U,_ => sideTest T U c
  | .right c,_,V => sideTest T V c
  | .hit j false x u v,U,V =>
    labelTest j U V x && u.size == (sizes j).1 && v.size == (sizes j).2 &&
    periodTest U u && periodTest V v
  | .hit j true x u v,U,V =>
    labelTest j V U x && u.size == (sizes j).1 && v.size == (sizes j).2 &&
    periodTest V u && periodTest U v
  | .pattern true x,U,V => gridTest V U x
  | .pattern false x,U,V => gridTest U V x
  | .split (i,j) p q r s,U,V =>
    decide (i < j) && !((T.flatMap covers).contains (key i j)) &&
    checkTree T p (U ++ [flag i j]) V && checkTree T q (U ++ [flag j i]) V &&
    checkTree T r U (V ++ [flag i j]) && checkTree T s U (V ++ [flag j i])

lemma tree_sound (e : Bad m l a b) (ha : Exact a T) (hb : Exact b T)
    (u : Holds a U) (v : Holds b V) {t : Tree} (test : checkTree T t U V = true) : False := by
  induction t generalizing U V with
  | left c => exact reject_side e.first ha u test
  | right c => exact reject_side e.second hb v test
  | hit j swap x p q =>
    apply e.forb
    refine ⟨j,?_⟩
    cases swap <;> simp only [checkTree,Bool.and_eq_true,beq_iff_eq] at test
    · obtain ⟨⟨⟨⟨b0,d⟩,f⟩,hp⟩,hq⟩ := test
      exact .inl ⟨d ▸ period_sound e.first u hp,f ▸ period_sound e.second v hq,
        swaps x.moves,use_labels e.first e.second u v b0⟩
    · obtain ⟨⟨⟨⟨b0,d⟩,f⟩,hp⟩,hq⟩ := test
      exact .inr ⟨d ▸ period_sound e.second v hp,f ▸ period_sound e.first u hq,
        swaps x.moves,use_labels e.second e.first v u b0⟩
  | pattern swap x =>
    cases swap
    · exact e.geo ⟨swaps x.moves,.inl (use_grid e.first e.second u v test)⟩
    · exact e.geo ⟨swaps x.moves,.inr (use_grid e.second e.first v u test)⟩
  | split z _ _ _ _ ip iq ir is' =>
    obtain ⟨i,j⟩ := z
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
    obtain ⟨⟨⟨⟨⟨lt,miss⟩,p⟩,q⟩,r⟩,s⟩ := test
    have absent : key i j ∉ lineEdges T := by simpa [lineEdges] using miss
    rcases alternatives e.toRules ha lt absent with c|c|c|c
    · exact ip (u.appendLine (t:=flag i j) c) v p
    · exact iq (u.appendLine (t:=flag j i) c) v q
    · exact ir u (v.appendLine (t:=flag i j) c) r
    · exact is' u (v.appendLine (t:=flag j i) c) s

def ExactBan (T : List Block) : Prop :=
  ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] {m l : ℕ} {a : Ix → A} {b : Ix → B},
    Bad m l a b → Exact a T → False

def runTree (T : List Block) (t : Tree) : Bool :=
  T.all increasing && checkTree T t T T

theorem verified {t : Tree} (test : runTree T t = true) : ExactBan T := by
  intro A B _ _ m l a b e ex
  simp only [runTree,Bool.and_eq_true,List.all_eq_true] at test
  have eb := e.toRules.mirror ex test.1
  exact tree_sound e ex eb ex.1 eb.1 test.2

theorem small_system (h : T.length < 6) : ExactBan T := by
  intro A B _ _ m l a b e ex
  exact h.not_ge (six e.toRules ex)

end GreenNine
end

/- ## 7. All eleven final triple systems -/

noncomputable section
open Finset

namespace GreenNine

def exactSet0 : List Block := [(0,1,2),(0,3,8),(1,4,7),(2,5,6),(3,4,6),(5,7,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree0 : Tree :=
  (.split (0,4)
    (.split (0,5)
      (.left (.equal (1,8) [(-1,0),(1,1),(1,3),(1,5),(-1,7),(1,8)]))
      (.left (.extra (1,3,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(1,8)]))
      (.split (0,6)
        (.left (.equal (4,6) [(1,7),(-1,8)]))
        (.split (2,3)
          (.left (.equal (5,7) [(1,0),(1,1),(-1,2),(-2,3),(1,5),(-1,8),(-1,9)]))
          (.left (.equal (4,7) [(1,1),(-1,3),(2,5),(-1,8),(-1,9)]))
          (.right (.extra (1,6,8) [(1,0),(1,1),(-1,3),(-1,7),(-1,8)]))
          (.split (1,3)
            (.left (.equal (2,5) [(-1,0),(2,1),(1,2),(1,3),(1,5),(-1,7),(-1,9)]))
            (.left (.equal (5,8) [(1,0),(-1,1),(-2,2),(-1,3),(-1,5),(1,7),(1,9)]))
            (.split (1,6)
              (.left (.equal (5,7) [(1,0),(-1,1),(-1,2),(-2,3),(1,7),(-1,8),(1,9)]))
              (.left (.equal (0,1) [(1,8),(-1,9)]))
              (.right (.equal (0,7) [(1,1),(-1,3),(1,5),(-1,8),(1,9),(-1,10)]))
              (.right (.equal (5,7) [(1,0),(-1,2),(-2,3),(1,5),(-1,8),(1,9),(-1,10)])))
            (.right (.equal (1,2) [(-1,8),(1,9)]))))
        (.right (.equal (5,6) [(1,7),(-1,8)]))
        (.split (2,3)
          (.split (1,8)
            (.left (.equal (0,4) [(2,1),(1,2),(-1,7),(-1,8),(-1,9)]))
            (.left (.extra (2,4,8) [(-1,1),(-1,2),(1,7),(1,8),(1,9)]))
            (.split (0,7)
              (.left (.equal (4,7) [(1,7),(-1,9)]))
              (.split (4,5)
                (.left (.equal (0,2) [(-1,0),(2,1),(1,2),(-1,3),(1,5),(-1,7),(-1,8),(1,9),(1,10)]))
                (.left (.equal (3,8) [(-2,0),(2,1),(1,2),(2,5),(-1,7),(1,9),(1,10)]))
                (.right (.equal (3,8) [(-1,2),(2,5),(1,7),(-1,8),(-1,10)]))
                (.right (.equal (0,1) [(-1,0),(1,1),(2,2),(1,3),(-1,5),(-1,7),(1,8),(-1,9),(1,10)])))
              (.right (.equal (0,3) [(-1,0),(1,1),(3,2),(4,3),(-3,5),(1,7),(2,8),(-2,9),(-3,10)]))
              (.right (.equal (0,3) [(1,2),(2,3),(-2,5),(1,8),(-1,9),(-1,10)])))
            (.right (.extra (2,3,7) [(1,0),(1,2),(-1,5),(-1,7),(-1,9)])))
          (.left (.extra (1,6,8) [(1,1),(1,2),(1,5),(-1,7),(-1,8)]))
          (.right (.equal (5,7) [(1,0),(1,1),(-1,2),(-2,3),(1,5),(-1,8),(-1,9)]))
          (.right (.equal (4,7) [(1,1),(-1,3),(2,5),(-1,8),(-1,9)]))))
      (.split (4,5)
        (.left (.extra (0,6,7) [(1,0),(-1,1),(-1,2),(1,7),(-1,8)]))
        (.split (1,5)
          (.left (.equal (2,6) [(-1,0),(2,1),(1,2),(1,3),(-1,7),(1,8),(-1,9)]))
          (.left (.equal (0,2) [(-1,1),(1,7),(-1,8),(1,9)]))
          (.split (0,7)
            (.left (.equal (4,7) [(1,7),(-1,9)]))
            (.left (.equal (3,8) [(-2,0),(2,1),(1,2),(2,5),(-1,7),(1,8),(1,9)]))
            (.right (.equal (4,6) [(-1,0),(1,1),(1,2),(2,3),(1,7),(-1,8),(-1,9)]))
            (.right (.extra (2,4,8) [(1,0),(1,3),(-1,5),(-1,8),(-1,9)])))
          (.right (.equal (0,1) [(1,7),(-1,8)])))
        (.right (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(-1,7),(1,8)]))
        (.right (.equal (0,4) [(1,7),(-1,8)]))))
    (.split (1,3)
      (.left (.equal (5,7) [(1,0),(-1,1),(-1,2),(-2,3),(-1,5),(1,7),(1,8)]))
      (.left (.equal (5,6) [(1,0),(-1,1),(-1,2),(-1,3),(-2,5),(1,7),(1,8)]))
      (.split (1,5)
        (.split (2,4)
          (.left (.extra (0,6,7) [(1,0),(1,1),(-1,2),(-1,8),(-1,9)]))
          (.left (.equal (0,2) [(1,7),(-1,9)]))
          (.split (0,5)
            (.left (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.left (.equal (7,8) [(-1,0),(1,1),(2,3),(1,5),(-1,7),(-1,8),(1,9)]))
            (.right (.equal (5,6) [(-2,1),(-1,5),(1,7),(1,8),(1,9)]))
            (.split (4,5)
              (.left (.equal (0,5) [(1,7),(-1,9)]))
              (.left (.equal (1,3) [(1,0),(-1,1),(-1,2),(-1,3),(-1,5),(1,7),(1,8),(-1,9)]))
              (.right (.equal (1,3) [(1,0),(1,1),(-1,2),(-1,3),(-1,5),(-1,8),(-1,9),(1,10)]))
              (.right (.equal (0,3) [(2,1),(-1,7),(-1,8),(-1,9),(1,10)]))))
          (.right (.extra (0,6,7) [(1,1),(1,3),(1,5),(-1,7),(-1,8)])))
        (.split (3,5)
          (.left (.extra (2,3,7) [(1,0),(-1,2),(-1,5),(-1,8),(1,9)]))
          (.left (.equal (1,3) [(1,8),(-1,9)]))
          (.right (.extra (1,6,8) [(1,0),(-1,1),(-1,3),(1,7),(-1,8)]))
          (.split (0,5)
            (.left (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.left (.equal (0,1) [(-1,8),(1,9)]))
            (.right (.equal (2,6) [(-1,0),(2,1),(1,2),(1,3),(-1,7),(1,8),(-1,9)]))
            (.right (.equal (0,3) [(-1,8),(1,9)]))))
        (.right (.equal (0,7) [(-1,0),(1,1),(1,2),(1,5),(-1,7),(1,8)]))
        (.right (.extra (0,4,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(1,8)])))
      (.split (3,5)
        (.split (4,8)
          (.left (.equal (0,8) [(1,7),(-1,9)]))
          (.left (.extra (0,6,7) [(1,0),(-1,1),(1,2),(-1,8),(-1,9)]))
          (.right (.extra (0,6,7) [(1,2),(1,3),(1,5),(-1,7),(-1,8)]))
          (.split (0,5)
            (.left (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.left (.equal (2,6) [(1,0),(-1,2),(-1,3),(-2,5),(1,7),(1,8),(-1,9)]))
            (.right (.equal (5,7) [(-2,2),(-1,3),(1,7),(1,8),(1,9)]))
            (.split (4,5)
              (.left (.equal (0,5) [(1,7),(-1,9)]))
              (.left (.equal (1,3) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(-1,8),(1,9)]))
              (.right (.equal (1,3) [(-1,0),(1,1),(-1,2),(1,3),(1,5),(1,8),(1,9),(-1,10)]))
              (.right (.equal (0,1) [(2,2),(-1,7),(-1,8),(-1,9),(1,10)])))))
        (.split (1,5)
          (.left (.extra (1,6,8) [(1,0),(-1,1),(-1,3),(-1,8),(1,9)]))
          (.left (.equal (1,3) [(-1,8),(1,9)]))
          (.right (.extra (2,3,7) [(1,0),(-1,2),(-1,5),(1,7),(-1,8)]))
          (.split (0,5)
            (.left (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.left (.equal (0,3) [(-1,8),(1,9)]))
            (.right (.equal (7,8) [(1,0),(-1,1),(-2,2),(-1,5),(1,7),(-1,8),(1,9)]))
            (.right (.equal (0,1) [(-1,8),(1,9)]))))
        (.right (.equal (0,6) [(-1,0),(1,1),(1,2),(1,3),(-1,7),(1,8)]))
        (.right (.extra (0,4,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(1,8)]))))
    (.split (0,5)
      (.split (0,6)
        (.left (.equal (5,6) [(1,7),(-1,8)]))
        (.split (2,3)
          (.left (.equal (5,7) [(1,0),(1,1),(-1,2),(-2,3),(1,5),(-1,8),(-1,9)]))
          (.left (.equal (4,7) [(1,1),(-1,3),(2,5),(-1,8),(-1,9)]))
          (.split (1,8)
            (.split (0,7)
              (.left (.equal (0,3) [(-1,0),(1,1),(3,2),(4,3),(-3,5),(1,7),(2,8),(-2,9),(-3,10)]))
              (.left (.equal (0,3) [(1,2),(2,3),(-2,5),(1,8),(-1,9),(-1,10)]))
              (.right (.equal (4,7) [(1,7),(-1,9)]))
              (.split (4,5)
                (.left (.equal (3,8) [(-1,2),(2,5),(1,7),(-1,8),(-1,10)]))
                (.left (.equal (0,1) [(-1,0),(1,1),(2,2),(1,3),(-1,5),(-1,7),(1,8),(-1,9),(1,10)]))
                (.right (.equal (0,2) [(-1,0),(2,1),(1,2),(-1,3),(1,5),(-1,7),(-1,8),(1,9),(1,10)]))
                (.right (.equal (3,8) [(-2,0),(2,1),(1,2),(2,5),(-1,7),(1,9),(1,10)]))))
            (.left (.extra (2,3,7) [(1,0),(1,2),(-1,5),(-1,7),(-1,9)]))
            (.right (.equal (0,4) [(2,1),(1,2),(-1,7),(-1,8),(-1,9)]))
            (.right (.extra (2,4,8) [(-1,1),(-1,2),(1,7),(1,8),(1,9)])))
          (.right (.extra (1,6,8) [(1,1),(1,2),(1,5),(-1,7),(-1,8)])))
        (.right (.equal (4,6) [(1,7),(-1,8)]))
        (.split (2,3)
          (.left (.extra (1,6,8) [(1,0),(1,1),(-1,3),(-1,7),(-1,8)]))
          (.split (1,3)
            (.split (1,6)
              (.left (.equal (0,7) [(1,1),(-1,3),(1,5),(-1,8),(1,9),(-1,10)]))
              (.left (.equal (5,7) [(1,0),(-1,2),(-2,3),(1,5),(-1,8),(1,9),(-1,10)]))
              (.right (.equal (5,7) [(1,0),(-1,1),(-1,2),(-2,3),(1,7),(-1,8),(1,9)]))
              (.right (.equal (0,1) [(1,8),(-1,9)])))
            (.left (.equal (1,2) [(-1,8),(1,9)]))
            (.right (.equal (2,5) [(-1,0),(2,1),(1,2),(1,3),(1,5),(-1,7),(-1,9)]))
            (.right (.equal (5,8) [(1,0),(-1,1),(-2,2),(-1,3),(-1,5),(1,7),(1,9)])))
          (.right (.equal (5,7) [(1,0),(1,1),(-1,2),(-2,3),(1,5),(-1,8),(-1,9)]))
          (.right (.equal (4,7) [(1,1),(-1,3),(2,5),(-1,8),(-1,9)]))))
      (.split (4,5)
        (.left (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(-1,7),(1,8)]))
        (.left (.equal (0,4) [(1,7),(-1,8)]))
        (.right (.extra (0,6,7) [(1,0),(-1,1),(-1,2),(1,7),(-1,8)]))
        (.split (1,5)
          (.split (0,7)
            (.left (.equal (4,6) [(-1,0),(1,1),(1,2),(2,3),(1,7),(-1,8),(-1,9)]))
            (.left (.extra (2,4,8) [(1,0),(1,3),(-1,5),(-1,8),(-1,9)]))
            (.right (.equal (4,7) [(1,7),(-1,9)]))
            (.right (.equal (3,8) [(-2,0),(2,1),(1,2),(2,5),(-1,7),(1,8),(1,9)])))
          (.left (.equal (0,1) [(1,7),(-1,8)]))
          (.right (.equal (2,6) [(-1,0),(2,1),(1,2),(1,3),(-1,7),(1,8),(-1,9)]))
          (.right (.equal (0,2) [(-1,1),(1,7),(-1,8),(1,9)]))))
      (.right (.equal (1,8) [(-1,0),(1,1),(1,3),(1,5),(-1,7),(1,8)]))
      (.right (.extra (1,3,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(1,8)])))
    (.split (1,3)
      (.split (1,5)
        (.left (.equal (0,7) [(-1,0),(1,1),(1,2),(1,5),(-1,7),(1,8)]))
        (.left (.extra (0,4,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(1,8)]))
        (.split (2,4)
          (.split (0,5)
            (.left (.equal (5,6) [(-2,1),(-1,5),(1,7),(1,8),(1,9)]))
            (.split (4,5)
              (.left (.equal (1,3) [(1,0),(1,1),(-1,2),(-1,3),(-1,5),(-1,8),(-1,9),(1,10)]))
              (.left (.equal (0,3) [(2,1),(-1,7),(-1,8),(-1,9),(1,10)]))
              (.right (.equal (0,5) [(1,7),(-1,9)]))
              (.right (.equal (1,3) [(1,0),(-1,1),(-1,2),(-1,3),(-1,5),(1,7),(1,8),(-1,9)])))
            (.right (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.right (.equal (7,8) [(-1,0),(1,1),(2,3),(1,5),(-1,7),(-1,8),(1,9)])))
          (.left (.extra (0,6,7) [(1,1),(1,3),(1,5),(-1,7),(-1,8)]))
          (.right (.extra (0,6,7) [(1,0),(1,1),(-1,2),(-1,8),(-1,9)]))
          (.right (.equal (0,2) [(1,7),(-1,9)])))
        (.split (3,5)
          (.left (.extra (1,6,8) [(1,0),(-1,1),(-1,3),(1,7),(-1,8)]))
          (.split (0,5)
            (.left (.equal (2,6) [(-1,0),(2,1),(1,2),(1,3),(-1,7),(1,8),(-1,9)]))
            (.left (.equal (0,3) [(-1,8),(1,9)]))
            (.right (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.right (.equal (0,1) [(-1,8),(1,9)])))
          (.right (.extra (2,3,7) [(1,0),(-1,2),(-1,5),(-1,8),(1,9)]))
          (.right (.equal (1,3) [(1,8),(-1,9)]))))
      (.split (3,5)
        (.left (.equal (0,6) [(-1,0),(1,1),(1,2),(1,3),(-1,7),(1,8)]))
        (.left (.extra (0,4,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(1,8)]))
        (.split (4,8)
          (.left (.extra (0,6,7) [(1,2),(1,3),(1,5),(-1,7),(-1,8)]))
          (.split (0,5)
            (.left (.equal (5,7) [(-2,2),(-1,3),(1,7),(1,8),(1,9)]))
            (.split (4,5)
              (.left (.equal (1,3) [(-1,0),(1,1),(-1,2),(1,3),(1,5),(1,8),(1,9),(-1,10)]))
              (.left (.equal (0,1) [(2,2),(-1,7),(-1,8),(-1,9),(1,10)]))
              (.right (.equal (0,5) [(1,7),(-1,9)]))
              (.right (.equal (1,3) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7),(-1,8),(1,9)])))
            (.right (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.right (.equal (2,6) [(1,0),(-1,2),(-1,3),(-2,5),(1,7),(1,8),(-1,9)])))
          (.right (.equal (0,8) [(1,7),(-1,9)]))
          (.right (.extra (0,6,7) [(1,0),(-1,1),(1,2),(-1,8),(-1,9)])))
        (.split (1,5)
          (.left (.extra (2,3,7) [(1,0),(-1,2),(-1,5),(1,7),(-1,8)]))
          (.split (0,5)
            (.left (.equal (7,8) [(1,0),(-1,1),(-2,2),(-1,5),(1,7),(-1,8),(1,9)]))
            (.left (.equal (0,1) [(-1,8),(1,9)]))
            (.right (.extra (2,4,8) [(1,0),(-1,3),(-1,5),(1,7),(-1,9)]))
            (.right (.equal (0,3) [(-1,8),(1,9)])))
          (.right (.extra (1,6,8) [(1,0),(-1,1),(-1,3),(-1,8),(1,9)]))
          (.right (.equal (1,3) [(-1,8),(1,9)]))))
      (.right (.equal (5,7) [(1,0),(-1,1),(-1,2),(-2,3),(-1,5),(1,7),(1,8)]))
      (.right (.equal (5,6) [(1,0),(-1,1),(-1,2),(-1,3),(-2,5),(1,7),(1,8)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert0 : ExactBan exactSet0 := by
  apply verified (t:=exactTree0)
  decide +kernel

def exactSet1 : List Block := [(0,1,4),(1,5,6),(2,4,6),(2,5,8),(3,4,5),(3,6,7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree1 : Tree :=
  (.split (0,2)
    (.split (0,3)
      (.left (.equal (2,3) [(1,7),(-1,8)]))
      (.left (.extra (0,5,7) [(1,0),(-1,1),(-1,3),(-1,4),(1,5),(1,7),(-1,8)]))
      (.split (0,5)
        (.left (.equal (1,4) [(1,2),(-1,3),(1,7),(-1,8)]))
        (.left (.equal (2,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)]))
        (.right (.equal (1,7) [(-1,0),(1,1),(1,2),(1,4),(1,7),(-1,8)]))
        (.right (.equal (3,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)])))
      (.split (0,6)
        (.left (.equal (1,8) [(1,2),(-1,4),(1,7),(-1,8)]))
        (.left (.equal (2,8) [(-1,1),(1,2),(1,3),(-1,4),(1,7),(-1,8)]))
        (.split (0,5)
          (.left (.equal (1,4) [(1,2),(-1,3),(1,7),(-1,8)]))
          (.left (.equal (2,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)]))
          (.right (.equal (2,3) [(1,3),(-1,5),(-1,8),(1,9)]))
          (.right (.equal (2,4) [(1,3),(-2,5),(1,7),(-1,8),(1,9)])))
        (.right (.extra (1,2,3) [(1,2),(1,3),(-1,5),(1,7),(-1,8)]))))
    (.split (0,3)
      (.left (.extra (0,6,8) [(1,3),(1,4),(-1,5),(-1,7),(1,8)]))
      (.left (.equal (7,8) [(1,0),(-1,1),(-1,3),(-2,4),(1,5),(1,7),(-1,8)]))
      (.split (0,5)
        (.split (0,6)
          (.left (.equal (2,3) [(1,3),(-1,5),(1,8),(-1,9)]))
          (.left (.equal (2,7) [(-1,0),(1,1),(-1,3),(1,4),(1,5),(1,7),(-1,8),(1,9)]))
          (.right (.equal (1,4) [(1,2),(-1,5),(1,7),(-1,8)]))
          (.right (.equal (2,4) [(-1,1),(1,2),(1,3),(-1,5),(1,7),(-1,8)])))
        (.left (.extra (1,2,3) [(1,2),(-1,3),(1,5),(1,7),(-1,8)]))
        (.right (.equal (1,7) [(-1,0),(1,1),(1,2),(1,4),(1,7),(-1,8)]))
        (.right (.equal (3,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)])))
      (.split (2,3)
        (.left (.equal (0,3) [(1,7),(-1,8)]))
        (.left (.extra (0,5,7) [(1,0),(-1,1),(-1,3),(-1,4),(1,5),(1,7),(-1,8)]))
        (.right (.extra (0,6,8) [(1,3),(1,4),(-1,5),(1,7),(-1,8)]))
        (.right (.equal (0,2) [(1,7),(-1,8)]))))
    (.split (0,3)
      (.split (0,5)
        (.left (.equal (1,7) [(-1,0),(1,1),(1,2),(1,4),(1,7),(-1,8)]))
        (.left (.equal (3,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)]))
        (.right (.equal (1,4) [(1,2),(-1,3),(1,7),(-1,8)]))
        (.right (.equal (2,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)])))
      (.split (0,6)
        (.split (0,5)
          (.left (.equal (2,3) [(1,3),(-1,5),(-1,8),(1,9)]))
          (.left (.equal (2,4) [(1,3),(-2,5),(1,7),(-1,8),(1,9)]))
          (.right (.equal (1,4) [(1,2),(-1,3),(1,7),(-1,8)]))
          (.right (.equal (2,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)])))
        (.left (.extra (1,2,3) [(1,2),(1,3),(-1,5),(1,7),(-1,8)]))
        (.right (.equal (1,8) [(1,2),(-1,4),(1,7),(-1,8)]))
        (.right (.equal (2,8) [(-1,1),(1,2),(1,3),(-1,4),(1,7),(-1,8)])))
      (.right (.equal (2,3) [(1,7),(-1,8)]))
      (.right (.extra (0,5,7) [(1,0),(-1,1),(-1,3),(-1,4),(1,5),(1,7),(-1,8)])))
    (.split (0,3)
      (.split (0,5)
        (.left (.equal (1,7) [(-1,0),(1,1),(1,2),(1,4),(1,7),(-1,8)]))
        (.left (.equal (3,7) [(-1,0),(1,2),(1,4),(1,5),(1,7),(-1,8)]))
        (.split (0,6)
          (.left (.equal (1,4) [(1,2),(-1,5),(1,7),(-1,8)]))
          (.left (.equal (2,4) [(-1,1),(1,2),(1,3),(-1,5),(1,7),(-1,8)]))
          (.right (.equal (2,3) [(1,3),(-1,5),(1,8),(-1,9)]))
          (.right (.equal (2,7) [(-1,0),(1,1),(-1,3),(1,4),(1,5),(1,7),(-1,8),(1,9)])))
        (.right (.extra (1,2,3) [(1,2),(-1,3),(1,5),(1,7),(-1,8)])))
      (.split (2,3)
        (.left (.extra (0,6,8) [(1,3),(1,4),(-1,5),(1,7),(-1,8)]))
        (.left (.equal (0,2) [(1,7),(-1,8)]))
        (.right (.equal (0,3) [(1,7),(-1,8)]))
        (.right (.extra (0,5,7) [(1,0),(-1,1),(-1,3),(-1,4),(1,5),(1,7),(-1,8)])))
      (.right (.extra (0,6,8) [(1,3),(1,4),(-1,5),(-1,7),(1,8)]))
      (.right (.equal (7,8) [(1,0),(-1,1),(-1,3),(-2,4),(1,5),(1,7),(-1,8)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert1 : ExactBan exactSet1 := by
  apply verified (t:=exactTree1)
  decide +kernel

def exactSet2 : List Block := [(0,5,6),(1,2,8),(1,3,5),(2,5,7),(3,4,7),(4,5,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree2 : Tree :=
  (.split (0,1)
    (.split (0,4)
      (.left (.equal (1,4) [(1,7),(-1,8)]))
      (.left (.extra (0,7,8) [(1,0),(-1,1),(-1,2),(-1,3),(1,6),(1,7),(-1,8)]))
      (.split (0,2)
        (.left (.equal (1,2) [(1,7),(-1,8)]))
        (.split (0,3)
          (.left (.equal (1,3) [(1,7),(-1,9)]))
          (.left (.equal (4,8) [(1,0),(-1,1),(-2,2),(1,3),(-1,4),(1,8),(-1,9)]))
          (.right (.equal (1,8) [(1,3),(-1,6),(1,7),(-1,8)]))
          (.split (1,7)
            (.left (.equal (0,4) [(1,2),(1,4),(-1,6),(1,7),(-1,8),(-1,9)]))
            (.left (.equal (0,1) [(2,0),(-2,1),(-2,3),(4,4),(-2,6),(2,7),(-3,8),(-3,9)]))
            (.right (.equal (0,2) [(-1,0),(1,1),(-1,3),(1,6),(1,8),(1,9)]))
            (.right (.extra (0,7,8) [(-1,0),(1,1),(1,2),(-1,3),(1,6),(1,8),(1,9)]))))
        (.right (.equal (1,3) [(-1,0),(1,1),(2,2),(1,4),(-1,6),(2,7),(-2,8)]))
        (.right (.extra (0,1,7) [(1,2),(1,4),(-1,6),(1,7),(-1,8)])))
      (.split (0,2)
        (.left (.equal (1,2) [(1,7),(-1,8)]))
        (.split (2,4)
          (.left (.equal (0,4) [(1,8),(-1,9)]))
          (.left (.extra (0,3,8) [(1,0),(-1,1),(-1,2),(-1,4),(1,6),(1,8),(-1,9)]))
          (.right (.extra (0,1,7) [(1,2),(1,4),(-1,6),(1,7),(-1,8)]))
          (.right (.equal (0,2) [(1,7),(-1,8)])))
        (.right (.extra (0,3,8) [(1,0),(-1,1),(-1,2),(-1,4),(1,6),(-1,7),(1,8)]))
        (.right (.equal (1,3) [(-1,0),(1,1),(2,2),(1,4),(-1,6),(1,7),(-1,8)]))))
    (.split (0,4)
      (.left (.extra (0,2,3) [(1,2),(1,3),(-1,6),(-1,7),(1,8)]))
      (.left (.equal (2,7) [(-1,0),(1,1),(2,2),(1,3),(-1,6),(-1,7),(1,8)]))
      (.split (0,7)
        (.left (.extra (0,3,8) [(1,2),(1,3),(-1,4),(-1,7),(1,8)]))
        (.left (.equal (4,8) [(1,0),(-1,1),(-2,2),(-1,3),(1,4),(1,7),(-1,8)]))
        (.right (.equal (2,8) [(1,4),(-1,6),(1,7),(-1,8)]))
        (.split (1,7)
          (.left (.equal (0,7) [(1,7),(-1,8)]))
          (.left (.extra (0,2,4) [(1,0),(-1,1),(-1,2),(-1,3),(1,4),(1,7),(-1,8)]))
          (.right (.extra (0,3,8) [(1,2),(1,3),(-1,4),(1,8),(-1,9)]))
          (.right (.equal (0,1) [(1,8),(-1,9)]))))
      (.split (1,4)
        (.left (.equal (0,4) [(1,7),(-1,8)]))
        (.left (.extra (0,7,8) [(1,0),(-1,1),(-1,2),(-1,3),(1,6),(1,7),(-1,8)]))
        (.right (.extra (0,2,3) [(1,2),(1,3),(-1,6),(1,7),(-1,8)]))
        (.right (.equal (0,1) [(1,7),(-1,8)]))))
    (.split (0,4)
      (.split (0,2)
        (.left (.equal (1,3) [(-1,0),(1,1),(2,2),(1,4),(-1,6),(2,7),(-2,8)]))
        (.left (.extra (0,1,7) [(1,2),(1,4),(-1,6),(1,7),(-1,8)]))
        (.right (.equal (1,2) [(1,7),(-1,8)]))
        (.split (0,3)
          (.left (.equal (1,8) [(1,3),(-1,6),(1,7),(-1,8)]))
          (.split (1,7)
            (.left (.equal (0,2) [(-1,0),(1,1),(-1,3),(1,6),(1,8),(1,9)]))
            (.left (.extra (0,7,8) [(-1,0),(1,1),(1,2),(-1,3),(1,6),(1,8),(1,9)]))
            (.right (.equal (0,4) [(1,2),(1,4),(-1,6),(1,7),(-1,8),(-1,9)]))
            (.right (.equal (0,1) [(2,0),(-2,1),(-2,3),(4,4),(-2,6),(2,7),(-3,8),(-3,9)])))
          (.right (.equal (1,3) [(1,7),(-1,9)]))
          (.right (.equal (4,8) [(1,0),(-1,1),(-2,2),(1,3),(-1,4),(1,8),(-1,9)]))))
      (.split (0,2)
        (.left (.extra (0,3,8) [(1,0),(-1,1),(-1,2),(-1,4),(1,6),(-1,7),(1,8)]))
        (.left (.equal (1,3) [(-1,0),(1,1),(2,2),(1,4),(-1,6),(1,7),(-1,8)]))
        (.right (.equal (1,2) [(1,7),(-1,8)]))
        (.split (2,4)
          (.left (.extra (0,1,7) [(1,2),(1,4),(-1,6),(1,7),(-1,8)]))
          (.left (.equal (0,2) [(1,7),(-1,8)]))
          (.right (.equal (0,4) [(1,8),(-1,9)]))
          (.right (.extra (0,3,8) [(1,0),(-1,1),(-1,2),(-1,4),(1,6),(1,8),(-1,9)]))))
      (.right (.equal (1,4) [(1,7),(-1,8)]))
      (.right (.extra (0,7,8) [(1,0),(-1,1),(-1,2),(-1,3),(1,6),(1,7),(-1,8)])))
    (.split (0,4)
      (.split (0,7)
        (.left (.equal (2,8) [(1,4),(-1,6),(1,7),(-1,8)]))
        (.split (1,7)
          (.left (.extra (0,3,8) [(1,2),(1,3),(-1,4),(1,8),(-1,9)]))
          (.left (.equal (0,1) [(1,8),(-1,9)]))
          (.right (.equal (0,7) [(1,7),(-1,8)]))
          (.right (.extra (0,2,4) [(1,0),(-1,1),(-1,2),(-1,3),(1,4),(1,7),(-1,8)])))
        (.right (.extra (0,3,8) [(1,2),(1,3),(-1,4),(-1,7),(1,8)]))
        (.right (.equal (4,8) [(1,0),(-1,1),(-2,2),(-1,3),(1,4),(1,7),(-1,8)])))
      (.split (1,4)
        (.left (.extra (0,2,3) [(1,2),(1,3),(-1,6),(1,7),(-1,8)]))
        (.left (.equal (0,1) [(1,7),(-1,8)]))
        (.right (.equal (0,4) [(1,7),(-1,8)]))
        (.right (.extra (0,7,8) [(1,0),(-1,1),(-1,2),(-1,3),(1,6),(1,7),(-1,8)])))
      (.right (.extra (0,2,3) [(1,2),(1,3),(-1,6),(-1,7),(1,8)]))
      (.right (.equal (2,7) [(-1,0),(1,1),(2,2),(1,3),(-1,6),(-1,7),(1,8)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert2 : ExactBan exactSet2 := by
  apply verified (t:=exactTree2)
  decide +kernel

def exactSet3 : List Block := [(2,3,4),(2,5,8),(3,5,6),(3,7,8),(4,5,7),(4,6,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree3 : Tree :=
  (.split (0,1)
    (.split (0,2)
      (.left (.equal (1,2) [(1,7),(-1,8)]))
      (.left (.equal (0,1) [(-2,0),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8)]))
      (.split (0,6)
        (.left (.equal (1,6) [(1,7),(-1,8)]))
        (.left (.equal (0,1) [(-2,0),(1,1),(1,2),(1,4),(1,5),(1,7),(1,8)]))
        (.right (.equal (2,6) [(1,7),(-1,8)]))
        (.right (.equal (0,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)])))
      (.split (2,6)
        (.left (.equal (1,6) [(2,0),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-1,8)]))
        (.left (.equal (1,2) [(2,0),(-1,1),(-1,2),(-1,4),(-1,5),(-1,7),(-1,8)]))
        (.right (.equal (0,6) [(1,7),(-1,8)]))
        (.right (.equal (0,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)]))))
    (.split (1,2)
      (.left (.equal (0,2) [(1,7),(-1,8)]))
      (.left (.equal (0,1) [(2,0),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-1,8)]))
      (.split (1,6)
        (.left (.equal (0,6) [(1,7),(-1,8)]))
        (.left (.equal (0,1) [(2,0),(-1,1),(-1,2),(-1,4),(-1,5),(-1,7),(-1,8)]))
        (.right (.equal (2,6) [(1,7),(-1,8)]))
        (.right (.equal (1,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)])))
      (.split (2,6)
        (.left (.equal (0,6) [(2,0),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-1,8)]))
        (.left (.equal (0,2) [(2,0),(-1,1),(-1,2),(-1,4),(-1,5),(-1,7),(-1,8)]))
        (.right (.equal (1,6) [(1,7),(-1,8)]))
        (.right (.equal (1,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)]))))
    (.split (0,2)
      (.split (0,6)
        (.left (.equal (2,6) [(1,7),(-1,8)]))
        (.left (.equal (0,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)]))
        (.right (.equal (1,6) [(1,7),(-1,8)]))
        (.right (.equal (0,1) [(-2,0),(1,1),(1,2),(1,4),(1,5),(1,7),(1,8)])))
      (.split (2,6)
        (.left (.equal (0,6) [(1,7),(-1,8)]))
        (.left (.equal (0,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)]))
        (.right (.equal (1,6) [(2,0),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-1,8)]))
        (.right (.equal (1,2) [(2,0),(-1,1),(-1,2),(-1,4),(-1,5),(-1,7),(-1,8)])))
      (.right (.equal (1,2) [(1,7),(-1,8)]))
      (.right (.equal (0,1) [(-2,0),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8)])))
    (.split (1,2)
      (.split (1,6)
        (.left (.equal (2,6) [(1,7),(-1,8)]))
        (.left (.equal (1,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)]))
        (.right (.equal (0,6) [(1,7),(-1,8)]))
        (.right (.equal (0,1) [(2,0),(-1,1),(-1,2),(-1,4),(-1,5),(-1,7),(-1,8)])))
      (.split (2,6)
        (.left (.equal (1,6) [(1,7),(-1,8)]))
        (.left (.equal (1,2) [(-1,1),(-1,2),(1,3),(1,6),(1,7),(-1,8)]))
        (.right (.equal (0,6) [(2,0),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-1,8)]))
        (.right (.equal (0,2) [(2,0),(-1,1),(-1,2),(-1,4),(-1,5),(-1,7),(-1,8)])))
      (.right (.equal (0,2) [(1,7),(-1,8)]))
      (.right (.equal (0,1) [(2,0),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-1,8)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert3 : ExactBan exactSet3 := by
  apply verified (t:=exactTree3)
  decide +kernel

def exactSet4 : List Block := [(0,1,4),(0,5,8),(1,2,6),(2,5,7),(3,4,7),(3,6,8),(4,5,6)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree4 : Tree :=
  (.split (0,2)
    (.split (0,3)
      (.left (.equal (1,8) [(-1,0),(1,1),(1,3),(1,4),(-1,8),(1,9)]))
      (.left (.extra (1,3,5) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,8),(1,9)]))
      (.split (0,6)
        (.left (.equal (2,6) [(1,8),(-1,9)]))
        (.left (.equal (2,7) [(-1,1),(1,3),(-1,4),(1,7),(1,8),(-1,9)]))
        (.right (.equal (3,6) [(1,8),(-1,9)]))
        (.right (.equal (3,7) [(-1,1),(1,3),(-1,4),(1,7),(1,8),(-1,9)])))
      (.split (1,7)
        (.left (.equal (0,2) [(-1,1),(-1,3),(-1,4),(1,7),(1,8),(1,9)]))
        (.left (.extra (0,6,7) [(-1,1),(-1,4),(1,7),(1,8),(1,9)]))
        (.split (1,5)
          (.left (.equal (3,4) [(1,0),(-2,1),(-1,2),(-1,3),(-1,4),(1,8),(1,9)]))
          (.left (.equal (3,8) [(1,0),(-1,1),(-2,2),(-1,3),(-1,4),(1,8),(1,9)]))
          (.right (.equal (0,8) [(-2,0),(1,1),(1,2),(1,3),(1,4),(1,7),(1,8),(1,9),(-1,10)]))
          (.right (.equal (0,4) [(-2,0),(2,2),(1,3),(1,4),(1,7),(1,8),(1,9),(-1,10)])))
        (.right (.extra (2,4,8) [(2,0),(-1,2),(-1,3),(-1,7),(-1,8),(-1,9)]))))
    (.split (1,5)
      (.left (.equal (3,6) [(1,0),(-1,1),(-1,2),(-2,3),(-1,4),(1,8),(1,9)]))
      (.left (.equal (3,7) [(1,0),(-1,1),(-1,2),(-1,3),(-2,4),(1,8),(1,9)]))
      (.split (1,3)
        (.left (.equal (3,7) [(-1,1),(-1,3),(-1,4),(1,7),(1,8),(1,9)]))
        (.split (1,8)
          (.left (.equal (0,2) [(1,1),(1,2),(1,3),(-1,7),(-1,8),(-1,10)]))
          (.left (.extra (2,4,8) [(-1,2),(-1,3),(1,7),(1,8),(1,10)]))
          (.right (.equal (3,4) [(1,0),(-1,1),(-1,4),(-1,7),(1,8),(-1,9)]))
          (.split (2,4)
            (.left (.equal (0,4) [(1,8),(-1,10)]))
            (.left (.equal (0,8) [(1,1),(-1,2),(-1,3),(1,7),(1,8),(-1,10)]))
            (.right (.extra (0,6,7) [(1,1),(1,3),(1,4),(-1,8),(-1,10)]))
            (.right (.equal (3,7) [(1,0),(-2,1),(1,2),(-2,4),(-1,7),(1,8),(-1,9),(1,10)]))))
        (.right (.equal (0,6) [(-1,0),(1,1),(1,2),(1,4),(-1,8),(1,9)]))
        (.right (.extra (0,2,3) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,8),(1,9)])))
      (.split (1,8)
        (.left (.equal (0,2) [(1,1),(1,2),(1,3),(-1,7),(-1,8),(-1,9)]))
        (.left (.extra (2,4,8) [(-1,2),(-1,3),(1,7),(1,8),(1,9)]))
        (.right (.equal (3,8) [(1,0),(-1,2),(-1,4),(-1,7),(1,8),(-1,9)]))
        (.split (2,3)
          (.left (.equal (0,3) [(1,8),(-1,9)]))
          (.left (.extra (1,3,5) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,8),(1,9)]))
          (.split (2,4)
            (.left (.equal (0,4) [(1,8),(-1,9)]))
            (.left (.equal (0,8) [(1,1),(-1,2),(-1,3),(1,7),(1,8),(-1,9)]))
            (.right (.equal (0,1) [(-3,0),(3,1),(1,2),(3,4),(3,7),(-2,8),(1,9),(3,10),(-3,11)]))
            (.right (.equal (0,4) [(2,0),(-3,1),(2,2),(2,3),(-2,4),(-4,7),(1,8),(-2,9),(-2,10),(2,11)])))
          (.right (.extra (0,6,7) [(2,0),(-1,1),(-1,4),(-1,7),(-1,9),(-1,10)])))))
    (.split (0,3)
      (.split (0,6)
        (.left (.equal (3,6) [(1,8),(-1,9)]))
        (.left (.equal (3,7) [(-1,1),(1,3),(-1,4),(1,7),(1,8),(-1,9)]))
        (.right (.equal (2,6) [(1,8),(-1,9)]))
        (.right (.equal (2,7) [(-1,1),(1,3),(-1,4),(1,7),(1,8),(-1,9)])))
      (.split (1,7)
        (.split (1,5)
          (.left (.equal (0,8) [(-2,0),(1,1),(1,2),(1,3),(1,4),(1,7),(1,8),(1,9),(-1,10)]))
          (.left (.equal (0,4) [(-2,0),(2,2),(1,3),(1,4),(1,7),(1,8),(1,9),(-1,10)]))
          (.right (.equal (3,4) [(1,0),(-2,1),(-1,2),(-1,3),(-1,4),(1,8),(1,9)]))
          (.right (.equal (3,8) [(1,0),(-1,1),(-2,2),(-1,3),(-1,4),(1,8),(1,9)])))
        (.left (.extra (2,4,8) [(2,0),(-1,2),(-1,3),(-1,7),(-1,8),(-1,9)]))
        (.right (.equal (0,2) [(-1,1),(-1,3),(-1,4),(1,7),(1,8),(1,9)]))
        (.right (.extra (0,6,7) [(-1,1),(-1,4),(1,7),(1,8),(1,9)])))
      (.right (.equal (1,8) [(-1,0),(1,1),(1,3),(1,4),(-1,8),(1,9)]))
      (.right (.extra (1,3,5) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,8),(1,9)])))
    (.split (1,5)
      (.split (1,3)
        (.left (.equal (0,6) [(-1,0),(1,1),(1,2),(1,4),(-1,8),(1,9)]))
        (.left (.extra (0,2,3) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,8),(1,9)]))
        (.right (.equal (3,7) [(-1,1),(-1,3),(-1,4),(1,7),(1,8),(1,9)]))
        (.split (1,8)
          (.left (.equal (3,4) [(1,0),(-1,1),(-1,4),(-1,7),(1,8),(-1,9)]))
          (.split (2,4)
            (.left (.extra (0,6,7) [(1,1),(1,3),(1,4),(-1,8),(-1,10)]))
            (.left (.equal (3,7) [(1,0),(-2,1),(1,2),(-2,4),(-1,7),(1,8),(-1,9),(1,10)]))
            (.right (.equal (0,4) [(1,8),(-1,10)]))
            (.right (.equal (0,8) [(1,1),(-1,2),(-1,3),(1,7),(1,8),(-1,10)])))
          (.right (.equal (0,2) [(1,1),(1,2),(1,3),(-1,7),(-1,8),(-1,10)]))
          (.right (.extra (2,4,8) [(-1,2),(-1,3),(1,7),(1,8),(1,10)]))))
      (.split (1,8)
        (.left (.equal (3,8) [(1,0),(-1,2),(-1,4),(-1,7),(1,8),(-1,9)]))
        (.split (2,3)
          (.split (2,4)
            (.left (.equal (0,1) [(-3,0),(3,1),(1,2),(3,4),(3,7),(-2,8),(1,9),(3,10),(-3,11)]))
            (.left (.equal (0,4) [(2,0),(-3,1),(2,2),(2,3),(-2,4),(-4,7),(1,8),(-2,9),(-2,10),(2,11)]))
            (.right (.equal (0,4) [(1,8),(-1,9)]))
            (.right (.equal (0,8) [(1,1),(-1,2),(-1,3),(1,7),(1,8),(-1,9)])))
          (.left (.extra (0,6,7) [(2,0),(-1,1),(-1,4),(-1,7),(-1,9),(-1,10)]))
          (.right (.equal (0,3) [(1,8),(-1,9)]))
          (.right (.extra (1,3,5) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,8),(1,9)])))
        (.right (.equal (0,2) [(1,1),(1,2),(1,3),(-1,7),(-1,8),(-1,9)]))
        (.right (.extra (2,4,8) [(-1,2),(-1,3),(1,7),(1,8),(1,9)])))
      (.right (.equal (3,6) [(1,0),(-1,1),(-1,2),(-2,3),(-1,4),(1,8),(1,9)]))
      (.right (.equal (3,7) [(1,0),(-1,1),(-1,2),(-1,3),(-2,4),(1,8),(1,9)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert4 : ExactBan exactSet4 := by
  apply verified (t:=exactTree4)
  decide +kernel

def exactSet5 : List Block := [(0,1,7),(1,2,3),(1,4,8),(2,4,7),(2,6,8),(3,4,5),(3,7,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree5 : Tree :=
  (.split (0,2)
    (.split (0,3)
      (.left (.equal (2,3) [(1,8),(-1,9)]))
      (.left (.equal (2,6) [(-1,1),(1,2),(-1,5),(1,7),(1,8),(-1,9)]))
      (.split (0,4)
        (.left (.equal (1,5) [(-1,0),(1,1),(1,2),(1,5),(-1,8),(1,9)]))
        (.left (.equal (2,6) [(-1,1),(1,3),(1,4),(-1,5),(1,8),(-1,9)]))
        (.right (.equal (1,7) [(1,3),(-1,7),(1,8),(-1,9)]))
        (.right (.equal (0,3) [(-1,2),(1,3),(1,4),(-1,7),(1,8),(-1,9)])))
      (.split (0,8)
        (.left (.equal (1,7) [(1,3),(-1,4),(1,8),(-1,9)]))
        (.left (.equal (0,2) [(-1,2),(1,3),(-1,4),(1,7),(1,8),(-1,9)]))
        (.right (.equal (6,8) [(1,1),(-1,2),(1,5),(-1,7),(1,8),(-1,9)]))
        (.right (.equal (5,6) [(1,0),(-1,1),(1,2),(-1,3),(-2,5),(-1,8),(1,9)]))))
    (.split (0,3)
      (.left (.equal (3,5) [(-1,0),(1,2),(1,4),(1,5),(-1,8),(1,9)]))
      (.left (.equal (5,6) [(1,0),(-1,1),(-1,4),(-2,5),(1,7),(1,8),(-1,9)]))
      (.split (0,4)
        (.left (.equal (4,5) [(-1,0),(1,2),(1,4),(1,5),(-1,8),(1,9)]))
        (.left (.equal (5,6) [(1,0),(-1,1),(-1,2),(1,3),(-2,5),(1,8),(-1,9)]))
        (.right (.equal (1,7) [(1,3),(-1,7),(1,8),(-1,9)]))
        (.right (.equal (0,3) [(-1,2),(1,3),(1,4),(-1,7),(1,8),(-1,9)])))
      (.split (2,5)
        (.left (.equal (0,5) [(1,8),(-1,9)]))
        (.split (5,8)
          (.left (.equal (0,6) [(-1,5),(1,8),(-1,9),(1,10)]))
          (.left (.equal (0,2) [(-2,2),(2,3),(-2,4),(2,7),(1,8),(1,9),(-2,10)]))
          (.right (.equal (6,8) [(2,0),(-1,1),(-1,3),(-1,4),(-1,5),(-1,8),(-1,9)]))
          (.right (.equal (0,6) [(-1,0),(1,1),(1,4),(-1,7),(1,8),(1,9)])))
        (.right (.equal (0,6) [(-1,0),(1,1),(-1,2),(1,3),(1,8),(1,9)]))
        (.right (.equal (2,6) [(-2,0),(1,1),(1,3),(1,4),(1,5),(1,8),(1,9)]))))
    (.split (0,3)
      (.split (0,4)
        (.left (.equal (1,7) [(1,3),(-1,7),(1,8),(-1,9)]))
        (.left (.equal (0,3) [(-1,2),(1,3),(1,4),(-1,7),(1,8),(-1,9)]))
        (.right (.equal (1,5) [(-1,0),(1,1),(1,2),(1,5),(-1,8),(1,9)]))
        (.right (.equal (2,6) [(-1,1),(1,3),(1,4),(-1,5),(1,8),(-1,9)])))
      (.split (0,8)
        (.left (.equal (6,8) [(1,1),(-1,2),(1,5),(-1,7),(1,8),(-1,9)]))
        (.left (.equal (5,6) [(1,0),(-1,1),(1,2),(-1,3),(-2,5),(-1,8),(1,9)]))
        (.right (.equal (1,7) [(1,3),(-1,4),(1,8),(-1,9)]))
        (.right (.equal (0,2) [(-1,2),(1,3),(-1,4),(1,7),(1,8),(-1,9)])))
      (.right (.equal (2,3) [(1,8),(-1,9)]))
      (.right (.equal (2,6) [(-1,1),(1,2),(-1,5),(1,7),(1,8),(-1,9)])))
    (.split (0,3)
      (.split (0,4)
        (.left (.equal (1,7) [(1,3),(-1,7),(1,8),(-1,9)]))
        (.left (.equal (0,3) [(-1,2),(1,3),(1,4),(-1,7),(1,8),(-1,9)]))
        (.right (.equal (4,5) [(-1,0),(1,2),(1,4),(1,5),(-1,8),(1,9)]))
        (.right (.equal (5,6) [(1,0),(-1,1),(-1,2),(1,3),(-2,5),(1,8),(-1,9)])))
      (.split (2,5)
        (.left (.equal (0,6) [(-1,0),(1,1),(-1,2),(1,3),(1,8),(1,9)]))
        (.left (.equal (2,6) [(-2,0),(1,1),(1,3),(1,4),(1,5),(1,8),(1,9)]))
        (.right (.equal (0,5) [(1,8),(-1,9)]))
        (.split (5,8)
          (.left (.equal (6,8) [(2,0),(-1,1),(-1,3),(-1,4),(-1,5),(-1,8),(-1,9)]))
          (.left (.equal (0,6) [(-1,0),(1,1),(1,4),(-1,7),(1,8),(1,9)]))
          (.right (.equal (0,6) [(-1,5),(1,8),(-1,9),(1,10)]))
          (.right (.equal (0,2) [(-2,2),(2,3),(-2,4),(2,7),(1,8),(1,9),(-2,10)]))))
      (.right (.equal (3,5) [(-1,0),(1,2),(1,4),(1,5),(-1,8),(1,9)]))
      (.right (.equal (5,6) [(1,0),(-1,1),(-1,4),(-2,5),(1,7),(1,8),(-1,9)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert5 : ExactBan exactSet5 := by
  apply verified (t:=exactTree5)
  decide +kernel

def exactSet6 : List Block := [(2,3,4),(2,5,8),(2,6,7),(3,5,6),(3,7,8),(4,5,7),(4,6,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree6 : Tree :=
  (.split (0,1)
    (.left (.equal (0,1) [(-3,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,8)]))
    (.left (.equal (0,1) [(3,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-2,8)]))
    (.right (.equal (0,1) [(-3,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,8)]))
    (.right (.equal (0,1) [(3,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(-1,6),(-1,7),(-2,8)])))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert6 : ExactBan exactSet6 := by
  apply verified (t:=exactTree6)
  decide +kernel

def exactSet7 : List Block := [(0,2,4),(0,6,8),(1,2,3),(1,6,7),(2,5,6),(3,4,6),(3,5,8),(4,5,7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree7 : Tree :=
  (.split (0,1)
    (.split (0,3)
      (.left (.equal (1,3) [(1,9),(-1,10)]))
      (.left (.equal (1,7) [(-1,1),(1,3),(-1,4),(1,6),(1,9),(-1,10)]))
      (.split (0,7)
        (.left (.equal (1,7) [(1,9),(-1,10)]))
        (.split (1,5)
          (.left (.equal (0,1) [(4,0),(-2,1),(-4,2),(-2,3),(2,4),(-2,6),(3,9),(-3,10),(-4,11)]))
          (.left (.equal (0,1) [(1,0),(-1,1),(-1,2),(-1,3),(-1,4),(1,5),(1,9),(-1,11)]))
          (.hit .thirteen false ⟨[],[[(1,9)],[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,2),[(1,0),(-5,1),(-1,2),(-5,3),(-3,4),(-1,5),(4,6),(7,9),(1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((1,2),[(-2,1),(-2,3),(-2,4),(2,6),(3,9),(1,10)]),((1,6),[(-3,1),(-3,3),(-2,4),(3,6),(4,9),(1,10)]),((4,6),[(-4,1),(-3,3),(-2,4),(3,6),(5,9),(1,10)]),((5,2),[(-3,1),(-3,3),(-2,4),(-1,5),(3,6),(5,9),(1,10)]),((5,6),[(-4,1),(-4,3),(-2,4),(-1,5),(4,6),(6,9),(1,10)])]⟩ ⟨13,(0,1),[(1,0),(1,1),(-1,2),(-5,3),(-1,4),(3,5),(-2,6),(6,9),(-4,10)],[((0,1),[]),((2,1),[(-1,3),(1,9)]),((0,6),[(-1,3),(1,5),(1,9),(-1,10)]),((2,6),[(-2,3),(1,5),(2,9),(-1,10)]),((3,1),[(1,1),(-2,3),(1,5),(-1,6),(2,9),(-1,10)]),((4,6),[(-2,3),(2,5),(-1,6),(3,9),(-2,10)]),((3,6),[(1,1),(-3,3),(2,5),(-1,6),(3,9),(-2,10)]),((4,7),[(1,0),(-1,2),(-3,3),(2,5),(-2,6),(4,9),(-3,10)]),((5,6),[(1,1),(-3,3),(2,5),(-1,6),(4,9),(-3,10)]),((8,6),[(1,1),(-1,2),(-4,3),(3,5),(-1,6),(5,9),(-3,10)]),((7,6),[(1,1),(-4,3),(-1,4),(3,5),(-1,6),(5,9),(-3,10)]),((5,8),[(1,0),(1,1),(-4,3),(-1,4),(2,5),(-2,6),(5,9),(-4,10)])]⟩)
          (.hit .eleven false ⟨[(0,1),(3,4),(7,8)],[[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]],[[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,10)],[(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]]⟩ ⟨10,(0,2),[(1,0),(-5,1),(-1,2),(-5,3),(-3,4),(-1,5),(4,6),(7,9),(1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((1,2),[(-2,1),(-2,3),(-2,4),(2,6),(3,9),(1,10)]),((1,6),[(-3,1),(-3,3),(-2,4),(3,6),(4,9),(1,10)]),((4,6),[(-4,1),(-3,3),(-2,4),(3,6),(5,9),(1,10)]),((5,2),[(-3,1),(-3,3),(-2,4),(-1,5),(3,6),(5,9),(1,10)]),((5,6),[(-4,1),(-4,3),(-2,4),(-1,5),(4,6),(6,9),(1,10)])]⟩ ⟨11,(0,1),[(3,0),(-1,1),(-3,2),(-7,3),(-3,4),(5,5),(-2,6),(6,9),(-4,10)],[((0,1),[]),((2,1),[(-1,3),(1,9)]),((8,6),[(-1,2),(-2,3),(2,5),(2,9),(-1,10)]),((7,6),[(-2,3),(-1,4),(2,5),(2,9),(-1,10)]),((5,0),[(1,0),(-1,2),(-3,3),(-1,4),(2,5),(-1,6),(3,9),(-2,10)]),((3,6),[(1,0),(-1,2),(-4,3),(-1,4),(3,5),(-1,6),(3,9),(-2,10)]),((7,0),[(1,0),(-1,2),(-4,3),(-2,4),(3,5),(-1,6),(4,9),(-2,10)]),((3,2),[(2,0),(-2,2),(-5,3),(-2,4),(4,5),(-2,6),(4,9),(-3,10)]),((3,0),[(2,0),(-2,2),(-6,3),(-2,4),(4,5),(-2,6),(5,9),(-3,10)]),((3,1),[(2,0),(-2,2),(-6,3),(-2,4),(4,5),(-2,6),(5,9),(-3,10)])]⟩))
        (.right (.equal (0,3) [(1,1),(-1,3),(1,4),(-1,6),(1,9),(-1,10)]))
        (.right (.extra (0,1,5) [(1,0),(-1,2),(-1,3),(1,4),(-1,6),(1,9),(-1,10)])))
      (.split (1,4)
        (.split (1,5)
          (.left (.equal (0,1) [(-1,0),(3,1),(1,2),(1,4),(-2,5),(1,6),(-1,9),(-3,10),(3,11)]))
          (.left (.equal (0,1) [(1,0),(-1,1),(-1,2),(-1,3),(-1,4),(1,5),(1,9),(-1,11)]))
          (.pattern false ⟨[],[[(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,1),(-1,3),(1,4),(-1,6),(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩)
          (.hit .eleven true ⟨[],[[(1,1),(-1,3),(1,4),(-1,6),(1,9)],[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,3),[(-5,0),(9,1),(5,2),(-3,3),(5,4),(-1,5),(-4,6),(1,9),(3,10)],[((0,3),[]),((0,7),[(1,1),(-1,3),(1,4),(-1,6)]),((7,2),[(-2,0),(3,1),(2,2),(1,4),(-1,6),(1,10)]),((0,6),[(-2,0),(3,1),(2,2),(-1,3),(2,4),(-1,6),(1,10)]),((0,2),[(-2,0),(4,1),(2,2),(-1,3),(2,4),(-2,6),(1,10)]),((1,7),[(-2,0),(5,1),(2,2),(-3,3),(3,4),(-3,6),(1,9),(1,10)]),((1,5),[(-3,0),(6,1),(3,2),(-3,3),(3,4),(-3,6),(1,9),(2,10)]),((1,6),[(-4,0),(7,1),(4,2),(-3,3),(4,4),(-3,6),(1,9),(2,10)]),((1,2),[(-4,0),(8,1),(4,2),(-3,3),(4,4),(-4,6),(1,9),(2,10)])]⟩ ⟨11,(0,1),[(1,0),(3,1),(-1,2),(-3,3),(-1,4),(-1,5),(2,6),(4,9),(-6,10)],[((0,1),[]),((0,2),[(1,1),(-1,10)]),((4,2),[(1,1),(1,9),(-2,10)]),((3,2),[(2,1),(-1,3),(1,9),(-2,10)]),((4,6),[(1,1),(-1,3),(1,6),(2,9),(-3,10)]),((3,6),[(2,1),(-2,3),(1,6),(2,9),(-3,10)]),((5,2),[(3,1),(-1,3),(-1,5),(1,6),(2,9),(-4,10)]),((7,6),[(2,1),(-2,3),(-1,4),(2,6),(3,9),(-4,10)]),((5,6),[(3,1),(-2,3),(-1,5),(2,6),(3,9),(-5,10)]),((3,8),[(1,0),(3,1),(-3,3),(-1,4),(-1,5),(1,6),(3,9),(-5,10)])]⟩))
        (.split (1,5)
          (.left (.equal (0,1) [(1,0),(-5,1),(-1,2),(1,3),(-1,4),(3,5),(-2,6),(3,9),(3,10),(-4,11)]))
          (.left (.equal (0,1) [(1,0),(-1,1),(-1,2),(-1,3),(-1,4),(1,5),(1,9),(-1,11)]))
          (.hit .eleven false ⟨[(0,8),(2,3),(4,5)],[[(1,0),(1,2),(-1,5),(-1,6),(-1,9)],[(-1,1),(1,2),(1,3),(-1,6),(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]],[[(1,0),(-1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,9)],[(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]]⟩ ⟨10,(0,2),[(2,0),(-4,1),(-2,2),(-6,3),(-2,4),(-2,5),(4,6),(7,9),(-1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((3,8),[(1,0),(-2,1),(-3,3),(-1,4),(-1,5),(1,6),(3,9)]),((7,8),[(1,0),(-3,1),(-3,3),(-2,4),(-1,5),(2,6),(4,9)]),((3,1),[(1,0),(-3,1),(-1,2),(-4,3),(-1,4),(-1,5),(2,6),(5,9)]),((7,1),[(1,0),(-4,1),(-1,2),(-4,3),(-2,4),(-1,5),(3,6),(6,9)]),((0,3),[(2,0),(-4,1),(-2,2),(-5,3),(-2,4),(-2,5),(4,6),(6,9),(-1,10)])]⟩ ⟨11,(0,1),[(-1,0),(5,1),(1,2),(-7,3),(1,4),(3,5),(-4,6),(6,9),(-2,10)],[((0,1),[]),((2,4),[(1,1),(-2,3),(1,9)]),((2,5),[(1,1),(-3,3),(1,5),(-1,6),(2,9)]),((0,3),[(1,1),(-2,3),(1,5),(-1,6),(2,9),(-1,10)]),((0,4),[(2,1),(-3,3),(1,5),(-1,6),(2,9),(-1,10)]),((0,5),[(2,1),(-4,3),(2,5),(-2,6),(3,9),(-1,10)]),((6,5),[(3,1),(-5,3),(2,5),(-3,6),(4,9),(-1,10)]),((0,7),[(3,1),(-5,3),(1,4),(2,5),(-3,6),(4,9),(-2,10)]),((0,8),[(3,1),(1,2),(-5,3),(2,5),(-3,6),(4,9),(-2,10)]),((6,8),[(4,1),(1,2),(-6,3),(2,5),(-4,6),(5,9),(-2,10)])]⟩)
          (.hit .ten false ⟨[],[[(1,9)],[(-1,1),(1,2),(1,3),(-1,6),(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,1),(-1,3),(1,4),(-1,6),(1,9)],[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,2),[(2,0),(-4,1),(-2,2),(-6,3),(-2,4),(-2,5),(4,6),(7,9),(-1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((3,8),[(1,0),(-2,1),(-3,3),(-1,4),(-1,5),(1,6),(3,9)]),((7,8),[(1,0),(-3,1),(-3,3),(-2,4),(-1,5),(2,6),(4,9)]),((3,1),[(1,0),(-3,1),(-1,2),(-4,3),(-1,4),(-1,5),(2,6),(5,9)]),((7,1),[(1,0),(-4,1),(-1,2),(-4,3),(-2,4),(-1,5),(3,6),(6,9)]),((0,3),[(2,0),(-4,1),(-2,2),(-5,3),(-2,4),(-2,5),(4,6),(6,9),(-1,10)])]⟩ ⟨10,(0,3),[(-5,0),(9,1),(5,2),(-3,3),(5,4),(-1,5),(-4,6),(1,9),(3,10)],[((0,3),[]),((0,7),[(1,1),(-1,3),(1,4),(-1,6)]),((7,2),[(-2,0),(3,1),(2,2),(1,4),(-1,6),(1,10)]),((0,6),[(-2,0),(3,1),(2,2),(-1,3),(2,4),(-1,6),(1,10)]),((0,2),[(-2,0),(4,1),(2,2),(-1,3),(2,4),(-2,6),(1,10)]),((1,7),[(-2,0),(5,1),(2,2),(-3,3),(3,4),(-3,6),(1,9),(1,10)]),((1,5),[(-3,0),(6,1),(3,2),(-3,3),(3,4),(-3,6),(1,9),(2,10)]),((1,6),[(-4,0),(7,1),(4,2),(-3,3),(4,4),(-3,6),(1,9),(2,10)]),((1,2),[(-4,0),(8,1),(4,2),(-3,3),(4,4),(-4,6),(1,9),(2,10)])]⟩))
        (.right (.extra (0,1,5) [(-1,3),(1,5),(-1,6),(1,9),(1,10)]))
        (.right (.equal (0,7) [(-1,0),(1,2),(1,5),(-1,6),(1,9),(1,10)]))))
    (.split (0,5)
      (.left (.extra (0,3,7) [(1,3),(1,4),(-1,5),(-1,9),(1,10)]))
      (.left (.equal (0,1) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(-1,9),(1,10)]))
      (.split (0,3)
        (.split (0,7)
          (.left (.equal (0,1) [(1,0),(3,1),(-1,2),(-3,3),(5,4),(-1,5),(-4,6),(-2,9),(6,10),(-6,11)]))
          (.left (.equal (0,1) [(13,0),(9,1),(-13,2),(-9,3),(35,4),(-13,5),(-22,6),(-20,9),(18,10),(-24,11)]))
          (.right (.equal (1,2) [(1,4),(-1,5),(1,9),(-1,10)]))
          (.pattern false ⟨[(0,1),(3,4),(7,8)],[[(1,9)],[(1,10)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]],[[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]]⟩))
        (.split (1,4)
          (.left (.equal (0,1) [(-5,0),(3,1),(5,2),(-3,3),(5,4),(5,5),(-10,6),(-11,9),(9,10),(12,11)]))
          (.left (.equal (0,1) [(-2,0),(2,2),(2,4),(2,5),(-4,6),(-2,9),(3,10),(3,11)]))
          (.hit .thirteen false ⟨[(0,8),(2,3),(4,5)],[[(1,0),(-1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,10)],[(1,9)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]],[[(1,0),(1,2),(-1,4),(-1,6),(-1,9)],[(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩ ⟨13,(0,1),[(-1,0),(5,1),(1,2),(-1,3),(1,4),(-3,5),(2,6),(4,9),(-6,10)],[((0,1),[]),((0,2),[(1,1),(-1,10)]),((3,5),[(1,1),(-1,3),(1,9),(-1,10)]),((6,2),[(2,1),(-1,5),(1,9),(-2,10)]),((0,4),[(2,1),(-1,3),(-1,5),(1,6),(1,9),(-2,10)]),((6,3),[(2,1),(-2,5),(1,6),(2,9),(-3,10)]),((0,5),[(2,1),(-1,3),(-1,5),(1,6),(2,9),(-3,10)]),((0,7),[(3,1),(-1,3),(1,4),(-2,5),(1,6),(2,9),(-4,10)]),((6,5),[(3,1),(-1,3),(-2,5),(1,6),(3,9),(-4,10)]),((6,7),[(4,1),(-1,3),(1,4),(-3,5),(1,6),(3,9),(-5,10)]),((6,8),[(4,1),(1,2),(-1,3),(-3,5),(1,6),(3,9),(-5,10)]),((4,3),[(-1,0),(4,1),(1,2),(1,4),(-3,5),(2,6),(4,9),(-6,10)])]⟩)
          (.hit .eleven false ⟨[(0,7),(1,7),(2,4),(3,4),(4,5),(7,8)],[[(1,0),(1,4),(-1,5),(-1,6),(-1,9)],[(1,1),(-1,3),(1,4),(-1,6),(1,10)],[(1,8)],[(1,4)],[(1,1)],[(1,2)],[(1,6)],[(1,5)],[(1,3)],[(1,7)]],[[(1,0),(1,1),(-1,2),(-1,3),(1,4),(-1,5),(-1,10)],[(1,9)],[(1,8)],[(1,4)],[(1,1)],[(1,2)],[(1,6)],[(1,5)],[(1,3)],[(1,7)]]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩ ⟨11,(0,1),[(1,0),(7,1),(-1,2),(-5,3),(-1,4),(-3,5),(4,6),(2,9),(-6,10)],[((0,1),[]),((3,2),[(2,1),(-1,3),(-1,10)]),((5,2),[(3,1),(-1,3),(-1,5),(1,6),(-2,10)]),((2,6),[(2,1),(-2,3),(-1,5),(2,6),(1,9),(-2,10)]),((3,1),[(3,1),(-2,3),(-1,5),(1,6),(1,9),(-2,10)]),((3,6),[(4,1),(-3,3),(-1,5),(2,6),(1,9),(-3,10)]),((5,6),[(5,1),(-3,3),(-2,5),(3,6),(1,9),(-4,10)]),((7,0),[(5,1),(-3,3),(-1,4),(-2,5),(3,6),(2,9),(-4,10)]),((7,1),[(5,1),(-3,3),(-1,4),(-2,5),(3,6),(2,9),(-4,10)]),((7,6),[(6,1),(-4,3),(-1,4),(-2,5),(4,6),(2,9),(-5,10)])]⟩))
        (.right (.equal (1,6) [(1,3),(-1,5),(1,9),(-1,10)]))
        (.right (.equal (1,2) [(-1,1),(1,3),(-1,5),(1,6),(1,9),(-1,10)])))
      (.split (0,3)
        (.split (0,7)
          (.left (.equal (0,1) [(1,0),(3,1),(-1,2),(-3,3),(5,4),(-1,5),(-4,6),(-2,9),(6,10),(-6,11)]))
          (.left (.equal (0,1) [(13,0),(9,1),(-13,2),(-9,3),(35,4),(-13,5),(-22,6),(-20,9),(18,10),(-24,11)]))
          (.right (.equal (1,7) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9),(-1,10)]))
          (.hit .eleven true ⟨[(0,1),(3,4),(7,8)],[[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]],[[(1,9)],[(1,10)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]]⟩ ⟨10,(0,2),[(-6,0),(2,1),(6,2),(2,3),(4,4),(-8,5),(4,6),(7,9),(1,10)],[((0,2),[]),((6,8),[(1,2),(-2,5),(1,9)]),((0,5),[(-1,0),(1,2),(1,4),(-2,5),(1,6),(2,9)]),((0,8),[(-1,0),(2,2),(1,4),(-3,5),(1,6),(2,9)]),((0,4),[(-2,0),(1,1),(2,2),(2,4),(-4,5),(2,6),(3,9)]),((3,4),[(-3,0),(2,1),(3,2),(3,4),(-5,5),(2,6),(4,9)]),((3,1),[(-4,0),(2,1),(4,2),(1,3),(4,4),(-6,5),(2,6),(5,9)]),((7,1),[(-5,0),(2,1),(5,2),(2,3),(4,4),(-7,5),(3,6),(6,9)]),((0,3),[(-5,0),(1,1),(5,2),(2,3),(3,4),(-7,5),(4,6),(6,9),(1,10)])]⟩ ⟨11,(0,1),[(-1,0),(3,1),(1,2),(-3,3),(1,4),(1,5),(-2,6),(-4,9),(6,10)],[((0,1),[]),((0,3),[(-1,9),(1,10)]),((2,3),[(-1,3),(-1,9),(2,10)]),((2,4),[(1,1),(-2,3),(-1,9),(2,10)]),((6,3),[(1,1),(-1,3),(-1,6),(-2,9),(3,10)]),((6,4),[(2,1),(-2,3),(-1,6),(-2,9),(3,10)]),((2,5),[(1,1),(-3,3),(1,5),(-1,6),(-2,9),(4,10)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(-3,9),(4,10)]),((6,5),[(2,1),(-3,3),(1,5),(-2,6),(-3,9),(5,10)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(-4,9),(5,10)])]⟩))
        (.split (1,4)
          (.left (.equal (0,1) [(-5,0),(3,1),(5,2),(-3,3),(5,4),(5,5),(-10,6),(-11,9),(9,10),(12,11)]))
          (.left (.equal (0,1) [(-2,0),(2,2),(2,4),(2,5),(-4,6),(-2,9),(3,10),(3,11)]))
          (.hit .eleven false ⟨[],[[(1,1),(-1,3),(1,4),(-1,6),(1,10)],[(1,9)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩ ⟨11,(0,1),[(-3,0),(7,1),(3,2),(1,3),(3,4),(-5,5),(2,6),(4,9),(-6,10)],[((0,1),[]),((0,2),[(1,1),(-1,10)]),((6,7),[(2,1),(1,4),(-2,5),(1,9),(-2,10)]),((6,8),[(2,1),(1,2),(-2,5),(1,9),(-2,10)]),((1,5),[(-1,0),(3,1),(1,2),(1,4),(-2,5),(1,6),(2,9),(-3,10)]),((0,5),[(-1,0),(3,1),(1,2),(1,4),(-2,5),(1,6),(2,9),(-3,10)]),((0,7),[(-1,0),(4,1),(1,2),(2,4),(-3,5),(1,6),(2,9),(-4,10)]),((0,8),[(-1,0),(4,1),(2,2),(1,4),(-3,5),(1,6),(2,9),(-4,10)]),((1,4),[(-2,0),(6,1),(2,2),(2,4),(-4,5),(2,6),(3,9),(-5,10)]),((0,4),[(-2,0),(6,1),(2,2),(2,4),(-4,5),(2,6),(3,9),(-5,10)])]⟩)
          (.hit .ten false ⟨[(0,8),(2,3),(4,5)],[[(1,0),(-1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,10)],[(1,9)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]],[[(2,0),(-1,1),(-1,3),(-1,4),(-1,6),(-1,9)],[(-1,1),(1,2),(1,3),(-1,6),(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩ ⟨10,(0,2),[(-5,0),(3,1),(5,2),(1,3),(5,4),(-9,5),(4,6),(7,9),(-1,10)],[((0,2),[]),((6,8),[(1,2),(-2,5),(1,9)]),((0,5),[(-1,0),(1,2),(1,4),(-2,5),(1,6),(2,9)]),((0,8),[(-1,0),(2,2),(1,4),(-3,5),(1,6),(2,9)]),((0,4),[(-2,0),(1,1),(2,2),(2,4),(-4,5),(2,6),(3,9)]),((3,4),[(-3,0),(2,1),(3,2),(3,4),(-5,5),(2,6),(4,9)]),((3,1),[(-4,0),(2,1),(4,2),(1,3),(4,4),(-6,5),(2,6),(5,9)]),((7,1),[(-5,0),(2,1),(5,2),(2,3),(4,4),(-7,5),(3,6),(6,9)]),((1,4),[(-4,0),(3,1),(4,2),(4,4),(-8,5),(4,6),(6,9),(-1,10)])]⟩))
        (.right (.equal (1,3) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9),(-1,10)]))
        (.right (.equal (1,7) [(-1,0),(1,2),(2,3),(-1,5),(1,6),(1,9),(-1,10)]))))
    (.split (0,3)
      (.split (0,7)
        (.left (.equal (0,3) [(1,1),(-1,3),(1,4),(-1,6),(1,9),(-1,10)]))
        (.left (.extra (0,1,5) [(1,0),(-1,2),(-1,3),(1,4),(-1,6),(1,9),(-1,10)]))
        (.right (.equal (1,7) [(1,9),(-1,10)]))
        (.split (1,5)
          (.hit .thirteen true ⟨[],[[(1,9)],[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,2),[(1,0),(-5,1),(-1,2),(-5,3),(-3,4),(-1,5),(4,6),(7,9),(1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((1,2),[(-2,1),(-2,3),(-2,4),(2,6),(3,9),(1,10)]),((1,6),[(-3,1),(-3,3),(-2,4),(3,6),(4,9),(1,10)]),((4,6),[(-4,1),(-3,3),(-2,4),(3,6),(5,9),(1,10)]),((5,2),[(-3,1),(-3,3),(-2,4),(-1,5),(3,6),(5,9),(1,10)]),((5,6),[(-4,1),(-4,3),(-2,4),(-1,5),(4,6),(6,9),(1,10)])]⟩ ⟨13,(0,1),[(1,0),(1,1),(-1,2),(-5,3),(-1,4),(3,5),(-2,6),(6,9),(-4,10)],[((0,1),[]),((2,1),[(-1,3),(1,9)]),((0,6),[(-1,3),(1,5),(1,9),(-1,10)]),((2,6),[(-2,3),(1,5),(2,9),(-1,10)]),((3,1),[(1,1),(-2,3),(1,5),(-1,6),(2,9),(-1,10)]),((4,6),[(-2,3),(2,5),(-1,6),(3,9),(-2,10)]),((3,6),[(1,1),(-3,3),(2,5),(-1,6),(3,9),(-2,10)]),((4,7),[(1,0),(-1,2),(-3,3),(2,5),(-2,6),(4,9),(-3,10)]),((5,6),[(1,1),(-3,3),(2,5),(-1,6),(4,9),(-3,10)]),((8,6),[(1,1),(-1,2),(-4,3),(3,5),(-1,6),(5,9),(-3,10)]),((7,6),[(1,1),(-4,3),(-1,4),(3,5),(-1,6),(5,9),(-3,10)]),((5,8),[(1,0),(1,1),(-4,3),(-1,4),(2,5),(-2,6),(5,9),(-4,10)])]⟩)
          (.hit .eleven true ⟨[(0,1),(3,4),(7,8)],[[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]],[[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,10)],[(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]]⟩ ⟨10,(0,2),[(1,0),(-5,1),(-1,2),(-5,3),(-3,4),(-1,5),(4,6),(7,9),(1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((1,2),[(-2,1),(-2,3),(-2,4),(2,6),(3,9),(1,10)]),((1,6),[(-3,1),(-3,3),(-2,4),(3,6),(4,9),(1,10)]),((4,6),[(-4,1),(-3,3),(-2,4),(3,6),(5,9),(1,10)]),((5,2),[(-3,1),(-3,3),(-2,4),(-1,5),(3,6),(5,9),(1,10)]),((5,6),[(-4,1),(-4,3),(-2,4),(-1,5),(4,6),(6,9),(1,10)])]⟩ ⟨11,(0,1),[(3,0),(-1,1),(-3,2),(-7,3),(-3,4),(5,5),(-2,6),(6,9),(-4,10)],[((0,1),[]),((2,1),[(-1,3),(1,9)]),((8,6),[(-1,2),(-2,3),(2,5),(2,9),(-1,10)]),((7,6),[(-2,3),(-1,4),(2,5),(2,9),(-1,10)]),((5,0),[(1,0),(-1,2),(-3,3),(-1,4),(2,5),(-1,6),(3,9),(-2,10)]),((3,6),[(1,0),(-1,2),(-4,3),(-1,4),(3,5),(-1,6),(3,9),(-2,10)]),((7,0),[(1,0),(-1,2),(-4,3),(-2,4),(3,5),(-1,6),(4,9),(-2,10)]),((3,2),[(2,0),(-2,2),(-5,3),(-2,4),(4,5),(-2,6),(4,9),(-3,10)]),((3,0),[(2,0),(-2,2),(-6,3),(-2,4),(4,5),(-2,6),(5,9),(-3,10)]),((3,1),[(2,0),(-2,2),(-6,3),(-2,4),(4,5),(-2,6),(5,9),(-3,10)])]⟩)
          (.right (.equal (0,1) [(4,0),(-2,1),(-4,2),(-2,3),(2,4),(-2,6),(3,9),(-3,10),(-4,11)]))
          (.right (.equal (0,1) [(1,0),(-1,1),(-1,2),(-1,3),(-1,4),(1,5),(1,9),(-1,11)]))))
      (.split (1,4)
        (.left (.extra (0,1,5) [(-1,3),(1,5),(-1,6),(1,9),(1,10)]))
        (.left (.equal (0,7) [(-1,0),(1,2),(1,5),(-1,6),(1,9),(1,10)]))
        (.split (1,5)
          (.pattern true ⟨[],[[(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,1),(-1,3),(1,4),(-1,6),(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩)
          (.hit .eleven false ⟨[],[[(1,1),(-1,3),(1,4),(-1,6),(1,9)],[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,3),[(-5,0),(9,1),(5,2),(-3,3),(5,4),(-1,5),(-4,6),(1,9),(3,10)],[((0,3),[]),((0,7),[(1,1),(-1,3),(1,4),(-1,6)]),((7,2),[(-2,0),(3,1),(2,2),(1,4),(-1,6),(1,10)]),((0,6),[(-2,0),(3,1),(2,2),(-1,3),(2,4),(-1,6),(1,10)]),((0,2),[(-2,0),(4,1),(2,2),(-1,3),(2,4),(-2,6),(1,10)]),((1,7),[(-2,0),(5,1),(2,2),(-3,3),(3,4),(-3,6),(1,9),(1,10)]),((1,5),[(-3,0),(6,1),(3,2),(-3,3),(3,4),(-3,6),(1,9),(2,10)]),((1,6),[(-4,0),(7,1),(4,2),(-3,3),(4,4),(-3,6),(1,9),(2,10)]),((1,2),[(-4,0),(8,1),(4,2),(-3,3),(4,4),(-4,6),(1,9),(2,10)])]⟩ ⟨11,(0,1),[(1,0),(3,1),(-1,2),(-3,3),(-1,4),(-1,5),(2,6),(4,9),(-6,10)],[((0,1),[]),((0,2),[(1,1),(-1,10)]),((4,2),[(1,1),(1,9),(-2,10)]),((3,2),[(2,1),(-1,3),(1,9),(-2,10)]),((4,6),[(1,1),(-1,3),(1,6),(2,9),(-3,10)]),((3,6),[(2,1),(-2,3),(1,6),(2,9),(-3,10)]),((5,2),[(3,1),(-1,3),(-1,5),(1,6),(2,9),(-4,10)]),((7,6),[(2,1),(-2,3),(-1,4),(2,6),(3,9),(-4,10)]),((5,6),[(3,1),(-2,3),(-1,5),(2,6),(3,9),(-5,10)]),((3,8),[(1,0),(3,1),(-3,3),(-1,4),(-1,5),(1,6),(3,9),(-5,10)])]⟩)
          (.right (.equal (0,1) [(-1,0),(3,1),(1,2),(1,4),(-2,5),(1,6),(-1,9),(-3,10),(3,11)]))
          (.right (.equal (0,1) [(1,0),(-1,1),(-1,2),(-1,3),(-1,4),(1,5),(1,9),(-1,11)])))
        (.split (1,5)
          (.hit .eleven true ⟨[(0,8),(2,3),(4,5)],[[(1,0),(1,2),(-1,5),(-1,6),(-1,9)],[(-1,1),(1,2),(1,3),(-1,6),(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]],[[(1,0),(-1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,9)],[(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]]⟩ ⟨10,(0,2),[(2,0),(-4,1),(-2,2),(-6,3),(-2,4),(-2,5),(4,6),(7,9),(-1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((3,8),[(1,0),(-2,1),(-3,3),(-1,4),(-1,5),(1,6),(3,9)]),((7,8),[(1,0),(-3,1),(-3,3),(-2,4),(-1,5),(2,6),(4,9)]),((3,1),[(1,0),(-3,1),(-1,2),(-4,3),(-1,4),(-1,5),(2,6),(5,9)]),((7,1),[(1,0),(-4,1),(-1,2),(-4,3),(-2,4),(-1,5),(3,6),(6,9)]),((0,3),[(2,0),(-4,1),(-2,2),(-5,3),(-2,4),(-2,5),(4,6),(6,9),(-1,10)])]⟩ ⟨11,(0,1),[(-1,0),(5,1),(1,2),(-7,3),(1,4),(3,5),(-4,6),(6,9),(-2,10)],[((0,1),[]),((2,4),[(1,1),(-2,3),(1,9)]),((2,5),[(1,1),(-3,3),(1,5),(-1,6),(2,9)]),((0,3),[(1,1),(-2,3),(1,5),(-1,6),(2,9),(-1,10)]),((0,4),[(2,1),(-3,3),(1,5),(-1,6),(2,9),(-1,10)]),((0,5),[(2,1),(-4,3),(2,5),(-2,6),(3,9),(-1,10)]),((6,5),[(3,1),(-5,3),(2,5),(-3,6),(4,9),(-1,10)]),((0,7),[(3,1),(-5,3),(1,4),(2,5),(-3,6),(4,9),(-2,10)]),((0,8),[(3,1),(1,2),(-5,3),(2,5),(-3,6),(4,9),(-2,10)]),((6,8),[(4,1),(1,2),(-6,3),(2,5),(-4,6),(5,9),(-2,10)])]⟩)
          (.hit .ten false ⟨[(0,8),(2,3),(4,5)],[[(1,0),(-1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,9)],[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]],[[(1,0),(1,2),(-1,5),(-1,6),(-1,9)],[(-1,1),(1,2),(1,3),(-1,6),(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]]⟩ ⟨10,(0,3),[(-5,0),(9,1),(5,2),(-3,3),(5,4),(-1,5),(-4,6),(1,9),(3,10)],[((0,3),[]),((0,7),[(1,1),(-1,3),(1,4),(-1,6)]),((7,2),[(-2,0),(3,1),(2,2),(1,4),(-1,6),(1,10)]),((0,6),[(-2,0),(3,1),(2,2),(-1,3),(2,4),(-1,6),(1,10)]),((0,2),[(-2,0),(4,1),(2,2),(-1,3),(2,4),(-2,6),(1,10)]),((1,7),[(-2,0),(5,1),(2,2),(-3,3),(3,4),(-3,6),(1,9),(1,10)]),((1,5),[(-3,0),(6,1),(3,2),(-3,3),(3,4),(-3,6),(1,9),(2,10)]),((1,6),[(-4,0),(7,1),(4,2),(-3,3),(4,4),(-3,6),(1,9),(2,10)]),((1,2),[(-4,0),(8,1),(4,2),(-3,3),(4,4),(-4,6),(1,9),(2,10)])]⟩ ⟨10,(0,2),[(2,0),(-4,1),(-2,2),(-6,3),(-2,4),(-2,5),(4,6),(7,9),(-1,10)],[((0,2),[]),((3,2),[(-1,3),(1,9)]),((3,6),[(-1,1),(-2,3),(1,6),(2,9)]),((7,6),[(-2,1),(-2,3),(-1,4),(2,6),(3,9)]),((3,8),[(1,0),(-2,1),(-3,3),(-1,4),(-1,5),(1,6),(3,9)]),((7,8),[(1,0),(-3,1),(-3,3),(-2,4),(-1,5),(2,6),(4,9)]),((3,1),[(1,0),(-3,1),(-1,2),(-4,3),(-1,4),(-1,5),(2,6),(5,9)]),((7,1),[(1,0),(-4,1),(-1,2),(-4,3),(-2,4),(-1,5),(3,6),(6,9)]),((0,3),[(2,0),(-4,1),(-2,2),(-5,3),(-2,4),(-2,5),(4,6),(6,9),(-1,10)])]⟩)
          (.right (.equal (0,1) [(1,0),(-5,1),(-1,2),(1,3),(-1,4),(3,5),(-2,6),(3,9),(3,10),(-4,11)]))
          (.right (.equal (0,1) [(1,0),(-1,1),(-1,2),(-1,3),(-1,4),(1,5),(1,9),(-1,11)]))))
      (.right (.equal (1,3) [(1,9),(-1,10)]))
      (.right (.equal (1,7) [(-1,1),(1,3),(-1,4),(1,6),(1,9),(-1,10)])))
    (.split (0,5)
      (.split (0,3)
        (.left (.equal (1,6) [(1,3),(-1,5),(1,9),(-1,10)]))
        (.left (.equal (1,2) [(-1,1),(1,3),(-1,5),(1,6),(1,9),(-1,10)]))
        (.split (0,7)
          (.left (.equal (1,2) [(1,4),(-1,5),(1,9),(-1,10)]))
          (.pattern true ⟨[(0,1),(3,4),(7,8)],[[(1,9)],[(1,10)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]],[[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]]⟩)
          (.right (.equal (0,1) [(1,0),(3,1),(-1,2),(-3,3),(5,4),(-1,5),(-4,6),(-2,9),(6,10),(-6,11)]))
          (.right (.equal (0,1) [(13,0),(9,1),(-13,2),(-9,3),(35,4),(-13,5),(-22,6),(-20,9),(18,10),(-24,11)])))
        (.split (1,4)
          (.hit .thirteen true ⟨[(0,8),(2,3),(4,5)],[[(1,0),(-1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,10)],[(1,9)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]],[[(1,0),(1,2),(-1,4),(-1,6),(-1,9)],[(1,10)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)],[(1,1)],[(1,8)]]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩ ⟨13,(0,1),[(-1,0),(5,1),(1,2),(-1,3),(1,4),(-3,5),(2,6),(4,9),(-6,10)],[((0,1),[]),((0,2),[(1,1),(-1,10)]),((3,5),[(1,1),(-1,3),(1,9),(-1,10)]),((6,2),[(2,1),(-1,5),(1,9),(-2,10)]),((0,4),[(2,1),(-1,3),(-1,5),(1,6),(1,9),(-2,10)]),((6,3),[(2,1),(-2,5),(1,6),(2,9),(-3,10)]),((0,5),[(2,1),(-1,3),(-1,5),(1,6),(2,9),(-3,10)]),((0,7),[(3,1),(-1,3),(1,4),(-2,5),(1,6),(2,9),(-4,10)]),((6,5),[(3,1),(-1,3),(-2,5),(1,6),(3,9),(-4,10)]),((6,7),[(4,1),(-1,3),(1,4),(-3,5),(1,6),(3,9),(-5,10)]),((6,8),[(4,1),(1,2),(-1,3),(-3,5),(1,6),(3,9),(-5,10)]),((4,3),[(-1,0),(4,1),(1,2),(1,4),(-3,5),(2,6),(4,9),(-6,10)])]⟩)
          (.hit .eleven true ⟨[(0,7),(1,7),(2,4),(3,4),(4,5),(7,8)],[[(1,0),(1,4),(-1,5),(-1,6),(-1,9)],[(1,1),(-1,3),(1,4),(-1,6),(1,10)],[(1,8)],[(1,4)],[(1,1)],[(1,2)],[(1,6)],[(1,5)],[(1,3)],[(1,7)]],[[(1,0),(1,1),(-1,2),(-1,3),(1,4),(-1,5),(-1,10)],[(1,9)],[(1,8)],[(1,4)],[(1,1)],[(1,2)],[(1,6)],[(1,5)],[(1,3)],[(1,7)]]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩ ⟨11,(0,1),[(1,0),(7,1),(-1,2),(-5,3),(-1,4),(-3,5),(4,6),(2,9),(-6,10)],[((0,1),[]),((3,2),[(2,1),(-1,3),(-1,10)]),((5,2),[(3,1),(-1,3),(-1,5),(1,6),(-2,10)]),((2,6),[(2,1),(-2,3),(-1,5),(2,6),(1,9),(-2,10)]),((3,1),[(3,1),(-2,3),(-1,5),(1,6),(1,9),(-2,10)]),((3,6),[(4,1),(-3,3),(-1,5),(2,6),(1,9),(-3,10)]),((5,6),[(5,1),(-3,3),(-2,5),(3,6),(1,9),(-4,10)]),((7,0),[(5,1),(-3,3),(-1,4),(-2,5),(3,6),(2,9),(-4,10)]),((7,1),[(5,1),(-3,3),(-1,4),(-2,5),(3,6),(2,9),(-4,10)]),((7,6),[(6,1),(-4,3),(-1,4),(-2,5),(4,6),(2,9),(-5,10)])]⟩)
          (.right (.equal (0,1) [(-5,0),(3,1),(5,2),(-3,3),(5,4),(5,5),(-10,6),(-11,9),(9,10),(12,11)]))
          (.right (.equal (0,1) [(-2,0),(2,2),(2,4),(2,5),(-4,6),(-2,9),(3,10),(3,11)]))))
      (.split (0,3)
        (.left (.equal (1,3) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9),(-1,10)]))
        (.left (.equal (1,7) [(-1,0),(1,2),(2,3),(-1,5),(1,6),(1,9),(-1,10)]))
        (.split (0,7)
          (.left (.equal (1,7) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9),(-1,10)]))
          (.hit .eleven false ⟨[(0,1),(3,4),(7,8)],[[(1,0),(1,4),(-1,5),(-1,6),(-1,10)],[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]],[[(1,9)],[(1,10)],[(1,3)],[(1,4)],[(1,1)],[(1,2)],[(1,5)],[(1,6)],[(1,8)],[(1,7)]]⟩ ⟨10,(0,2),[(-6,0),(2,1),(6,2),(2,3),(4,4),(-8,5),(4,6),(7,9),(1,10)],[((0,2),[]),((6,8),[(1,2),(-2,5),(1,9)]),((0,5),[(-1,0),(1,2),(1,4),(-2,5),(1,6),(2,9)]),((0,8),[(-1,0),(2,2),(1,4),(-3,5),(1,6),(2,9)]),((0,4),[(-2,0),(1,1),(2,2),(2,4),(-4,5),(2,6),(3,9)]),((3,4),[(-3,0),(2,1),(3,2),(3,4),(-5,5),(2,6),(4,9)]),((3,1),[(-4,0),(2,1),(4,2),(1,3),(4,4),(-6,5),(2,6),(5,9)]),((7,1),[(-5,0),(2,1),(5,2),(2,3),(4,4),(-7,5),(3,6),(6,9)]),((0,3),[(-5,0),(1,1),(5,2),(2,3),(3,4),(-7,5),(4,6),(6,9),(1,10)])]⟩ ⟨11,(0,1),[(-1,0),(3,1),(1,2),(-3,3),(1,4),(1,5),(-2,6),(-4,9),(6,10)],[((0,1),[]),((0,3),[(-1,9),(1,10)]),((2,3),[(-1,3),(-1,9),(2,10)]),((2,4),[(1,1),(-2,3),(-1,9),(2,10)]),((6,3),[(1,1),(-1,3),(-1,6),(-2,9),(3,10)]),((6,4),[(2,1),(-2,3),(-1,6),(-2,9),(3,10)]),((2,5),[(1,1),(-3,3),(1,5),(-1,6),(-2,9),(4,10)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(-3,9),(4,10)]),((6,5),[(2,1),(-3,3),(1,5),(-2,6),(-3,9),(5,10)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(-4,9),(5,10)])]⟩)
          (.right (.equal (0,1) [(1,0),(3,1),(-1,2),(-3,3),(5,4),(-1,5),(-4,6),(-2,9),(6,10),(-6,11)]))
          (.right (.equal (0,1) [(13,0),(9,1),(-13,2),(-9,3),(35,4),(-13,5),(-22,6),(-20,9),(18,10),(-24,11)])))
        (.split (1,4)
          (.hit .eleven true ⟨[],[[(1,1),(-1,3),(1,4),(-1,6),(1,10)],[(1,9)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9)],[(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩ ⟨11,(0,1),[(-3,0),(7,1),(3,2),(1,3),(3,4),(-5,5),(2,6),(4,9),(-6,10)],[((0,1),[]),((0,2),[(1,1),(-1,10)]),((6,7),[(2,1),(1,4),(-2,5),(1,9),(-2,10)]),((6,8),[(2,1),(1,2),(-2,5),(1,9),(-2,10)]),((1,5),[(-1,0),(3,1),(1,2),(1,4),(-2,5),(1,6),(2,9),(-3,10)]),((0,5),[(-1,0),(3,1),(1,2),(1,4),(-2,5),(1,6),(2,9),(-3,10)]),((0,7),[(-1,0),(4,1),(1,2),(2,4),(-3,5),(1,6),(2,9),(-4,10)]),((0,8),[(-1,0),(4,1),(2,2),(1,4),(-3,5),(1,6),(2,9),(-4,10)]),((1,4),[(-2,0),(6,1),(2,2),(2,4),(-4,5),(2,6),(3,9),(-5,10)]),((0,4),[(-2,0),(6,1),(2,2),(2,4),(-4,5),(2,6),(3,9),(-5,10)])]⟩)
          (.hit .ten false ⟨[],[[(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(1,9)],[(-1,1),(1,2),(1,3),(-1,6),(1,10)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]],[[(1,1),(-1,3),(1,4),(-1,6),(1,10)],[(1,9)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,8)]]⟩ ⟨10,(0,2),[(-5,0),(3,1),(5,2),(1,3),(5,4),(-9,5),(4,6),(7,9),(-1,10)],[((0,2),[]),((6,8),[(1,2),(-2,5),(1,9)]),((0,5),[(-1,0),(1,2),(1,4),(-2,5),(1,6),(2,9)]),((0,8),[(-1,0),(2,2),(1,4),(-3,5),(1,6),(2,9)]),((0,4),[(-2,0),(1,1),(2,2),(2,4),(-4,5),(2,6),(3,9)]),((3,4),[(-3,0),(2,1),(3,2),(3,4),(-5,5),(2,6),(4,9)]),((3,1),[(-4,0),(2,1),(4,2),(1,3),(4,4),(-6,5),(2,6),(5,9)]),((7,1),[(-5,0),(2,1),(5,2),(2,3),(4,4),(-7,5),(3,6),(6,9)]),((1,4),[(-4,0),(3,1),(4,2),(4,4),(-8,5),(4,6),(6,9),(-1,10)])]⟩ ⟨10,(0,3),[(-2,0),(6,1),(2,2),(-6,3),(2,4),(2,5),(-4,6),(3,9),(1,10)],[((0,3),[]),((2,4),[(1,1),(-2,3),(1,9)]),((6,4),[(2,1),(-2,3),(-1,6),(1,9)]),((6,8),[(2,1),(1,2),(-2,3),(-2,6),(1,9)]),((5,8),[(-1,0),(3,1),(2,2),(-2,3),(1,4),(-2,6),(1,9)]),((7,8),[(-1,0),(3,1),(2,2),(-3,3),(1,5),(-2,6),(2,9)]),((0,4),[(-1,0),(4,1),(1,2),(-4,3),(1,4),(1,5),(-2,6),(2,9)]),((0,8),[(-1,0),(4,1),(2,2),(-4,3),(1,4),(1,5),(-3,6),(2,9)]),((1,2),[(-2,0),(6,1),(2,2),(-5,3),(2,4),(2,5),(-4,6),(2,9),(1,10)])]⟩)
          (.right (.equal (0,1) [(-5,0),(3,1),(5,2),(-3,3),(5,4),(5,5),(-10,6),(-11,9),(9,10),(12,11)]))
          (.right (.equal (0,1) [(-2,0),(2,2),(2,4),(2,5),(-4,6),(-2,9),(3,10),(3,11)]))))
      (.right (.extra (0,3,7) [(1,3),(1,4),(-1,5),(-1,9),(1,10)]))
      (.right (.equal (0,1) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,5),(-1,9),(1,10)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert7 : ExactBan exactSet7 := by
  apply verified (t:=exactTree7)
  decide +kernel

def exactSet8 : List Block := [(0,1,3),(0,2,4),(0,5,8),(1,4,7),(1,5,6),(2,3,6),(2,5,7),(3,7,8),(4,6,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree8 : Tree :=
  (.split (0,6)
    (.split (1,2)
      (.left (.extra (3,4,5) [(1,1),(1,2),(1,5),(-1,10),(-1,11)]))
      (.left (.four ⟨1,2,3,[(-1,2),(1,4),(1,5),(-1,7),(-1,10),(1,11)],[(1,0),(-1,1),(-1,3),(-1,4),(-1,10),(1,11)],[(2,0),(1,1),(-2,3),(-2,4),(-2,10),(-1,11)]⟩))
      (.split (3,4)
        (.left (.four ⟨1,2,3,[(1,0),(1,1),(-1,3),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(1,2),(-2,3),(-2,4),(-2,10),(-1,11)],[(1,0),(-1,2),(-1,3),(-1,4),(-1,10),(1,11)]⟩))
        (.left (.extra (1,2,8) [(1,0),(1,2),(-1,7),(-1,10),(-1,11)]))
        (.right (.extra (0,6,7) [(1,0),(1,1),(-1,3),(-1,10),(-1,11)]))
        (.right (.four ⟨1,2,3,[(-1,1),(-2,2),(2,10),(1,11)],[(1,0),(-2,1),(-1,2),(-1,3),(-2,4),(-1,5),(1,7),(2,10),(1,11)],[(1,0),(-3,2),(-1,3),(-2,4),(-1,5),(1,7),(1,10),(2,11)]⟩)))
      (.split (3,4)
        (.left (.four ⟨1,2,3,[(1,0),(1,1),(-1,3),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(1,2),(-2,3),(-2,4),(-2,10),(-1,11)],[(1,0),(-1,2),(-1,3),(-1,4),(-1,10),(1,11)]⟩))
        (.left (.extra (1,2,8) [(1,0),(1,2),(-1,7),(-1,10),(-1,11)]))
        (.right (.four ⟨1,2,3,[(-1,0),(-1,1),(-2,2),(1,3),(2,4),(1,5),(-1,7),(2,10),(1,11)],[(-2,1),(-1,2),(2,10),(1,11)],[(-1,1),(-2,2),(1,10),(2,11)]⟩))
        (.right (.extra (0,6,7) [(1,0),(1,2),(-1,3),(-1,10),(-1,11)]))))
    (.split (1,2)
      (.left (.four ⟨1,2,3,[(1,0),(-1,1),(-1,2),(-1,3),(1,5),(-1,7),(-1,10),(1,11)],[(2,0),(-2,1),(-2,3),(-2,4),(-1,10),(1,11)],[(3,0),(-1,2),(-3,3),(-2,4),(1,5),(-1,7),(-2,10),(-1,11)]⟩))
      (.left (.extra (3,4,5) [(1,0),(1,2),(-1,3),(-1,4),(1,5),(-1,10),(-1,11)]))
      (.split (3,4)
        (.left (.extra (1,2,8) [(2,0),(-1,3),(-1,4),(-1,7),(-1,10),(-1,11)]))
        (.left (.four ⟨1,2,3,[(2,0),(-1,1),(-2,3),(2,5),(-2,7),(-2,10),(-1,11)],[(3,0),(-2,1),(1,2),(-3,3),(-2,4),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(-2,2),(-2,3),(-2,4),(-1,10),(1,11)]⟩))
        (.right (.extra (0,6,7) [(1,0),(1,1),(-1,3),(-1,10),(-1,11)]))
        (.right (.four ⟨1,2,3,[(-1,1),(-2,2),(2,10),(1,11)],[(1,0),(-2,1),(-1,2),(-1,3),(-2,4),(-1,5),(1,7),(2,10),(1,11)],[(1,0),(-3,2),(-1,3),(-2,4),(-1,5),(1,7),(1,10),(2,11)]⟩)))
      (.split (3,4)
        (.left (.extra (1,2,8) [(2,0),(-1,3),(-1,4),(-1,7),(-1,10),(-1,11)]))
        (.left (.four ⟨1,2,3,[(2,0),(-1,1),(-2,3),(2,5),(-2,7),(-2,10),(-1,11)],[(3,0),(-2,1),(1,2),(-3,3),(-2,4),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(-2,2),(-2,3),(-2,4),(-1,10),(1,11)]⟩))
        (.right (.four ⟨1,2,3,[(-1,0),(-1,1),(-2,2),(1,3),(2,4),(1,5),(-1,7),(2,10),(1,11)],[(-2,1),(-1,2),(2,10),(1,11)],[(-1,1),(-2,2),(1,10),(2,11)]⟩))
        (.right (.extra (0,6,7) [(1,0),(1,2),(-1,3),(-1,10),(-1,11)]))))
    (.split (1,2)
      (.split (3,4)
        (.left (.extra (0,6,7) [(1,0),(1,1),(-1,3),(-1,10),(-1,11)]))
        (.left (.four ⟨1,2,3,[(-1,1),(-2,2),(2,10),(1,11)],[(1,0),(-2,1),(-1,2),(-1,3),(-2,4),(-1,5),(1,7),(2,10),(1,11)],[(1,0),(-3,2),(-1,3),(-2,4),(-1,5),(1,7),(1,10),(2,11)]⟩))
        (.right (.four ⟨1,2,3,[(1,0),(1,1),(-1,3),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(1,2),(-2,3),(-2,4),(-2,10),(-1,11)],[(1,0),(-1,2),(-1,3),(-1,4),(-1,10),(1,11)]⟩))
        (.right (.extra (1,2,8) [(1,0),(1,2),(-1,7),(-1,10),(-1,11)])))
      (.split (3,4)
        (.left (.four ⟨1,2,3,[(-1,0),(-1,1),(-2,2),(1,3),(2,4),(1,5),(-1,7),(2,10),(1,11)],[(-2,1),(-1,2),(2,10),(1,11)],[(-1,1),(-2,2),(1,10),(2,11)]⟩))
        (.left (.extra (0,6,7) [(1,0),(1,2),(-1,3),(-1,10),(-1,11)]))
        (.right (.four ⟨1,2,3,[(1,0),(1,1),(-1,3),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(1,2),(-2,3),(-2,4),(-2,10),(-1,11)],[(1,0),(-1,2),(-1,3),(-1,4),(-1,10),(1,11)]⟩))
        (.right (.extra (1,2,8) [(1,0),(1,2),(-1,7),(-1,10),(-1,11)])))
      (.right (.extra (3,4,5) [(1,1),(1,2),(1,5),(-1,10),(-1,11)]))
      (.right (.four ⟨1,2,3,[(-1,2),(1,4),(1,5),(-1,7),(-1,10),(1,11)],[(1,0),(-1,1),(-1,3),(-1,4),(-1,10),(1,11)],[(2,0),(1,1),(-2,3),(-2,4),(-2,10),(-1,11)]⟩)))
    (.split (1,2)
      (.split (3,4)
        (.left (.extra (0,6,7) [(1,0),(1,1),(-1,3),(-1,10),(-1,11)]))
        (.left (.four ⟨1,2,3,[(-1,1),(-2,2),(2,10),(1,11)],[(1,0),(-2,1),(-1,2),(-1,3),(-2,4),(-1,5),(1,7),(2,10),(1,11)],[(1,0),(-3,2),(-1,3),(-2,4),(-1,5),(1,7),(1,10),(2,11)]⟩))
        (.right (.extra (1,2,8) [(2,0),(-1,3),(-1,4),(-1,7),(-1,10),(-1,11)]))
        (.right (.four ⟨1,2,3,[(2,0),(-1,1),(-2,3),(2,5),(-2,7),(-2,10),(-1,11)],[(3,0),(-2,1),(1,2),(-3,3),(-2,4),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(-2,2),(-2,3),(-2,4),(-1,10),(1,11)]⟩)))
      (.split (3,4)
        (.left (.four ⟨1,2,3,[(-1,0),(-1,1),(-2,2),(1,3),(2,4),(1,5),(-1,7),(2,10),(1,11)],[(-2,1),(-1,2),(2,10),(1,11)],[(-1,1),(-2,2),(1,10),(2,11)]⟩))
        (.left (.extra (0,6,7) [(1,0),(1,2),(-1,3),(-1,10),(-1,11)]))
        (.right (.extra (1,2,8) [(2,0),(-1,3),(-1,4),(-1,7),(-1,10),(-1,11)]))
        (.right (.four ⟨1,2,3,[(2,0),(-1,1),(-2,3),(2,5),(-2,7),(-2,10),(-1,11)],[(3,0),(-2,1),(1,2),(-3,3),(-2,4),(1,5),(-1,7),(-2,10),(-1,11)],[(2,0),(-2,2),(-2,3),(-2,4),(-1,10),(1,11)]⟩)))
      (.right (.four ⟨1,2,3,[(1,0),(-1,1),(-1,2),(-1,3),(1,5),(-1,7),(-1,10),(1,11)],[(2,0),(-2,1),(-2,3),(-2,4),(-1,10),(1,11)],[(3,0),(-1,2),(-3,3),(-2,4),(1,5),(-1,7),(-2,10),(-1,11)]⟩))
      (.right (.extra (3,4,5) [(1,0),(1,2),(-1,3),(-1,4),(1,5),(-1,10),(-1,11)]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert8 : ExactBan exactSet8 := by
  apply verified (t:=exactTree8)
  decide +kernel

def exactSet9 : List Block := [(0,2,5),(0,3,7),(0,4,6),(1,2,6),(1,3,5),(1,4,7),(2,7,8),(3,6,8),(4,5,8),(5,6,7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree9 : Tree :=
  (.split (0,1)
    (.hit .nine false ⟨[(0,2),(1,3),(3,7),(4,5),(7,8)],[[(1,7)],[(1,11)],[(1,1)],[(1,4)],[(1,2)],[(1,8)],[(1,3)],[(1,10)],[(1,6)],[(1,9)]],[[(1,7)],[(1,5)],[(1,1)],[(1,4)],[(1,2)],[(1,8)],[(1,3)],[(1,10)],[(1,6)],[(1,9)]]⟩ ⟨9,(0,2),[(-4,1),(-1,2),(2,3),(-5,4),(1,5),(-2,6),(3,10),(6,11)],[((0,2),[]),((6,2),[(-1,4),(1,11)]),((6,7),[(-1,1),(-2,4),(1,10),(2,11)]),((4,7),[(-2,1),(-2,4),(-1,6),(2,10),(3,11)]),((1,7),[(-2,1),(1,3),(-3,4),(-1,6),(2,10),(3,11)]),((5,7),[(-3,1),(1,3),(-3,4),(-1,6),(2,10),(4,11)]),((1,3),[(-3,1),(2,3),(-4,4),(1,5),(-2,6),(2,10),(4,11)]),((5,3),[(-4,1),(2,3),(-4,4),(1,5),(-2,6),(2,10),(5,11)])]⟩ ⟨3,(0,1),[(1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,6)],[((0,1),[]),((8,1),[(-1,0),(1,1),(1,2),(1,3)])]⟩)
    (.hit .nine false ⟨[(0,2),(1,4),(2,4),(3,7),(4,6),(5,7),(6,7),(7,8)],[[(1,7)],[(1,11)],[(1,4)],[(1,1)],[(1,6)],[(1,9)],[(1,5)],[(1,10)],[(1,2)],[(1,8)]],[[(1,7)],[(1,3)],[(1,4)],[(1,1)],[(1,6)],[(1,9)],[(1,5)],[(1,10)],[(1,2)],[(1,8)]]⟩ ⟨9,(0,2),[(-2,1),(1,2),(4,3),(-7,4),(-1,5),(-4,6),(3,10),(6,11)],[((0,2),[]),((6,4),[(1,3),(-2,4),(1,11)]),((6,5),[(1,3),(-3,4),(-1,6),(1,10),(2,11)]),((0,4),[(-1,1),(2,3),(-3,4),(-1,6),(1,10),(2,11)]),((0,5),[(-1,1),(2,3),(-4,4),(-2,6),(2,10),(3,11)]),((7,5),[(-1,1),(3,3),(-5,4),(-3,6),(2,10),(4,11)]),((0,3),[(-2,1),(1,2),(3,3),(-5,4),(-3,6),(2,10),(4,11)]),((7,3),[(-2,1),(1,2),(4,3),(-6,4),(-4,6),(2,10),(5,11)])]⟩ ⟨3,(0,1),[(1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,6)],[((0,1),[]),((8,1),[(-1,0),(1,1),(1,2),(1,3)])]⟩)
    (.hit .nine true ⟨[(0,2),(1,3),(3,7),(4,5),(7,8)],[[(1,7)],[(1,11)],[(1,1)],[(1,4)],[(1,2)],[(1,8)],[(1,3)],[(1,10)],[(1,6)],[(1,9)]],[[(1,7)],[(1,5)],[(1,1)],[(1,4)],[(1,2)],[(1,8)],[(1,3)],[(1,10)],[(1,6)],[(1,9)]]⟩ ⟨9,(0,2),[(-4,1),(-1,2),(2,3),(-5,4),(1,5),(-2,6),(3,10),(6,11)],[((0,2),[]),((6,2),[(-1,4),(1,11)]),((6,7),[(-1,1),(-2,4),(1,10),(2,11)]),((4,7),[(-2,1),(-2,4),(-1,6),(2,10),(3,11)]),((1,7),[(-2,1),(1,3),(-3,4),(-1,6),(2,10),(3,11)]),((5,7),[(-3,1),(1,3),(-3,4),(-1,6),(2,10),(4,11)]),((1,3),[(-3,1),(2,3),(-4,4),(1,5),(-2,6),(2,10),(4,11)]),((5,3),[(-4,1),(2,3),(-4,4),(1,5),(-2,6),(2,10),(5,11)])]⟩ ⟨3,(0,1),[(1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,6)],[((0,1),[]),((8,1),[(-1,0),(1,1),(1,2),(1,3)])]⟩)
    (.hit .nine true ⟨[(0,2),(1,4),(2,4),(3,7),(4,6),(5,7),(6,7),(7,8)],[[(1,7)],[(1,11)],[(1,4)],[(1,1)],[(1,6)],[(1,9)],[(1,5)],[(1,10)],[(1,2)],[(1,8)]],[[(1,7)],[(1,3)],[(1,4)],[(1,1)],[(1,6)],[(1,9)],[(1,5)],[(1,10)],[(1,2)],[(1,8)]]⟩ ⟨9,(0,2),[(-2,1),(1,2),(4,3),(-7,4),(-1,5),(-4,6),(3,10),(6,11)],[((0,2),[]),((6,4),[(1,3),(-2,4),(1,11)]),((6,5),[(1,3),(-3,4),(-1,6),(1,10),(2,11)]),((0,4),[(-1,1),(2,3),(-3,4),(-1,6),(1,10),(2,11)]),((0,5),[(-1,1),(2,3),(-4,4),(-2,6),(2,10),(3,11)]),((7,5),[(-1,1),(3,3),(-5,4),(-3,6),(2,10),(4,11)]),((0,3),[(-2,1),(1,2),(3,3),(-5,4),(-3,6),(2,10),(4,11)]),((7,3),[(-2,1),(1,2),(4,3),(-6,4),(-4,6),(2,10),(5,11)])]⟩ ⟨3,(0,1),[(1,1),(1,2),(1,3),(-1,4),(-1,5),(-1,6)],[((0,1),[]),((8,1),[(-1,0),(1,1),(1,2),(1,3)])]⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert9 : ExactBan exactSet9 := by
  apply verified (t:=exactTree9)
  decide +kernel

def exactSet10 : List Block := [(0,1,3),(0,2,4),(0,5,8),(0,6,7),(1,2,5),(1,4,6),(1,7,8),(2,3,7),(2,6,8),(3,4,8),(3,5,6),(4,5,7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def exactTree10 : Tree :=
  (.left (.four ⟨1,2,3,[(-1,2),(-1,3),(-1,4),(1,5),(1,6),(1,7)],[(1,0),(-1,1),(-2,3),(-1,4),(1,5),(-1,6),(1,9)],[(3,0),(-2,2),(-2,3),(-2,4),(-1,5),(-1,6),(-1,7)]⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exactCert10 : ExactBan exactSet10 := by
  apply verified (t:=exactTree10)
  decide +kernel


end GreenNine
end

/- ## 8. Extending a partial triple system by any missing triple -/

noncomputable section
open Finset

namespace GreenNine

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}
variable {S : List (List Block)}

def Ban (T : List Block) : Prop :=
  ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] {m l : ℕ} {a : Ix → A} {b : Ix → B},
    Bad m l a b → Holds a T → False

def Over (S : List (List Block)) : Prop := ∀ T ∈ S, Ban T

inductive Next where
  | clash (e : Pair) (w : Weights)
  | link (index : ℕ) (moves : List Pair) (ws : List Weights)

def checkNext (S : List (List Block)) (T : List Block) : Next → Bool
  | .clash e w => e.1 != e.2 && proves T w (minusRow e)
  | .link i ms ws =>
    match S[i]? with
    | none => false
    | some U => importsAll T (swaps ms) U ws

lemma next_sound (done : Over S) (e : Bad m l a b)
    (h : Holds a T) {c : Next} (test : checkNext S T c = true) : False := by
  cases c with
  | clash p w =>
    simp only [checkNext,Bool.and_eq_true,bne_iff_ne] at test
    exact collision e.first h test.1 test.2
  | link i ms ws =>
    rw [checkNext] at test
    split at test
    · contradiction
    · rename_i U hu
      exact done U (List.mem_of_getElem? hu) (e.relabel (swaps ms)) (use_imports e.first h test)

def traverse (S : List (List Block)) (T : List Block) : List Block → List Next → Bool
  | [],_ => true
  | _::_,[] => false
  | u::us,c::cs => checkNext S (T++[u]) c && traverse S T us cs

def missing (T : List Block) : List Block := ordered.filter fun t => !(T.contains t)

def advance (S : List (List Block)) (T : List Block) : List Next → Bool :=
  traverse S T (missing T)

lemma nothing_more (done : Over S) (e : Bad m l a b)
    (h : Holds a T) {U : List Block} {cs : List Next} (test : traverse S T U cs = true)
    (t : Block) (u : t ∈ U) (v : lineSum a t = 0) : False := by
  induction U generalizing cs with
  | nil => contradiction
  | cons r rs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [traverse,Bool.and_eq_true] at test
      rcases List.mem_cons.mp u with ee|ok
      · subst t
        exact next_sound done e (h.appendLine v) test.1
      · exact ih test.2 ok

lemma grow (done : Over S) (ex : ExactBan T) {cs : List Next} (test : advance S T cs = true) :
    Ban T := by
  intro A B _ _ m l a b e h
  apply ex e
  refine ⟨h,?_⟩
  intro t tord te
  by_contra miss
  have tmem : t ∈ missing T := List.mem_filter.mpr ⟨tord,by simp [miss]⟩
  exact nothing_more done e h test t tmem te

lemma stage (done : Over S) (ex : ExactBan T) {cs : List Next} (test : advance S T cs = true) :
    Over (T::S) := by
  intro U mem
  rcases List.mem_cons.mp mem with eq|old
  · subst U
    exact grow done ex test
  · exact done U old

lemma start : Over [] := by simp [Over]

theorem arithmetic_of_empty (h : Ban []) (s : Rules m l a b) :
    recorded m l a b ∨ exceptGrid a b := by
  by_contra! neg
  exact h (a:=a) (b:=b) (m:=m) (l:=l) ⟨s,neg.1,neg.2⟩ (by simp [Holds])

end GreenNine
end

/- ## 9. Proof of all extensions from the empty triple system -/

noncomputable section
open Finset

namespace GreenNine

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions0 : List Next := [
  (.clash (0,5) [(-1,5),(1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(2,2),(1,3),(1,6),(1,7),(-1,9),(-2,13)]),
  (.clash (0,2) [(-1,5),(1,13)]),
  (.clash (0,2) [(-1,0),(1,1),(1,3),(1,4),(1,6),(-1,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,4),(1,7),(-1,13)]),
  (.clash (0,6) [(1,0),(-1,1),(-1,3),(-1,6),(-1,7),(-1,9),(2,13)]),
  (.clash (0,6) [(-1,0),(-1,1),(1,3),(1,6),(1,7),(-1,9),(2,13)]),
  (.clash (0,1) [(-1,5),(1,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,4),(1,9),(-1,13)]),
  (.clash (0,1) [(1,2),(1,4),(-1,6),(-1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(2,2),(1,3),(-1,6),(1,7),(1,9),(-2,13)]),
  (.clash (0,5) [(1,1),(1,2),(-1,5),(-1,13)]),
  (.clash (0,6) [(1,0),(1,1),(1,3),(-1,6),(-1,7),(-1,9),(-2,13)]),
  (.clash (0,5) [(-1,0),(1,2),(1,7),(1,13)]),
  (.clash (0,2) [(-1,0),(1,3),(1,6),(1,13)]),
  (.clash (0,2) [(1,1),(1,3),(-1,5),(-1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(-1,3),(-1,6),(1,7),(1,9),(2,13)]),
  (.clash (0,1) [(-1,6),(1,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,9),(1,13)]),
  (.clash (0,1) [(1,2),(1,3),(-1,5),(-1,13)]),
  (.clash (0,1) [(1,3),(1,4),(-1,7),(-1,13)]),
  (.clash (0,2) [(1,3),(1,4),(-1,9),(-1,13)]),
  (.clash (0,2) [(-1,9),(1,13)]),
  (.clash (0,1) [(-1,7),(1,13)]),
  (.clash (0,2) [(1,1),(-1,13)]),
  (.clash (0,1) [(1,2),(-1,13)]),
  (.clash (0,2) [(1,3),(-1,5),(-1,9),(1,13)]),
  (.clash (0,1) [(1,3),(-1,5),(-1,7),(1,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,7),(1,9),(-1,13)]),
  (.clash (0,2) [(-1,0),(1,3),(1,4),(1,13)]),
  (.clash (0,5) [(1,1),(-1,13)]),
  (.clash (0,6) [(-1,0),(-1,1),(2,2),(1,3),(-1,6),(1,7),(-1,9),(2,13)]),
  (.clash (0,6) [(1,0),(1,1),(-1,3),(-1,6),(1,7),(-1,9),(-2,13)]),
  (.clash (0,5) [(-1,0),(1,2),(1,4),(1,13)]),
  (.clash (0,2) [(1,3),(1,6),(-1,9),(-1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(-1,6),(-1,7),(1,9),(2,13)]),
  (.clash (0,1) [(1,4),(-1,6),(-1,7),(1,13)]),
  (.clash (0,1) [(1,2),(-1,5),(-1,6),(1,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(-1,5),(1,9),(1,13)]),
  (.clash (0,1) [(1,3),(-1,13)]),
  (.clash (0,1) [(1,4),(-1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(1,6),(1,7),(1,9),(-2,13)]),
  (.clash (0,1) [(-1,0),(1,3),(1,4),(1,13)]),
  (.clash (0,1) [(1,0),(-1,6),(-1,7),(-1,13)]),
  (.clash (0,6) [(1,0),(1,1),(-1,3),(-1,6),(-1,7),(1,9),(-2,13)]),
  (.clash (0,2) [(-1,0),(1,3),(1,4),(1,6),(-1,9),(1,13)]),
  (.clash (0,5) [(1,2),(-1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(-1,6),(1,7),(-1,9),(2,13)]),
  (.clash (0,6) [(1,0),(-1,1),(2,2),(-1,3),(-1,6),(1,7),(-1,9),(-2,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,4),(1,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(-1,5),(1,7),(1,13)]),
  (.clash (0,2) [(-1,0),(1,1),(1,3),(-1,5),(1,6),(1,13)]),
  (.clash (0,2) [(1,3),(-1,13)]),
  (.clash (0,2) [(1,4),(-1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(1,6),(-1,7),(-1,9),(2,13)]),
  (.clash (0,5) [(-2,0),(1,1),(1,2),(1,4),(1,7),(1,9),(1,13)]),
  (.clash (0,1) [(1,0),(-1,5),(-1,7),(-1,13)]),
  (.clash (0,2) [(1,0),(-1,5),(-1,9),(-1,13)]),
  (.clash (0,6) [(-3,0),(1,1),(2,2),(1,3),(1,6),(1,7),(1,9),(2,13)]),
  (.clash (0,1) [(-1,0),(1,2),(1,4),(1,13)]),
  (.clash (0,1) [(-1,0),(1,2),(1,3),(1,13)]),
  (.clash (0,5) [(1,1),(-1,5),(1,9),(-1,13)]),
  (.clash (0,1) [(1,0),(-1,5),(-1,6),(-1,13)]),
  (.clash (0,6) [(1,0),(-1,1),(1,3),(1,6),(-1,7),(-1,9),(-2,13)]),
  (.clash (0,2) [(-1,0),(1,1),(1,4),(1,13)]),
  (.clash (0,2) [(-1,0),(1,1),(1,3),(1,13)]),
  (.clash (0,2) [(1,3),(-1,5),(1,6),(-1,13)]),
  (.clash (0,5) [(1,2),(-1,5),(1,7),(-1,13)]),
  (.clash (0,5) [(1,4),(-1,13)]),
  (.clash (0,6) [(-1,0),(1,1),(2,2),(-1,3),(-1,6),(1,7),(-1,9),(2,13)]),
  (.clash (0,6) [(1,0),(-1,1),(1,3),(-1,6),(1,7),(-1,9),(-2,13)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,13)])]

def family0 : List (List Block) := exactSet10 :: []

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step0 : Over family0 := by
  apply stage start exactCert10 (cs:=transitions0)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions1 : List Next := [
  (.clash (0,4) [(-1,1),(-1,4),(-1,6),(1,10),(2,11)]),
  (.clash (0,2) [(-1,2),(-1,4),(-1,5),(1,10),(2,11)]),
  (.clash (0,3) [(-1,3),(-1,5),(-1,6),(1,10),(2,11)]),
  (.clash (0,3) [(-1,5),(1,11)]),
  (.clash (0,2) [(-1,4),(1,11)]),
  (.clash (0,4) [(-1,6),(1,11)]),
  (.link 0 [(3,8),(4,5),(5,6),(6,8)] [[(1,11)],[(1,1)],[(1,3)],[(1,2)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,0),(-1,10),(-1,11)],[(1,9)],[(1,8)],[(1,10)]]),
  (.clash (0,4) [(1,1),(2,2),(1,4),(-1,6),(-1,10),(-2,11)]),
  (.clash (0,3) [(2,1),(1,3),(-1,5),(1,6),(-1,10),(-2,11)]),
  (.clash (0,1) [(-1,4),(1,11)]),
  (.clash (0,1) [(1,1),(1,2),(-1,5),(-1,11)]),
  (.clash (0,3) [(-2,0),(1,3),(1,5),(1,6),(1,10),(2,11)]),
  (.clash (0,2) [(1,2),(2,3),(-1,4),(1,5),(-1,10),(-2,11)]),
  (.clash (0,1) [(-1,5),(1,11)]),
  (.clash (0,1) [(1,2),(1,3),(-1,6),(-1,11)]),
  (.clash (0,4) [(-2,0),(1,1),(1,4),(1,6),(1,10),(2,11)]),
  (.clash (0,1) [(1,1),(1,3),(-1,4),(-1,11)]),
  (.clash (0,1) [(-1,6),(1,11)]),
  (.clash (0,2) [(-2,0),(1,2),(1,4),(1,5),(1,10),(2,11)]),
  (.clash (0,3) [(-1,3),(-1,5),(1,6),(-1,10),(2,11)]),
  (.clash (0,4) [(-1,1),(1,4),(-1,6),(-1,10),(2,11)]),
  (.clash (0,4) [(-1,0),(1,2),(1,4),(1,11)]),
  (.clash (0,2) [(-1,2),(-1,4),(1,5),(-1,10),(2,11)]),
  (.clash (0,3) [(-1,0),(1,1),(1,6),(1,11)]),
  (.clash (0,2) [(-1,0),(1,3),(1,5),(1,11)]),
  (.clash (0,2) [(1,2),(1,4),(1,5),(-1,10),(-2,11)]),
  (.clash (0,4) [(1,1),(1,4),(1,6),(-1,10),(-2,11)]),
  (.clash (0,1) [(1,1),(-1,11)]),
  (.clash (0,1) [(1,3),(-1,4),(-1,6),(1,11)]),
  (.clash (0,2) [(-2,0),(1,2),(2,3),(-1,4),(1,5),(1,10),(2,11)]),
  (.clash (0,3) [(1,3),(1,5),(1,6),(-1,10),(-2,11)]),
  (.clash (0,1) [(1,1),(-1,4),(-1,5),(1,11)]),
  (.clash (0,1) [(1,2),(-1,11)]),
  (.clash (0,3) [(-2,0),(2,1),(1,3),(-1,5),(1,6),(1,10),(2,11)]),
  (.clash (0,1) [(1,2),(-1,5),(-1,6),(1,11)]),
  (.clash (0,1) [(1,3),(-1,11)]),
  (.clash (0,4) [(-2,0),(1,1),(2,2),(1,4),(-1,6),(1,10),(2,11)]),
  (.clash (0,2) [(1,2),(-1,4),(-1,5),(-1,10),(2,11)]),
  (.clash (0,3) [(1,3),(-1,5),(-1,6),(-1,10),(2,11)]),
  (.clash (0,2) [(-1,0),(1,2),(1,3),(1,11)]),
  (.clash (0,4) [(1,1),(-1,4),(-1,6),(-1,10),(2,11)]),
  (.clash (0,4) [(-1,0),(1,1),(1,2),(1,11)]),
  (.clash (0,3) [(-1,0),(1,1),(1,3),(1,11)]),
  (.link 0 [(3,8),(4,5),(5,6),(6,8)] [[(1,0),(-1,10),(-1,11)],[(1,1)],[(1,3)],[(1,2)],[(1,4)],[(1,5)],[(1,6)],[(1,7)],[(1,11)],[(1,9)],[(1,8)],[(1,10)]]),
  (.clash (0,3) [(1,1),(-1,11)]),
  (.clash (0,4) [(1,2),(1,4),(-1,6),(-1,11)]),
  (.clash (0,2) [(1,2),(-1,11)]),
  (.clash (0,3) [(2,0),(-1,3),(-1,5),(-1,6),(-1,10),(-2,11)]),
  (.clash (0,4) [(1,1),(-1,11)]),
  (.clash (0,2) [(1,3),(-1,11)]),
  (.clash (0,3) [(1,1),(-1,5),(1,6),(-1,11)]),
  (.clash (0,2) [(2,0),(-1,2),(-1,4),(-1,5),(-1,10),(-2,11)]),
  (.clash (0,4) [(1,1),(1,4),(-1,6),(1,10),(-2,11)]),
  (.clash (0,3) [(2,1),(-1,3),(-1,5),(1,6),(1,10),(-2,11)]),
  (.clash (0,1) [(-1,0),(1,2),(1,3),(1,11)]),
  (.clash (0,2) [(1,2),(1,4),(-1,5),(1,10),(-2,11)]),
  (.clash (0,1) [(1,0),(-1,5),(-1,6),(-1,11)]),
  (.clash (0,2) [(1,3),(-1,4),(1,5),(-1,11)]),
  (.clash (0,3) [(1,3),(-1,11)]),
  (.clash (0,4) [(1,2),(-1,11)]),
  (.clash (0,4) [(2,0),(-1,1),(-1,4),(-1,6),(-1,10),(-2,11)]),
  (.clash (0,3) [(1,3),(1,5),(-1,6),(1,10),(-2,11)]),
  (.clash (0,2) [(1,2),(-1,4),(1,5),(1,10),(-2,11)]),
  (.clash (0,1) [(1,0),(-1,4),(-1,6),(-1,11)]),
  (.clash (0,4) [(-1,1),(2,2),(1,4),(-1,6),(1,10),(-2,11)]),
  (.clash (0,1) [(-1,0),(1,1),(1,3),(1,11)]),
  (.clash (0,2) [(-1,2),(2,3),(-1,4),(1,5),(1,10),(-2,11)]),
  (.clash (0,4) [(1,1),(-1,4),(1,6),(1,10),(-2,11)]),
  (.clash (0,3) [(1,3),(-1,5),(1,6),(1,10),(-2,11)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(1,11)]),
  (.clash (0,1) [(1,0),(-1,4),(-1,5),(-1,11)]),
  (.clash (0,4) [(-2,0),(1,1),(2,2),(1,4),(1,6),(-1,10),(2,11)]),
  (.clash (0,2) [(-2,0),(1,2),(2,3),(1,4),(1,5),(-1,10),(2,11)]),
  (.clash (0,3) [(-2,0),(2,1),(1,3),(1,5),(1,6),(-1,10),(2,11)])]

def family1 : List (List Block) := exactSet9 :: family0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step1 : Over family1 := by
  apply stage step0 exactCert9 (cs:=transitions1)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions2 : List Next := [
  (.clash (1,4) [(-1,2),(1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,10)]),
  (.clash (0,6) [(-1,5),(1,10)]),
  (.clash (0,5) [(-1,5),(1,10)]),
  (.clash (0,4) [(-1,4),(1,10)]),
  (.clash (1,5) [(-1,3),(1,10)]),
  (.clash (0,6) [(-1,0),(1,3),(1,4),(1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,2),(1,3),(1,7),(-1,10)]),
  (.clash (0,3) [(-1,0),(1,3),(1,4),(1,10)]),
  (.clash (0,5) [(-1,7),(1,10)]),
  (.clash (1,3) [(-1,0),(1,4),(1,5),(1,10)]),
  (.clash (1,4) [(1,1),(-1,10)]),
  (.clash (1,5) [(1,1),(-1,10)]),
  (.clash (0,2) [(-1,0),(1,3),(1,4),(1,10)]),
  (.clash (0,8) [(-1,0),(1,2),(1,5),(1,10)]),
  (.clash (0,6) [(1,1),(1,3),(-1,5),(-1,10)]),
  (.clash (1,3) [(-1,0),(1,2),(1,3),(1,4),(1,5),(-1,10)]),
  (.clash (0,8) [(-1,0),(1,1),(1,7),(1,10)]),
  (.clash (0,1) [(-1,4),(1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,7),(1,10)]),
  (.clash (0,1) [(-1,5),(1,10)]),
  (.clash (0,2) [(-1,7),(1,10)]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(4,5)] [[(1,1)],[(1,4)],[(1,5)],[(1,6)],[(1,2)],[(1,7)],[(1,8)],[(1,9)],[(1,3)],[(1,10)]]),
  (.clash (0,4) [(-1,0),(1,1),(1,7),(1,10)]),
  (.clash (0,3) [(-1,0),(1,2),(1,5),(1,10)]),
  (.clash (0,2) [(1,1),(-1,10)]),
  (.clash (0,1) [(1,2),(-1,10)]),
  (.clash (0,8) [(-1,0),(1,1),(1,2),(1,5),(1,7),(-1,10)]),
  (.clash (1,3) [(-1,0),(1,3),(1,4),(1,10)]),
  (.clash (1,5) [(-1,7),(1,10)]),
  (.link 0 [(1,6),(2,3),(3,5),(5,6),(7,8)] [[(1,1)],[(1,3)],[(1,2)],[(1,6)],[(1,5)],[(1,9)],[(1,8)],[(1,7)],[(1,4)],[(1,10)]]),
  (.clash (0,4) [(1,1),(-1,10)]),
  (.clash (0,5) [(1,1),(-1,10)]),
  (.clash (0,6) [(1,1),(-1,10)]),
  (.clash (0,6) [(-1,0),(1,2),(1,3),(1,10)]),
  (.clash (0,8) [(1,1),(-1,10)]),
  (.clash (0,3) [(-1,0),(1,2),(1,3),(1,4),(1,5),(-1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(-1,5),(1,7),(1,10)]),
  (.clash (0,2) [(1,3),(1,4),(-1,7),(-1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(1,4),(1,7),(-1,10)]),
  (.clash (0,1) [(1,3),(-1,10)]),
  (.clash (0,3) [(-1,0),(1,2),(1,3),(1,10)]),
  (.clash (1,4) [(-1,0),(1,1),(1,7),(1,10)]),
  (.clash (1,3) [(-1,0),(1,2),(1,5),(1,10)]),
  (.clash (0,3) [(1,2),(-1,10)]),
  (.clash (0,4) [(1,1),(-1,4),(1,7),(-1,10)]),
  (.clash (0,6) [(1,1),(-1,5),(1,7),(-1,10)]),
  (.clash (0,1) [(1,0),(-1,4),(-1,5),(-1,10)]),
  (.clash (0,5) [(1,2),(-1,10)]),
  (.clash (0,6) [(1,2),(-1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(1,10)]),
  (.clash (0,8) [(1,2),(-1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,3),(1,4),(-1,5),(1,10)]),
  (.clash (0,2) [(1,3),(-1,10)]),
  (.clash (0,4) [(-1,0),(1,1),(1,3),(1,10)]),
  (.clash (1,5) [(-1,0),(1,1),(1,4),(1,10)]),
  (.clash (1,4) [(-1,0),(1,1),(1,5),(1,10)]),
  (.link 0 [(1,6),(2,6),(3,6),(4,8),(5,6),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,5)],[(1,6)],[(1,9)],[(1,4)],[(1,7)],[(1,8)],[(1,10)]]),
  (.clash (1,5) [(1,0),(-1,3),(-1,7),(-1,10)]),
  (.clash (1,3) [(1,4),(-1,10)]),
  (.clash (0,5) [(1,0),(-1,5),(-1,7),(-1,10)]),
  (.clash (1,3) [(1,5),(-1,10)]),
  (.clash (1,4) [(1,1),(-1,2),(1,7),(-1,10)]),
  (.clash (0,3) [(1,3),(-1,10)]),
  (.clash (0,1) [(-1,0),(1,2),(1,3),(1,10)]),
  (.clash (0,6) [(-2,0),(1,1),(1,2),(1,3),(1,4),(1,7),(1,10)]),
  (.clash (1,4) [(1,5),(-1,10)]),
  (.clash (1,5) [(1,4),(-1,10)]),
  (.clash (0,4) [(1,3),(-1,10)]),
  (.clash (0,2) [(-1,0),(1,1),(1,3),(1,10)]),
  (.clash (0,6) [(1,3),(1,4),(-1,5),(-1,10)]),
  (.clash (0,8) [(-1,0),(1,1),(1,2),(1,10)]),
  (.clash (0,6) [(1,3),(-1,10)]),
  (.clash (0,6) [(-1,0),(1,1),(1,2),(1,10)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,10)])]

def family2 : List (List Block) := exactSet8 :: family1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step2 : Over family2 := by
  apply stage step1 exactCert8 (cs:=transitions2)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions3 : List Next := [
  (.clash (0,3) [(-1,3),(1,9)]),
  (.clash (0,2) [(-1,3),(1,9)]),
  (.clash (1,2) [(-1,1),(1,9)]),
  (.link 1 [(1,3),(2,3),(3,8),(6,8),(7,8)] [[(1,9)],[(1,2)],[(1,1)],[(1,3)],[(1,7)],[(1,6)],[(1,4)],[(1,0),(-1,6),(-1,9)],[(1,8)],[(1,5)]]),
  (.clash (0,7) [(-1,4),(1,9)]),
  (.clash (0,6) [(-1,4),(1,9)]),
  (.clash (1,6) [(-1,2),(1,9)]),
  (.clash (0,1) [(-1,3),(1,9)]),
  (.clash (0,6) [(-1,5),(1,9)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5),(2,9)]),
  (.clash (1,3) [(1,1),(1,4),(-1,6),(-1,9)]),
  (.clash (0,3) [(1,1),(1,2),(-1,6),(-1,9)]),
  (.clash (0,6) [(-1,6),(1,9)]),
  (.clash (0,8) [(-1,0),(1,1),(1,4),(1,9)]),
  (.clash (0,4) [(-1,6),(1,9)]),
  (.link 1 [(3,8),(4,7),(5,7),(6,8),(7,8)] [[(1,1)],[(1,2)],[(1,9)],[(1,3)],[(1,0),(-1,5),(-1,9)],[(1,4)],[(1,5)],[(1,7)],[(1,8)],[(1,6)]]),
  (.clash (0,1) [(-1,0),(1,1),(-1,2),(-1,3),(1,4),(1,5),(2,9)]),
  (.clash (0,7) [(-1,0),(1,2),(1,3),(1,9)]),
  (.clash (0,3) [(-1,6),(1,9)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,2),(1,3),(-1,4),(1,5),(2,9)]),
  (.clash (0,1) [(1,0),(1,1),(1,2),(-1,3),(-1,4),(-1,5),(-2,9)]),
  (.clash (0,2) [(-1,5),(1,9)]),
  (.clash (0,4) [(-1,0),(1,2),(1,3),(1,9)]),
  (.clash (0,3) [(-1,0),(1,1),(1,4),(1,9)]),
  (.clash (0,1) [(-1,4),(1,9)]),
  (.clash (1,6) [(1,0),(-1,5),(-1,6),(-1,9)]),
  (.clash (0,1) [(1,1),(-1,9)]),
  (.clash (1,6) [(-1,5),(1,9)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(-2,9)]),
  (.clash (0,3) [(1,1),(1,4),(-1,6),(-1,9)]),
  (.clash (0,4) [(1,2),(1,3),(-1,6),(-1,9)]),
  (.clash (1,6) [(-1,6),(1,9)]),
  (.clash (0,7) [(-1,0),(1,1),(1,2),(1,9)]),
  (.clash (0,3) [(1,1),(-1,3),(-1,6),(1,9)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(-1,3),(-1,4),(1,5),(2,9)]),
  (.clash (0,1) [(1,0),(-1,1),(1,2),(1,3),(-1,4),(-1,5),(-2,9)]),
  (.clash (1,7) [(-1,0),(1,2),(1,3),(1,9)]),
  (.clash (1,3) [(-1,6),(1,9)]),
  (.clash (0,1) [(1,0),(1,1),(-1,2),(-1,3),(1,4),(-1,5),(-2,9)]),
  (.link 1 [(3,8),(4,7),(5,7),(6,8),(7,8)] [[(1,1)],[(1,2)],[(1,0),(-1,5),(-1,9)],[(1,3)],[(1,9)],[(1,4)],[(1,5)],[(1,7)],[(1,8)],[(1,6)]]),
  (.clash (1,2) [(-1,5),(1,9)]),
  (.clash (0,3) [(-1,0),(1,1),(1,2),(1,9)]),
  (.clash (1,3) [(-1,0),(1,1),(1,4),(1,9)]),
  (.clash (0,1) [(1,2),(-1,9)]),
  (.clash (0,6) [(1,0),(-1,5),(-1,6),(-1,9)]),
  (.clash (0,3) [(1,1),(-1,9)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(-1,3),(1,4),(-1,5),(2,9)]),
  (.clash (1,6) [(1,3),(-1,9)]),
  (.clash (1,7) [(1,3),(-1,9)]),
  (.clash (0,7) [(1,2),(1,3),(-1,4),(-1,9)]),
  (.clash (0,1) [(1,0),(1,1),(-1,2),(-1,3),(-1,4),(1,5),(-2,9)]),
  (.clash (0,6) [(1,1),(-1,9)]),
  (.clash (0,7) [(1,1),(-1,9)]),
  (.clash (0,8) [(1,1),(-1,9)]),
  (.clash (1,6) [(1,0),(-1,2),(-1,6),(-1,9)]),
  (.clash (0,6) [(1,0),(-1,4),(-1,6),(-1,9)]),
  (.clash (1,2) [(1,4),(-1,9)]),
  (.clash (0,2) [(1,2),(-1,9)]),
  (.link 1 [(1,3),(2,3),(3,8),(6,8),(7,8)] [[(1,0),(-1,6),(-1,9)],[(1,2)],[(1,1)],[(1,3)],[(1,7)],[(1,6)],[(1,4)],[(1,9)],[(1,8)],[(1,5)]]),
  (.clash (0,3) [(-1,0),(1,1),(1,2),(1,4),(-1,6),(1,9)]),
  (.clash (1,6) [(1,0),(-1,2),(-1,5),(-1,9)]),
  (.clash (0,6) [(1,0),(-1,4),(-1,5),(-1,9)]),
  (.clash (0,6) [(1,1),(-1,5),(-1,6),(1,9)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(1,9)]),
  (.clash (1,3) [(1,4),(-1,9)]),
  (.clash (0,3) [(1,2),(-1,9)]),
  (.clash (1,2) [(1,0),(-1,1),(-1,5),(-1,9)]),
  (.clash (1,6) [(1,3),(-1,5),(-1,6),(1,9)]),
  (.clash (0,1) [(1,0),(-1,3),(-1,4),(-1,9)]),
  (.clash (0,3) [(1,1),(-1,3),(1,4),(-1,9)]),
  (.clash (0,4) [(1,2),(-1,9)]),
  (.clash (0,2) [(1,0),(-1,3),(-1,5),(-1,9)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(1,3),(-1,4),(-1,5),(2,9)]),
  (.clash (0,1) [(1,0),(-1,1),(1,2),(-1,3),(-1,4),(1,5),(-2,9)]),
  (.clash (0,3) [(1,0),(-1,3),(-1,6),(-1,9)]),
  (.clash (0,7) [(1,2),(-1,9)])]

def family3 : List (List Block) := exactSet7 :: family2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step3 : Over family3 := by
  apply stage step2 exactCert7 (cs:=transitions3)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions4 : List Next := [
  (.clash (0,6) [(-1,3),(1,8)]),
  (.clash (3,4) [(-1,1),(1,8)]),
  (.clash (1,8) [(-1,2),(1,8)]),
  (.clash (0,2) [(-1,3),(1,8)]),
  (.clash (2,6) [(1,1),(1,4),(-1,7),(-1,8)]),
  (.clash (0,6) [(1,1),(1,2),(-1,7),(-1,8)]),
  (.link 1 [(2,3),(3,4),(5,8),(6,7)] [[(1,1)],[(1,8)],[(1,2)],[(1,3)],[(1,0),(-1,7),(-1,8)],[(1,5)],[(1,6)],[(1,7)],[(1,4)]]),
  (.clash (1,2) [(1,1),(-1,8)]),
  (.clash (0,7) [(-1,4),(1,8)]),
  (.clash (0,1) [(-1,3),(1,8)]),
  (.clash (0,5) [(-1,4),(1,8)]),
  (.clash (1,4) [(1,2),(1,3),(-1,7),(-1,8)]),
  (.clash (0,7) [(-1,0),(1,2),(1,3),(1,8)]),
  (.clash (3,8) [(-1,2),(1,8)]),
  (.clash (0,8) [(-1,0),(1,1),(1,4),(1,8)]),
  (.clash (0,4) [(-1,0),(1,2),(1,3),(1,8)]),
  (.clash (0,6) [(-1,0),(1,1),(1,4),(1,8)]),
  (.clash (0,6) [(-1,7),(1,8)]),
  (.clash (0,5) [(-1,7),(1,8)]),
  (.clash (0,3) [(-1,0),(1,2),(1,3),(1,8)]),
  (.clash (1,8) [(1,1),(-1,8)]),
  (.clash (0,4) [(-1,7),(1,8)]),
  (.clash (0,2) [(-1,4),(1,8)]),
  (.link 0 [(0,1),(1,3),(2,4),(3,7),(4,7),(7,8)] [[(1,1)],[(1,3)],[(1,5)],[(1,6)],[(1,7)],[(1,8)],[(1,4)],[(1,2)]]),
  (.clash (0,3) [(-1,0),(1,1),(1,4),(1,8)]),
  (.clash (3,6) [(1,0),(-1,3),(-1,7),(-1,8)]),
  (.clash (3,6) [(-1,3),(1,8)]),
  (.clash (0,2) [(1,1),(-1,8)]),
  (.clash (0,3) [(-1,0),(1,1),(1,2),(1,3),(1,4),(-1,8)]),
  (.clash (0,6) [(1,1),(1,4),(-1,7),(-1,8)]),
  (.clash (0,4) [(1,2),(1,3),(-1,7),(-1,8)]),
  (.clash (0,3) [(1,1),(-1,8)]),
  (.link 0 [(1,2),(3,6),(5,6)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,8)],[(1,7)],[(1,6)],[(1,5)]]),
  (.clash (1,8) [(-1,0),(1,1),(1,4),(1,8)]),
  (.clash (1,4) [(-1,0),(1,2),(1,3),(1,8)]),
  (.clash (0,5) [(1,0),(-1,4),(-1,7),(-1,8)]),
  (.clash (0,5) [(1,1),(-1,8)]),
  (.clash (0,6) [(1,1),(-1,8)]),
  (.clash (0,7) [(1,1),(-1,8)]),
  (.clash (0,8) [(1,1),(-1,8)]),
  (.clash (1,4) [(-1,7),(1,8)]),
  (.clash (1,2) [(-1,4),(1,8)]),
  (.clash (0,1) [(1,2),(-1,8)]),
  (.clash (2,7) [(1,3),(-1,8)]),
  (.clash (0,7) [(1,2),(1,3),(-1,4),(-1,8)]),
  (.link 1 [(2,3),(3,4),(5,8),(6,7)] [[(1,1)],[(1,0),(-1,7),(-1,8)],[(1,2)],[(1,3)],[(1,8)],[(1,5)],[(1,6)],[(1,7)],[(1,4)]]),
  (.clash (2,7) [(-1,0),(1,2),(1,3),(1,8)]),
  (.clash (3,7) [(-1,4),(1,8)]),
  (.clash (0,7) [(-1,0),(1,1),(1,2),(1,8)]),
  (.clash (0,6) [(-1,0),(1,1),(1,2),(1,8)]),
  (.clash (2,6) [(-1,0),(1,1),(1,4),(1,8)]),
  (.clash (2,6) [(-1,7),(1,8)]),
  (.clash (1,4) [(1,3),(-1,8)]),
  (.clash (1,8) [(1,1),(-1,2),(1,4),(-1,8)]),
  (.link 0 [(1,3),(2,8),(3,6),(4,5),(5,8),(6,8)] [[(1,2)],[(1,1)],[(1,6)],[(1,5)],[(1,8)],[(1,7)],[(1,3)],[(1,4)]]),
  (.clash (0,6) [(1,1),(-1,3),(-1,7),(1,8)]),
  (.clash (0,2) [(1,2),(-1,8)]),
  (.clash (0,3) [(-1,0),(1,1),(1,2),(1,8)]),
  (.clash (1,8) [(1,3),(-1,8)]),
  (.clash (3,4) [(1,0),(-1,1),(-1,7),(-1,8)]),
  (.clash (3,6) [(-1,7),(1,8)]),
  (.clash (0,6) [(-1,0),(1,1),(1,2),(1,4),(-1,7),(1,8)]),
  (.clash (0,2) [(1,0),(-1,3),(-1,4),(-1,8)]),
  (.clash (3,4) [(-1,7),(1,8)]),
  (.clash (1,8) [(-1,0),(1,1),(1,3),(1,8)]),
  (.clash (0,3) [(1,2),(-1,8)]),
  (.clash (0,2) [(-1,0),(1,1),(1,2),(1,8)]),
  (.clash (0,6) [(1,0),(-1,3),(-1,7),(-1,8)]),
  (.clash (0,6) [(1,1),(-1,3),(1,4),(-1,8)]),
  (.clash (0,4) [(1,2),(-1,8)]),
  (.clash (3,6) [(1,0),(-1,2),(-1,3),(-1,8)]),
  (.clash (3,4) [(1,0),(-1,1),(-1,4),(-1,8)]),
  (.clash (3,8) [(1,0),(-1,2),(-1,3),(-1,8)]),
  (.clash (2,6) [(1,4),(-1,8)]),
  (.clash (0,6) [(1,2),(-1,8)]),
  (.clash (0,7) [(1,2),(-1,8)]),
  (.clash (3,7) [(1,0),(-1,1),(-1,4),(-1,8)])]

def family4 : List (List Block) := exactSet4 :: family3

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step4 : Over family4 := by
  apply stage step3 exactCert4 (cs:=transitions4)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions5 : List Next := [
  (.clash (0,3) [(-1,2),(1,8)]),
  (.clash (0,2) [(-1,2),(1,8)]),
  (.clash (0,5) [(-1,0),(-1,3),(1,5),(1,7),(2,8)]),
  (.clash (2,3) [(-1,0),(1,4),(1,5),(1,8)]),
  (.clash (2,3) [(1,1),(1,5),(-1,7),(-1,8)]),
  (.clash (0,4) [(-1,3),(1,8)]),
  (.clash (0,1) [(-1,2),(1,8)]),
  (.clash (0,7) [(-1,4),(1,8)]),
  (.clash (6,8) [(1,0),(-1,3),(-1,7),(-1,8)]),
  (.clash (0,5) [(-1,0),(1,3),(-1,5),(1,7),(2,8)]),
  (.clash (0,4) [(-1,4),(1,8)]),
  (.clash (0,6) [(-1,5),(1,8)]),
  (.clash (0,5) [(-1,0),(1,1),(1,5),(1,8)]),
  (.clash (0,4) [(-1,0),(1,1),(1,5),(1,8)]),
  (.clash (4,5) [(-1,0),(1,3),(1,4),(1,8)]),
  (.clash (0,5) [(-1,0),(1,3),(1,5),(-1,7),(2,8)]),
  (.clash (0,7) [(-1,7),(1,8)]),
  (.clash (0,3) [(-1,0),(1,1),(1,5),(1,8)]),
  (.clash (3,5) [(-1,0),(1,2),(1,7),(1,8)]),
  (.clash (0,2) [(-1,4),(1,8)]),
  (.clash (0,1) [(-1,3),(1,8)]),
  (.clash (1,7) [(1,0),(-1,4),(-1,7),(-1,8)]),
  (.clash (1,5) [(1,1),(-1,8)]),
  (.clash (2,6) [(-1,0),(1,2),(1,4),(1,8)]),
  (.clash (1,5) [(-1,0),(1,2),(1,3),(1,8)]),
  (.clash (0,2) [(-1,5),(1,8)]),
  (.clash (0,3) [(-1,7),(1,8)]),
  (.clash (1,7) [(1,2),(1,3),(-1,7),(-1,8)]),
  (.clash (3,5) [(1,2),(-1,8)]),
  (.clash (0,3) [(1,1),(1,5),(-1,7),(-1,8)]),
  (.clash (0,2) [(1,1),(-1,8)]),
  (.clash (1,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,8)]),
  (.clash (1,5) [(-1,0),(1,1),(1,5),(1,8)]),
  (.clash (0,2) [(1,0),(-1,4),(-1,5),(-1,8)]),
  (.clash (2,6) [(1,2),(-1,8)]),
  (.clash (0,3) [(1,1),(-1,8)]),
  (.clash (1,7) [(1,2),(1,3),(-1,4),(-1,8)]),
  (.clash (0,5) [(1,0),(1,3),(-1,5),(-1,7),(-2,8)]),
  (.clash (6,8) [(-1,3),(1,8)]),
  (.clash (0,4) [(1,1),(-1,8)]),
  (.clash (0,7) [(1,0),(-1,4),(-1,7),(-1,8)]),
  (.clash (0,5) [(1,1),(-1,8)]),
  (.clash (4,5) [(1,3),(-1,8)]),
  (.clash (0,6) [(1,1),(-1,8)]),
  (.clash (0,4) [(1,1),(-1,4),(1,5),(-1,8)]),
  (.clash (0,5) [(-1,0),(2,1),(1,3),(1,5),(1,7),(-2,8)]),
  (.clash (0,2) [(1,1),(-1,2),(-1,4),(1,8)]),
  (.clash (1,5) [(1,2),(-1,8)]),
  (.clash (1,5) [(-1,0),(1,1),(1,3),(1,8)]),
  (.clash (1,7) [(1,2),(-1,8)]),
  (.clash (0,3) [(1,1),(-1,2),(-1,7),(1,8)]),
  (.clash (2,3) [(-1,0),(1,1),(1,5),(1,8)]),
  (.clash (2,3) [(1,4),(1,5),(-1,7),(-1,8)]),
  (.clash (0,4) [(1,1),(-1,3),(-1,4),(1,8)]),
  (.clash (0,5) [(1,0),(-1,3),(1,5),(-1,7),(-2,8)]),
  (.clash (4,5) [(1,4),(-1,8)]),
  (.clash (5,6) [(-1,5),(1,8)]),
  (.clash (0,4) [(1,1),(-1,3),(1,5),(-1,8)]),
  (.clash (2,3) [(-1,7),(1,8)]),
  (.clash (5,6) [(1,0),(-1,1),(-1,5),(-1,8)]),
  (.clash (2,3) [(1,4),(-1,8)]),
  (.clash (0,5) [(-1,0),(2,1),(-1,3),(1,5),(-1,7),(2,8)]),
  (.clash (0,4) [(1,0),(-1,3),(-1,4),(-1,8)]),
  (.clash (0,5) [(1,0),(-1,3),(-1,5),(1,7),(-2,8)]),
  (.clash (2,3) [(-1,0),(1,1),(1,4),(1,5),(-1,7),(1,8)]),
  (.clash (6,8) [(-1,7),(1,8)]),
  (.clash (2,3) [(1,5),(-1,8)]),
  (.clash (0,3) [(1,0),(-1,2),(-1,7),(-1,8)]),
  (.clash (0,2) [(1,0),(-1,2),(-1,5),(-1,8)]),
  (.clash (1,5) [(1,3),(-1,8)]),
  (.clash (2,6) [(1,4),(-1,8)]),
  (.clash (1,5) [(-1,0),(1,1),(1,2),(1,8)]),
  (.clash (1,7) [(1,3),(-1,8)]),
  (.clash (0,1) [(1,0),(-1,2),(-1,3),(-1,8)]),
  (.clash (0,2) [(1,0),(-1,2),(-1,4),(-1,8)]),
  (.clash (3,5) [(1,7),(-1,8)]),
  (.clash (0,3) [(1,1),(-1,2),(1,5),(-1,8)])]

def family5 : List (List Block) := exactSet5 :: family4

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step5 : Over family5 := by
  apply stage step4 exactCert5 (cs:=transitions5)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions6 : List Next := [
  (.clash (3,4) [(5,0),(-2,4),(-2,5),(-3,6),(-3,7),(-5,8)]),
  (.clash (2,4) [(3,0),(-1,2),(-1,3),(-2,6),(-2,7),(-3,8)]),
  (.clash (2,3) [(-1,0),(1,2),(1,3),(1,8)]),
  (.clash (2,8) [(1,0),(-1,5),(-1,7),(-1,8)]),
  (.clash (2,7) [(1,0),(-1,5),(-1,6),(-1,8)]),
  (.clash (2,6) [(1,0),(-1,4),(-1,7),(-1,8)]),
  (.clash (2,5) [(-1,0),(1,1),(1,3),(1,8)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,6),(1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,4),(1,5),(2,8)]),
  (.clash (0,1) [(-1,0),(-1,2),(1,5),(1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(-1,3),(1,5),(1,6),(2,8)]),
  (.clash (0,1) [(-1,0),(-1,3),(1,4),(1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(-1,2),(1,4),(1,6),(2,8)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,2),(1,3),(2,8)]),
  (.clash (0,1) [(-1,0),(1,3),(-1,4),(1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(1,2),(-1,4),(1,6),(2,8)]),
  (.clash (0,1) [(-1,0),(1,2),(-1,5),(1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(1,3),(-1,5),(1,6),(2,8)]),
  (.clash (0,1) [(-1,0),(1,3),(1,5),(-1,6),(2,8)]),
  (.clash (0,1) [(-1,0),(1,2),(1,5),(-1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(1,2),(1,4),(-1,6),(2,8)]),
  (.clash (0,1) [(-1,0),(1,3),(1,4),(-1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(1,1),(-1,4),(1,5),(2,8)]),
  (.clash (0,1) [(-1,0),(1,1),(-1,6),(1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(1,1),(-1,2),(1,3),(2,8)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(-1,3),(2,8)]),
  (.clash (0,1) [(-1,0),(1,1),(1,6),(-1,7),(2,8)]),
  (.clash (0,1) [(-1,0),(1,1),(1,4),(-1,5),(2,8)]),
  (.clash (0,1) [(1,0),(1,1),(-1,6),(-1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(1,1),(-1,4),(-1,5),(-2,8)]),
  (.clash (0,1) [(1,0),(1,2),(-1,5),(-1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(1,3),(-1,5),(-1,6),(-2,8)]),
  (.clash (0,1) [(1,0),(1,3),(-1,4),(-1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(1,2),(-1,4),(-1,6),(-2,8)]),
  (.clash (0,1) [(1,0),(1,1),(-1,2),(-1,3),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,3),(1,4),(-1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,2),(1,4),(-1,6),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,2),(1,5),(-1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,3),(1,5),(-1,6),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,3),(-1,5),(1,6),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,2),(-1,5),(1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,2),(-1,4),(1,6),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,3),(-1,4),(1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,1),(1,4),(-1,5),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,1),(1,6),(-1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,1),(1,2),(-1,3),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,2),(1,3),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,6),(1,7),(-2,8)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,4),(1,5),(-2,8)]),
  (.clash (2,6) [(1,1),(1,2),(-1,7),(-1,8)]),
  (.clash (2,5) [(-1,4),(1,8)]),
  (.clash (2,8) [(1,1),(1,3),(-1,7),(-1,8)]),
  (.clash (2,7) [(1,1),(1,2),(-1,6),(-1,8)]),
  (.clash (2,7) [(1,1),(1,2),(-1,5),(-1,8)]),
  (.clash (2,8) [(1,1),(1,3),(-1,5),(-1,8)]),
  (.clash (2,5) [(-1,6),(1,8)]),
  (.clash (2,6) [(1,1),(1,2),(-1,4),(-1,8)]),
  (.clash (2,3) [(-1,4),(1,8)]),
  (.clash (2,4) [(2,2),(2,3),(1,6),(-2,7),(-3,8)]),
  (.clash (2,4) [(2,2),(2,3),(-2,6),(1,7),(-3,8)]),
  (.clash (2,3) [(-1,5),(1,8)]),
  (.clash (2,5) [(1,3),(-1,4),(-1,6),(1,8)]),
  (.clash (2,6) [(1,1),(-1,8)]),
  (.clash (2,7) [(1,1),(-1,8)]),
  (.clash (2,8) [(1,1),(-1,8)]),
  (.clash (3,4) [(3,4),(3,5),(2,6),(-3,7),(-5,8)]),
  (.clash (2,3) [(1,3),(-1,4),(-1,5),(1,8)]),
  (.clash (2,3) [(1,2),(-1,4),(-1,5),(1,8)]),
  (.clash (3,4) [(3,4),(3,5),(-3,6),(2,7),(-5,8)]),
  (.clash (3,4) [(3,4),(-2,5),(2,6),(2,7),(-5,8)]),
  (.clash (2,4) [(2,2),(-1,3),(1,6),(1,7),(-3,8)]),
  (.clash (2,4) [(-1,2),(2,3),(1,6),(1,7),(-3,8)]),
  (.clash (3,4) [(-2,4),(3,5),(2,6),(2,7),(-5,8)]),
  (.clash (2,5) [(1,1),(-1,4),(-1,6),(1,8)]),
  (.clash (2,6) [(1,2),(-1,8)]),
  (.clash (2,7) [(1,2),(-1,8)]),
  (.clash (2,8) [(1,3),(-1,8)])]

def family6 : List (List Block) := exactSet6 :: family5

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step6 : Over family6 := by
  apply stage step5 exactCert6 (cs:=transitions6)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions7 : List Next := [
  (.clash (1,8) [(-1,2),(1,7)]),
  (.clash (0,7) [(-1,3),(1,7)]),
  (.clash (2,5) [(1,1),(-1,7)]),
  (.clash (2,6) [(1,1),(-1,7)]),
  (.clash (0,4) [(-1,3),(1,7)]),
  (.clash (1,3) [(-1,2),(1,7)]),
  (.clash (1,3) [(1,1),(-1,7)]),
  (.clash (1,4) [(1,1),(-1,7)]),
  (.clash (0,6) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (0,5) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (1,7) [(1,1),(-1,7)]),
  (.clash (1,8) [(1,1),(-1,7)]),
  (.clash (0,6) [(-1,5),(1,7)]),
  (.clash (5,8) [(-1,2),(1,7)]),
  (.clash (0,4) [(-1,5),(1,7)]),
  (.clash (7,8) [(-1,2),(1,7)]),
  (.link 2 [(0,1),(1,2),(2,6),(3,8),(4,6),(5,6),(7,8)] [[(1,1)],[(1,3)],[(1,4)],[(1,5)],[(1,2)],[(1,6)],[(1,7)]]),
  (.clash (0,3) [(-1,5),(1,7)]),
  (.clash (0,1) [(-1,3),(1,7)]),
  (.clash (3,4) [(1,2),(-1,7)]),
  (.clash (0,2) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (0,8) [(-1,0),(1,1),(1,5),(1,7)]),
  (.clash (0,7) [(-1,0),(1,1),(1,5),(1,7)]),
  (.link 2 [(0,1),(1,2),(2,5),(4,5),(5,7),(7,8)] [[(1,1)],[(1,3)],[(1,4)],[(1,6)],[(1,2)],[(1,5)],[(1,7)]]),
  (.clash (3,6) [(1,2),(-1,7)]),
  (.clash (0,5) [(-1,0),(1,1),(1,5),(1,7)]),
  (.clash (0,3) [(1,1),(-1,7)]),
  (.clash (0,4) [(1,1),(-1,7)]),
  (.clash (0,5) [(1,1),(-1,7)]),
  (.clash (0,6) [(1,1),(-1,7)]),
  (.clash (0,7) [(1,1),(-1,7)]),
  (.clash (0,8) [(1,1),(-1,7)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,3),(1,5),(-1,7)]),
  (.link 2 [(1,2),(2,6),(3,7),(4,6),(5,7),(6,7)] [[(1,1)],[(1,2)],[(1,4)],[(1,5)],[(1,3)],[(1,6)],[(1,7)]]),
  (.clash (1,4) [(-1,5),(1,7)]),
  (.clash (3,4) [(-1,3),(1,7)]),
  (.clash (0,1) [(1,2),(-1,7)]),
  (.clash (5,7) [(-1,3),(1,7)]),
  (.clash (1,3) [(-1,5),(1,7)]),
  (.clash (7,8) [(1,3),(-1,7)]),
  (.clash (1,2) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (1,8) [(-1,0),(1,1),(1,5),(1,7)]),
  (.clash (1,7) [(-1,0),(1,1),(1,5),(1,7)]),
  (.clash (4,6) [(1,3),(-1,7)]),
  (.link 2 [(1,2),(2,5),(3,4),(4,5),(5,8)] [[(1,1)],[(1,2)],[(1,4)],[(1,6)],[(1,3)],[(1,5)],[(1,7)]]),
  (.clash (0,6) [(1,2),(1,3),(-1,5),(-1,7)]),
  (.clash (2,6) [(-1,5),(1,7)]),
  (.clash (3,6) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (0,7) [(1,1),(-1,3),(1,5),(-1,7)]),
  (.link 2 [(2,4),(3,5),(6,7)] [[(1,1)],[(1,2)],[(1,3)],[(1,5)],[(1,4)],[(1,6)],[(1,7)]]),
  (.clash (0,2) [(1,2),(-1,7)]),
  (.clash (4,6) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (1,8) [(1,1),(-1,2),(1,5),(-1,7)]),
  (.clash (1,2) [(1,3),(-1,7)]),
  (.link 2 [(2,7),(3,6),(4,7),(5,8),(6,7),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,6)],[(1,4)],[(1,5)],[(1,7)]]),
  (.clash (1,3) [(1,0),(-1,2),(-1,5),(-1,7)]),
  (.clash (0,4) [(1,0),(-1,3),(-1,5),(-1,7)]),
  (.clash (5,7) [(1,0),(-1,2),(-1,3),(-1,7)]),
  (.clash (5,8) [(1,0),(-1,2),(-1,3),(-1,7)]),
  (.clash (2,5) [(-1,0),(1,1),(1,5),(1,7)]),
  (.clash (5,6) [(-1,5),(1,7)]),
  (.clash (1,3) [(1,3),(-1,7)]),
  (.clash (0,4) [(1,2),(-1,7)]),
  (.clash (1,8) [(-1,0),(1,1),(1,3),(1,7)]),
  (.clash (3,8) [(-1,0),(1,1),(1,5),(1,7)]),
  (.clash (0,5) [(1,2),(-1,7)]),
  (.clash (4,7) [(1,5),(-1,7)]),
  (.clash (0,6) [(1,2),(-1,7)]),
  (.clash (0,7) [(1,2),(-1,7)]),
  (.clash (0,7) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (0,6) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (4,7) [(-1,0),(1,1),(1,5),(1,7)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (3,8) [(1,5),(-1,7)]),
  (.clash (1,8) [(1,3),(-1,7)]),
  (.clash (0,4) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (1,3) [(-1,0),(1,1),(1,3),(1,7)]),
  (.clash (5,6) [(1,0),(-1,1),(-1,5),(-1,7)])]

def family7 : List (List Block) := exactSet0 :: family6

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step7 : Over family7 := by
  apply stage step6 exactCert0 (cs:=transitions7)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions8 : List Next := [
  (.clash (2,4) [(-1,1),(1,7)]),
  (.clash (2,7) [(-1,0),(1,3),(1,4),(1,7)]),
  (.clash (0,6) [(-1,2),(1,7)]),
  (.clash (0,5) [(-1,2),(1,7)]),
  (.clash (2,3) [(-1,0),(1,3),(1,4),(1,7)]),
  (.clash (2,3) [(1,1),(1,4),(-1,5),(-1,7)]),
  (.link 4 [(1,7),(2,3),(3,6),(4,6),(7,8)] [[(1,7)],[(1,1)],[(1,6)],[(1,0),(-1,2),(-1,7)],[(1,5)],[(1,3)],[(1,2)],[(1,4)]]),
  (.clash (0,6) [(-1,3),(1,7)]),
  (.clash (0,8) [(-1,4),(1,7)]),
  (.clash (0,4) [(-1,3),(1,7)]),
  (.clash (5,8) [(-1,0),(1,2),(1,5),(1,7)]),
  (.clash (0,5) [(-1,4),(1,7)]),
  (.clash (0,5) [(-1,5),(1,7)]),
  (.clash (0,4) [(-1,5),(1,7)]),
  (.clash (0,7) [(-1,0),(1,1),(1,4),(1,7)]),
  (.clash (0,6) [(-1,0),(1,1),(1,4),(1,7)]),
  (.clash (6,7) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (0,3) [(-1,5),(1,7)]),
  (.clash (0,2) [(-1,3),(1,7)]),
  (.clash (1,7) [(1,1),(-1,7)]),
  (.clash (1,8) [(1,1),(-1,7)]),
  (.clash (0,1) [(-1,2),(1,7)]),
  (.link 4 [(1,2),(2,4),(3,6),(5,6),(7,8)] [[(1,1)],[(1,7)],[(1,3)],[(1,4)],[(1,5)],[(1,2)],[(1,6)],[(1,0),(-1,3),(-1,7)]]),
  (.clash (0,2) [(-1,4),(1,7)]),
  (.clash (0,3) [(-1,0),(1,1),(1,4),(1,7)]),
  (.link 4 [(1,3),(2,4),(3,5),(4,5)] [[(1,1)],[(1,7)],[(1,5)],[(1,6)],[(1,3)],[(1,2)],[(1,4)],[(1,0),(-1,5),(-1,7)]]),
  (.clash (1,4) [(1,0),(-1,3),(-1,5),(-1,7)]),
  (.link 2 [(4,6),(5,7),(6,8),(7,8)] [[(1,1)],[(1,7)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)]]),
  (.clash (0,2) [(1,1),(-1,7)]),
  (.clash (1,8) [(-1,4),(1,7)]),
  (.clash (1,4) [(-1,3),(1,7)]),
  (.link 4 [(1,3),(2,4),(3,5),(4,5)] [[(1,1)],[(1,0),(-1,5),(-1,7)],[(1,5)],[(1,6)],[(1,3)],[(1,2)],[(1,4)],[(1,7)]]),
  (.clash (0,3) [(1,1),(1,4),(-1,5),(-1,7)]),
  (.clash (0,3) [(1,1),(-1,7)]),
  (.clash (1,4) [(-1,5),(1,7)]),
  (.clash (1,7) [(-1,0),(1,1),(1,4),(1,7)]),
  (.clash (0,2) [(1,0),(-1,3),(-1,4),(-1,7)]),
  (.link 4 [(1,2),(2,4),(3,6),(5,6),(7,8)] [[(1,1)],[(1,0),(-1,3),(-1,7)],[(1,3)],[(1,4)],[(1,5)],[(1,2)],[(1,6)],[(1,7)]]),
  (.clash (0,5) [(1,1),(-1,7)]),
  (.clash (0,6) [(1,1),(-1,7)]),
  (.clash (0,7) [(1,1),(-1,7)]),
  (.clash (0,8) [(1,1),(-1,7)]),
  (.clash (6,7) [(1,2),(-1,7)]),
  (.clash (0,6) [(1,1),(-1,3),(1,4),(-1,7)]),
  (.clash (0,5) [(1,0),(-1,4),(-1,5),(-1,7)]),
  (.clash (5,8) [(1,2),(-1,7)]),
  (.clash (0,4) [(1,0),(-1,3),(-1,5),(-1,7)]),
  (.clash (1,4) [(1,2),(-1,3),(-1,5),(1,7)]),
  (.clash (2,4) [(-1,5),(1,7)]),
  (.clash (2,7) [(-1,0),(1,1),(1,4),(1,7)]),
  (.clash (1,8) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (1,7) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (2,3) [(-1,5),(1,7)]),
  (.clash (6,7) [(1,3),(-1,7)]),
  (.clash (0,6) [(1,1),(-1,2),(1,4),(-1,7)]),
  (.clash (0,6) [(1,1),(-1,2),(-1,3),(1,7)]),
  (.clash (7,8) [(-1,4),(1,7)]),
  (.clash (2,3) [(-1,0),(1,1),(1,4),(1,7)]),
  (.clash (2,3) [(1,3),(1,4),(-1,5),(-1,7)]),
  (.clash (0,5) [(1,0),(-1,2),(-1,5),(-1,7)]),
  (.clash (2,3) [(1,3),(-1,7)]),
  (.clash (0,5) [(1,0),(-1,2),(-1,4),(-1,7)]),
  (.clash (5,8) [(1,5),(-1,7)]),
  (.clash (0,5) [(1,1),(-1,2),(-1,5),(1,7)]),
  (.clash (2,3) [(-1,0),(1,1),(1,3),(1,4),(-1,5),(1,7)]),
  (.clash (2,3) [(1,4),(-1,7)]),
  (.clash (7,8) [(1,0),(-1,1),(-1,4),(-1,7)]),
  (.clash (0,6) [(1,0),(-1,2),(-1,3),(-1,7)]),
  (.clash (1,4) [(1,2),(-1,7)]),
  (.clash (3,7) [(1,5),(-1,7)]),
  (.clash (2,4) [(1,4),(-1,7)]),
  (.clash (2,7) [(1,3),(-1,7)]),
  (.clash (2,8) [(1,3),(-1,7)]),
  (.link 4 [(1,7),(2,3),(3,6),(4,6),(7,8)] [[(1,0),(-1,2),(-1,7)],[(1,1)],[(1,6)],[(1,7)],[(1,5)],[(1,3)],[(1,2)],[(1,4)]]),
  (.clash (1,7) [(1,2),(-1,7)]),
  (.clash (1,8) [(1,2),(-1,7)]),
  (.clash (2,7) [(1,4),(-1,7)]),
  (.clash (2,4) [(1,0),(-1,1),(-1,5),(-1,7)])]

def family8 : List (List Block) := exactSet1 :: family7

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step8 : Over family8 := by
  apply stage step7 exactCert1 (cs:=transitions8)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions9 : List Next := [
  (.clash (0,8) [(-1,2),(1,7)]),
  (.clash (0,5) [(-1,3),(1,7)]),
  (.link 5 [(1,2),(3,8),(5,8),(6,8)] [[(1,7)],[(1,1)],[(1,2)],[(1,4)],[(1,3)],[(1,6)],[(1,0),(-1,4),(-1,7)],[(1,5)]]),
  (.clash (0,3) [(-1,3),(1,7)]),
  (.clash (1,3) [(-1,0),(-1,1),(1,4),(1,6),(2,7)]),
  (.link 5 [(1,4),(2,7),(5,7),(6,7),(7,8)] [[(1,7)],[(1,1)],[(1,5)],[(1,6)],[(1,4)],[(1,3)],[(1,0),(-1,6),(-1,7)],[(1,2)]]),
  (.clash (0,2) [(-1,2),(1,7)]),
  (.link 5 [(1,4),(2,3),(3,7),(4,7),(5,7),(6,7),(7,8)] [[(1,7)],[(1,1)],[(1,5)],[(1,6)],[(1,3)],[(1,4)],[(1,0),(-1,6),(-1,7)],[(1,2)]]),
  (.link 5 [(3,8),(5,7),(6,7),(7,8)] [[(1,7)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,0),(-1,3),(-1,7)],[(1,5)]]),
  (.clash (0,7) [(-1,4),(1,7)]),
  (.clash (1,4) [(1,1),(1,2),(-1,6),(-1,7)]),
  (.clash (0,5) [(-1,4),(1,7)]),
  (.clash (0,1) [(-1,2),(1,7)]),
  (.clash (0,7) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (0,1) [(-1,3),(1,7)]),
  (.clash (1,3) [(1,0),(1,1),(-1,4),(-1,6),(-2,7)]),
  (.clash (0,4) [(-1,0),(1,1),(1,2),(1,7)]),
  (.link 5 [(1,2),(2,8),(3,8),(4,8),(5,8),(6,8)] [[(1,7)],[(1,1)],[(1,2)],[(1,4)],[(1,6)],[(1,3)],[(1,0),(-1,4),(-1,7)],[(1,5)]]),
  (.clash (0,8) [(-1,6),(1,7)]),
  (.clash (1,7) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (0,3) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (0,5) [(-1,6),(1,7)]),
  (.clash (0,2) [(-1,4),(1,7)]),
  (.clash (0,4) [(-1,6),(1,7)]),
  (.clash (1,4) [(-1,0),(1,2),(1,3),(1,7)]),
  (.clash (1,7) [(1,1),(1,2),(-1,4),(-1,7)]),
  (.link 5 [(2,8),(3,8),(4,7),(5,7),(6,7),(7,8)] [[(1,7)],[(1,1)],[(1,2)],[(1,3)],[(1,6)],[(1,4)],[(1,0),(-1,3),(-1,7)],[(1,5)]]),
  (.clash (1,4) [(1,2),(1,3),(-1,6),(-1,7)]),
  (.clash (4,8) [(-1,2),(1,7)]),
  (.clash (1,7) [(-1,4),(1,7)]),
  (.clash (0,4) [(1,1),(1,2),(-1,6),(-1,7)]),
  (.clash (1,3) [(-1,0),(1,1),(-1,4),(1,6),(2,7)]),
  (.clash (1,7) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (0,5) [(1,0),(-1,4),(-1,6),(-1,7)]),
  (.clash (1,4) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (1,7) [(1,2),(1,3),(-1,4),(-1,7)]),
  (.clash (1,8) [(-1,6),(1,7)]),
  (.link 5 [(1,2),(2,8),(3,8),(4,8),(5,8),(6,8)] [[(1,0),(-1,4),(-1,7)],[(1,1)],[(1,2)],[(1,4)],[(1,6)],[(1,3)],[(1,7)],[(1,5)]]),
  (.clash (1,3) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (1,3) [(-1,0),(1,1),(1,4),(-1,6),(2,7)]),
  (.clash (0,1) [(1,1),(-1,7)]),
  (.clash (1,2) [(-1,4),(1,7)]),
  (.clash (1,4) [(-1,6),(1,7)]),
  (.link 5 [(1,4),(2,3),(3,7),(4,7),(5,7),(6,7),(7,8)] [[(1,0),(-1,6),(-1,7)],[(1,1)],[(1,5)],[(1,6)],[(1,3)],[(1,4)],[(1,7)],[(1,2)]]),
  (.clash (0,7) [(1,1),(1,2),(-1,4),(-1,7)]),
  (.clash (2,7) [(1,2),(-1,7)]),
  (.clash (2,7) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (1,2) [(1,3),(-1,7)]),
  (.link 5 [(1,4),(2,7),(5,7),(6,7),(7,8)] [[(1,0),(-1,6),(-1,7)],[(1,1)],[(1,5)],[(1,6)],[(1,4)],[(1,3)],[(1,7)],[(1,2)]]),
  (.clash (1,3) [(1,0),(-1,1),(1,4),(-1,6),(-2,7)]),
  (.clash (1,3) [(1,2),(-1,7)]),
  (.clash (2,8) [(-1,6),(1,7)]),
  (.link 5 [(2,8),(3,8),(4,7),(5,7),(6,7),(7,8)] [[(1,0),(-1,3),(-1,7)],[(1,1)],[(1,2)],[(1,3)],[(1,6)],[(1,4)],[(1,7)],[(1,5)]]),
  (.clash (1,7) [(-1,0),(1,1),(1,2),(1,3),(-1,4),(1,7)]),
  (.clash (1,4) [(1,2),(-1,7)]),
  (.clash (0,2) [(1,1),(-1,7)]),
  (.clash (1,3) [(-1,0),(1,1),(2,2),(1,4),(1,6),(-2,7)]),
  (.clash (0,5) [(1,0),(-1,3),(-1,6),(-1,7)]),
  (.clash (0,3) [(1,1),(1,2),(-1,3),(-1,7)]),
  (.clash (1,7) [(1,2),(-1,7)]),
  (.clash (1,4) [(1,3),(-1,7)]),
  (.clash (0,2) [(1,0),(-1,2),(-1,4),(-1,7)]),
  (.clash (1,3) [(1,0),(-1,1),(-1,4),(1,6),(-2,7)]),
  (.clash (0,3) [(1,1),(-1,7)]),
  (.clash (1,7) [(1,3),(-1,7)]),
  (.clash (1,8) [(1,3),(-1,7)]),
  (.clash (0,8) [(1,0),(-1,2),(-1,6),(-1,7)]),
  (.link 5 [(1,2),(3,8),(5,8),(6,8)] [[(1,0),(-1,4),(-1,7)],[(1,1)],[(1,2)],[(1,4)],[(1,3)],[(1,6)],[(1,7)],[(1,5)]]),
  (.clash (4,8) [(1,0),(-1,1),(-1,2),(-1,7)]),
  (.clash (0,4) [(1,1),(-1,7)]),
  (.clash (1,3) [(-1,0),(1,1),(2,2),(-1,4),(-1,6),(2,7)]),
  (.clash (0,1) [(1,0),(-1,2),(-1,3),(-1,7)]),
  (.clash (0,5) [(1,0),(-1,3),(-1,4),(-1,7)]),
  (.clash (1,4) [(-1,0),(1,1),(1,2),(1,3),(-1,6),(1,7)]),
  (.clash (0,7) [(1,1),(-1,7)]),
  (.clash (0,8) [(1,1),(-1,7)]),
  (.clash (2,8) [(1,4),(-1,7)]),
  (.link 5 [(3,8),(5,7),(6,7),(7,8)] [[(1,0),(-1,3),(-1,7)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,7)],[(1,5)]])]

def family9 : List (List Block) := exactSet2 :: family8

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step9 : Over family9 := by
  apply stage step8 exactCert2 (cs:=transitions9)
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions10 : List Next := [
  (.clash (3,4) [(-1,0),(1,3),(1,4),(1,7)]),
  (.clash (2,4) [(1,0),(-1,5),(-1,6),(-1,7)]),
  (.clash (2,3) [(1,0),(-1,3),(-1,4),(-1,7)]),
  (.clash (2,8) [(1,0),(-1,4),(-1,6),(-1,7)]),
  (.clash (2,7) [(-1,0),(1,1),(1,2),(1,7)]),
  (.clash (2,6) [(1,0),(-1,3),(-1,6),(-1,7)]),
  (.clash (2,5) [(1,0),(-1,3),(-1,5),(-1,7)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,5),(1,6),(2,7)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,3),(1,4),(2,7)]),
  (.clash (0,1) [(-1,0),(-1,2),(1,4),(1,6),(2,7)]),
  (.clash (1,7) [(1,0),(-1,4),(-1,5),(-1,7)]),
  (.clash (1,6) [(1,0),(-1,3),(-1,6),(-1,7)]),
  (.clash (0,1) [(-1,0),(-1,2),(1,3),(1,5),(2,7)]),
  (.clash (0,2) [(-1,1),(1,7)]),
  (.clash (0,6) [(-1,3),(1,7)]),
  (.clash (0,1) [(-1,0),(1,2),(-1,3),(1,5),(2,7)]),
  (.clash (0,1) [(-1,0),(1,2),(-1,4),(1,6),(2,7)]),
  (.clash (0,7) [(-1,4),(1,7)]),
  (.clash (0,7) [(-1,5),(1,7)]),
  (.clash (0,1) [(-1,0),(1,2),(1,4),(-1,6),(2,7)]),
  (.clash (0,1) [(-1,0),(1,2),(1,3),(-1,5),(2,7)]),
  (.clash (0,6) [(-1,6),(1,7)]),
  (.clash (0,1) [(-1,0),(1,1),(-1,3),(1,4),(2,7)]),
  (.clash (0,1) [(-1,0),(1,1),(-1,5),(1,6),(2,7)]),
  (.clash (0,2) [(-1,2),(1,7)]),
  (.clash (1,2) [(1,0),(-1,1),(-1,2),(-1,7)]),
  (.clash (0,1) [(-1,0),(1,1),(1,5),(-1,6),(2,7)]),
  (.clash (0,1) [(-1,0),(1,1),(1,3),(-1,4),(2,7)]),
  (.clash (0,1) [(1,0),(1,1),(-1,5),(-1,6),(-2,7)]),
  (.clash (0,1) [(1,0),(1,1),(-1,3),(-1,4),(-2,7)]),
  (.clash (0,1) [(1,0),(1,2),(-1,4),(-1,6),(-2,7)]),
  (.clash (0,7) [(1,0),(-1,4),(-1,5),(-1,7)]),
  (.clash (0,6) [(1,0),(-1,3),(-1,6),(-1,7)]),
  (.clash (0,1) [(1,0),(1,2),(-1,3),(-1,5),(-2,7)]),
  (.clash (1,2) [(-1,1),(1,7)]),
  (.clash (1,6) [(-1,3),(1,7)]),
  (.clash (0,1) [(1,0),(-1,2),(1,3),(-1,5),(-2,7)]),
  (.clash (0,1) [(1,0),(-1,2),(1,4),(-1,6),(-2,7)]),
  (.clash (1,7) [(-1,4),(1,7)]),
  (.clash (1,7) [(-1,5),(1,7)]),
  (.clash (0,1) [(1,0),(-1,2),(-1,4),(1,6),(-2,7)]),
  (.clash (0,1) [(1,0),(-1,2),(-1,3),(1,5),(-2,7)]),
  (.clash (1,6) [(-1,6),(1,7)]),
  (.clash (0,1) [(1,0),(-1,1),(1,3),(-1,4),(-2,7)]),
  (.clash (0,1) [(1,0),(-1,1),(1,5),(-1,6),(-2,7)]),
  (.clash (1,2) [(-1,2),(1,7)]),
  (.clash (0,2) [(1,0),(-1,1),(-1,2),(-1,7)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,5),(1,6),(-2,7)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,3),(1,4),(-2,7)]),
  (.clash (2,6) [(1,1),(1,2),(-1,6),(-1,7)]),
  (.clash (2,5) [(-1,3),(1,7)]),
  (.clash (2,8) [(-1,4),(1,7)]),
  (.clash (2,7) [(-1,4),(1,7)]),
  (.clash (2,7) [(-1,5),(1,7)]),
  (.clash (2,8) [(-1,6),(1,7)]),
  (.clash (2,5) [(-1,5),(1,7)]),
  (.clash (2,6) [(1,1),(1,2),(-1,3),(-1,7)]),
  (.clash (2,3) [(-1,3),(1,7)]),
  (.clash (2,4) [(-1,5),(1,7)]),
  (.link 3 [] [[(1,1)],[(1,2)],[(1,7)],[(1,3)],[(1,4)],[(1,5)],[(1,6)]]),
  (.clash (2,4) [(-1,6),(1,7)]),
  (.clash (2,3) [(-1,4),(1,7)]),
  (.clash (2,5) [(1,1),(-1,7)]),
  (.clash (2,6) [(1,1),(-1,7)]),
  (.clash (2,7) [(1,2),(-1,4),(-1,5),(1,7)]),
  (.clash (2,8) [(1,1),(-1,7)]),
  (.clash (3,4) [(-1,5),(1,7)]),
  (.clash (2,3) [(1,2),(-1,7)]),
  (.clash (2,3) [(1,2),(-1,3),(-1,4),(1,7)]),
  (.clash (3,4) [(-1,6),(1,7)]),
  (.clash (3,4) [(1,4),(-1,5),(-1,6),(1,7)]),
  (.clash (2,4) [(1,2),(-1,7)]),
  (.clash (2,4) [(1,2),(-1,5),(-1,6),(1,7)]),
  (.clash (3,4) [(1,3),(-1,5),(-1,6),(1,7)]),
  (.clash (2,5) [(1,1),(-1,3),(-1,5),(1,7)]),
  (.clash (2,6) [(1,2),(-1,7)]),
  (.clash (2,7) [(1,1),(-1,4),(-1,5),(1,7)]),
  (.clash (2,8) [(1,1),(-1,4),(-1,6),(1,7)])]

def family10 : List (List Block) := exactSet3 :: family9

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step10 : Over family10 := by
  apply stage step9 exactCert3 (cs:=transitions10)
  decide +kernel

def initial11 : List Block := [(0,5,6),(1,2,8),(2,3,5),(3,4,7),(4,5,8)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions11 : List Next := [
  (.clash (0,8) [(-1,2),(1,6)]),
  (.link 6 [(2,8),(3,7),(4,7),(6,8)] [[(1,6)],[(1,1)],[(1,2)],[(1,5)],[(1,4)],[(1,0),(-1,5),(-1,6)],[(1,3)]]),
  (.link 6 [(3,7),(6,8)] [[(1,6)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,0),(-1,3),(-1,6)],[(1,5)]]),
  (.clash (1,6) [(-1,1),(1,6)]),
  (.clash (1,5) [(-1,1),(1,6)]),
  (.clash (5,6) [(-1,0),(1,3),(1,5),(1,6)]),
  (.clash (0,2) [(-1,2),(1,6)]),
  (.clash (0,5) [(-1,3),(1,6)]),
  (.link 2 [(0,1),(1,8),(2,8),(4,8),(6,8)] [[(1,2)],[(1,5)],[(1,6)],[(1,1)],[(1,3)],[(1,4)]]),
  (.clash (0,3) [(-1,3),(1,6)]),
  (.clash (1,4) [(1,1),(1,2),(-1,5),(-1,6)]),
  (.link 6 [(1,6),(2,6),(3,4),(4,5),(5,6),(7,8)] [[(1,1)],[(1,6)],[(1,0),(-1,5),(-1,6)],[(1,2)],[(1,5)],[(1,4)],[(1,3)]]),
  (.clash (0,1) [(-1,2),(1,6)]),
  (.clash (0,7) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (0,2) [(-1,3),(1,6)]),
  (.clash (3,5) [(-1,1),(1,6)]),
  (.clash (0,4) [(-1,0),(1,1),(1,2),(1,6)]),
  (.link 2 [(0,1),(1,2),(3,4),(4,8),(6,8)] [[(1,2)],[(1,3)],[(1,6)],[(1,1)],[(1,5)],[(1,4)]]),
  (.clash (0,8) [(-1,5),(1,6)]),
  (.clash (2,7) [(-1,0),(1,2),(1,3),(1,6)]),
  (.clash (0,3) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (0,5) [(-1,5),(1,6)]),
  (.clash (6,7) [(1,1),(-1,6)]),
  (.clash (0,4) [(-1,5),(1,6)]),
  (.clash (1,5) [(1,0),(-1,3),(-1,5),(-1,6)]),
  (.clash (1,3) [(1,1),(1,2),(-1,3),(-1,6)]),
  (.link 6 [(1,6),(2,6),(4,5),(5,8),(6,8),(7,8)] [[(1,1)],[(1,6)],[(1,0),(-1,3),(-1,6)],[(1,2)],[(1,3)],[(1,4)],[(1,5)]]),
  (.clash (1,5) [(-1,3),(1,6)]),
  (.clash (4,8) [(-1,2),(1,6)]),
  (.clash (1,3) [(-1,3),(1,6)]),
  (.clash (0,4) [(1,1),(1,2),(-1,5),(-1,6)]),
  (.clash (3,5) [(1,0),(-1,1),(-1,5),(-1,6)]),
  (.clash (1,7) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (1,2) [(-1,3),(1,6)]),
  (.link 6 [(1,6),(2,6),(3,4),(4,5),(5,6),(7,8)] [[(1,1)],[(1,0),(-1,5),(-1,6)],[(1,6)],[(1,2)],[(1,5)],[(1,4)],[(1,3)]]),
  (.clash (1,4) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (2,3) [(1,2),(-1,6)]),
  (.clash (1,8) [(-1,5),(1,6)]),
  (.link 6 [(1,6),(2,6),(4,5),(5,8),(6,8),(7,8)] [[(1,1)],[(1,0),(-1,3),(-1,6)],[(1,6)],[(1,2)],[(1,3)],[(1,4)],[(1,5)]]),
  (.clash (1,3) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (1,5) [(-1,5),(1,6)]),
  (.clash (0,1) [(1,1),(-1,6)]),
  (.link 1 [(3,7)] [[(1,1)],[(1,2)],[(1,6)],[(1,3)],[(1,4)],[(1,5)]]),
  (.clash (1,4) [(-1,5),(1,6)]),
  (.clash (0,5) [(1,0),(-1,3),(-1,5),(-1,6)]),
  (.clash (0,3) [(1,1),(1,2),(-1,3),(-1,6)]),
  (.clash (2,7) [(1,2),(-1,6)]),
  (.clash (2,7) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (5,6) [(1,3),(-1,6)]),
  (.clash (1,5) [(1,0),(-1,1),(-1,5),(-1,6)]),
  (.clash (1,3) [(1,2),(-1,6)]),
  (.clash (2,8) [(-1,5),(1,6)]),
  (.link 2 [(1,6),(2,3),(3,8),(4,5),(6,8),(7,8)] [[(1,1)],[(1,6)],[(1,3)],[(1,4)],[(1,5)],[(1,2)]]),
  (.clash (2,3) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (1,4) [(1,2),(-1,6)]),
  (.clash (0,2) [(1,1),(-1,6)]),
  (.clash (3,7) [(1,3),(-1,6)]),
  (.clash (1,5) [(1,2),(-1,6)]),
  (.link 6 [(2,8),(3,7),(4,7),(6,8)] [[(1,0),(-1,5),(-1,6)],[(1,1)],[(1,2)],[(1,5)],[(1,4)],[(1,6)],[(1,3)]]),
  (.clash (1,6) [(1,2),(-1,6)]),
  (.clash (1,7) [(1,2),(-1,6)]),
  (.clash (1,5) [(1,2),(-1,3),(-1,5),(1,6)]),
  (.clash (6,7) [(-1,0),(1,1),(1,2),(1,6)]),
  (.clash (3,5) [(-1,5),(1,6)]),
  (.clash (0,3) [(1,1),(-1,6)]),
  (.clash (2,7) [(1,3),(-1,6)]),
  (.clash (2,8) [(1,3),(-1,6)]),
  (.clash (0,8) [(1,0),(-1,2),(-1,5),(-1,6)]),
  (.link 2 [(1,6),(3,4),(4,5),(5,8),(6,8)] [[(1,1)],[(1,6)],[(1,3)],[(1,2)],[(1,5)],[(1,4)]]),
  (.clash (4,8) [(1,0),(-1,1),(-1,2),(-1,6)]),
  (.clash (0,4) [(1,1),(-1,6)]),
  (.clash (3,5) [(1,0),(-1,1),(-1,2),(-1,6)]),
  (.clash (0,2) [(1,0),(-1,2),(-1,3),(-1,6)]),
  (.clash (5,6) [(1,5),(-1,6)]),
  (.clash (1,5) [(1,0),(-1,1),(-1,3),(-1,6)]),
  (.clash (0,7) [(1,1),(-1,6)]),
  (.clash (0,8) [(1,1),(-1,6)]),
  (.clash (4,7) [(1,5),(-1,6)]),
  (.link 6 [(3,7),(6,8)] [[(1,0),(-1,3),(-1,6)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,5)]])]

def family11 : List (List Block) := initial11 :: family10

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step11 : Over family11 := by
  apply stage step10 (small_system (T:=initial11) (by decide +kernel)) (cs:=transitions11)
  decide +kernel

def initial12 : List Block := [(2,6,7),(3,4,6),(3,5,7),(4,7,8),(5,6,8)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions12 : List Next := [
  (.clash (3,8) [(1,0),(-1,4),(-1,5),(-1,6)]),
  (.clash (2,8) [(1,0),(-1,4),(-1,5),(-1,6)]),
  (.clash (2,5) [(1,0),(-1,3),(-1,5),(-1,6)]),
  (.clash (2,4) [(1,0),(-1,2),(-1,4),(-1,6)]),
  (.clash (2,7) [(1,0),(-1,3),(-1,4),(-1,6)]),
  (.clash (2,6) [(1,0),(-1,2),(-1,5),(-1,6)]),
  (.clash (2,3) [(1,0),(-1,2),(-1,3),(-1,6)]),
  (.clash (1,8) [(1,0),(-1,4),(-1,5),(-1,6)]),
  (.clash (1,5) [(1,0),(-1,3),(-1,5),(-1,6)]),
  (.clash (1,4) [(1,0),(-1,2),(-1,4),(-1,6)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,3),(1,4),(2,6)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,2),(1,5),(2,6)]),
  (.clash (1,3) [(1,0),(-1,2),(-1,3),(-1,6)]),
  (.clash (0,1) [(-1,0),(1,1),(-1,2),(1,5),(2,6)]),
  (.clash (0,1) [(-1,0),(1,1),(-1,3),(1,4),(2,6)]),
  (.clash (0,4) [(-1,2),(1,6)]),
  (.clash (0,5) [(-1,3),(1,6)]),
  (.link 6 [(1,3),(2,4),(3,6),(4,7),(5,7),(7,8)] [[(1,6)],[(1,2)],[(1,3)],[(1,4)],[(1,0),(-1,1),(-1,6)],[(1,1)],[(1,5)]]),
  (.link 6 [(1,4),(2,3),(3,6),(4,7),(5,6),(6,7)] [[(1,6)],[(1,2)],[(1,4)],[(1,3)],[(1,0),(-1,1),(-1,6)],[(1,1)],[(1,5)]]),
  (.clash (0,3) [(-1,2),(1,6)]),
  (.clash (0,8) [(-1,4),(1,6)]),
  (.clash (0,1) [(-1,0),(1,1),(1,3),(-1,4),(2,6)]),
  (.clash (0,8) [(-1,5),(1,6)]),
  (.clash (0,3) [(-1,3),(1,6)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(-1,5),(2,6)]),
  (.clash (0,2) [(-1,1),(1,6)]),
  (.clash (0,5) [(-1,5),(1,6)]),
  (.clash (0,4) [(-1,4),(1,6)]),
  (.clash (0,8) [(1,0),(-1,4),(-1,5),(-1,6)]),
  (.clash (0,5) [(1,0),(-1,3),(-1,5),(-1,6)]),
  (.clash (0,4) [(1,0),(-1,2),(-1,4),(-1,6)]),
  (.clash (0,1) [(1,0),(1,1),(-1,3),(-1,4),(-2,6)]),
  (.clash (0,1) [(1,0),(1,1),(-1,2),(-1,5),(-2,6)]),
  (.clash (0,3) [(1,0),(-1,2),(-1,3),(-1,6)]),
  (.clash (0,1) [(1,0),(-1,1),(1,2),(-1,5),(-2,6)]),
  (.clash (0,1) [(1,0),(-1,1),(1,3),(-1,4),(-2,6)]),
  (.clash (1,4) [(-1,2),(1,6)]),
  (.clash (1,5) [(-1,3),(1,6)]),
  (.link 6 [(1,4),(2,3),(3,6),(4,7),(5,6),(6,7)] [[(1,0),(-1,1),(-1,6)],[(1,2)],[(1,4)],[(1,3)],[(1,6)],[(1,1)],[(1,5)]]),
  (.link 6 [(1,3),(2,4),(3,6),(4,7),(5,7),(7,8)] [[(1,0),(-1,1),(-1,6)],[(1,2)],[(1,3)],[(1,4)],[(1,6)],[(1,1)],[(1,5)]]),
  (.clash (1,3) [(-1,2),(1,6)]),
  (.clash (1,8) [(-1,4),(1,6)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,3),(1,4),(-2,6)]),
  (.clash (1,8) [(-1,5),(1,6)]),
  (.clash (1,3) [(-1,3),(1,6)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,2),(1,5),(-2,6)]),
  (.clash (1,2) [(-1,1),(1,6)]),
  (.clash (1,5) [(-1,5),(1,6)]),
  (.clash (1,4) [(-1,4),(1,6)]),
  (.clash (2,6) [(-1,2),(1,6)]),
  (.clash (2,7) [(-1,3),(1,6)]),
  (.clash (2,4) [(-1,2),(1,6)]),
  (.clash (2,5) [(-1,3),(1,6)]),
  (.link 1 [(4,8),(5,6),(6,8),(7,8)] [[(1,6)],[(1,1)],[(1,2)],[(1,3)],[(1,5)],[(1,4)]]),
  (.link 1 [(3,4),(4,5),(5,6),(7,8)] [[(1,6)],[(1,1)],[(1,2)],[(1,4)],[(1,5)],[(1,3)]]),
  (.clash (2,3) [(-1,2),(1,6)]),
  (.clash (2,8) [(-1,4),(1,6)]),
  (.clash (2,7) [(-1,4),(1,6)]),
  (.clash (2,8) [(-1,5),(1,6)]),
  (.clash (2,3) [(-1,3),(1,6)]),
  (.clash (2,6) [(-1,5),(1,6)]),
  (.clash (2,5) [(-1,5),(1,6)]),
  (.clash (2,4) [(-1,4),(1,6)]),
  (.clash (2,3) [(1,1),(-1,2),(-1,3),(1,6)]),
  (.clash (3,8) [(1,2),(1,3),(-1,5),(-1,6)]),
  (.clash (2,4) [(1,1),(-1,2),(-1,4),(1,6)]),
  (.clash (3,8) [(1,2),(1,3),(-1,4),(-1,6)]),
  (.clash (2,5) [(1,1),(-1,3),(-1,5),(1,6)]),
  (.clash (2,3) [(1,1),(-1,6)]),
  (.clash (3,5) [(-1,5),(1,6)]),
  (.clash (3,4) [(-1,4),(1,6)]),
  (.clash (3,5) [(1,2),(-1,6)]),
  (.clash (3,4) [(1,3),(-1,6)]),
  (.clash (2,8) [(1,1),(-1,4),(-1,5),(1,6)]),
  (.clash (2,4) [(1,1),(-1,6)]),
  (.clash (3,8) [(1,2),(-1,6)]),
  (.clash (2,5) [(1,1),(-1,6)]),
  (.clash (3,8) [(1,3),(-1,6)]),
  (.clash (2,8) [(1,1),(-1,6)])]

def family12 : List (List Block) := initial12 :: family11

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step12 : Over family12 := by
  apply stage step11 (small_system (T:=initial12) (by decide +kernel)) (cs:=transitions12)
  decide +kernel

def initial13 : List Block := [(0,3,7),(1,6,8),(2,4,5),(3,4,6)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions13 : List Next := [
  (.link 5 [(4,6),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,0),(-1,4),(-1,5)]]),
  (.clash (1,7) [(-1,1),(1,5)]),
  (.link 1 [(0,2),(1,7),(3,7),(4,6),(5,6),(7,8)] [[(1,3)],[(1,1)],[(1,5)],[(1,2)],[(1,4)]]),
  (.link 5 [(2,5),(4,6),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,0),(-1,4),(-1,5)]]),
  (.clash (0,8) [(-1,2),(1,5)]),
  (.clash (1,3) [(-1,1),(1,5)]),
  (.clash (0,6) [(-1,2),(1,5)]),
  (.clash (2,7) [(-1,1),(1,5)]),
  (.clash (0,5) [(-1,0),(1,1),(1,2),(1,5)]),
  (.clash (0,4) [(-1,0),(1,1),(1,2),(1,5)]),
  (.link 1 [(0,1),(1,5),(3,5),(4,5),(5,6),(6,8)] [[(1,2)],[(1,3)],[(1,5)],[(1,1)],[(1,4)]]),
  (.clash (2,3) [(-1,1),(1,5)]),
  (.link 5 [(1,2),(2,8),(5,8),(7,8)] [[(1,5)],[(1,1)],[(1,3)],[(1,2)],[(1,4)],[(1,0),(-1,4),(-1,5)]]),
  (.clash (0,6) [(-1,4),(1,5)]),
  (.clash (5,7) [(-1,1),(1,5)]),
  (.clash (0,4) [(-1,4),(1,5)]),
  (.clash (7,8) [(1,1),(-1,5)]),
  (.clash (0,2) [(-1,0),(1,1),(1,2),(1,5)]),
  (.clash (0,3) [(-1,4),(1,5)]),
  (.clash (3,4) [(1,1),(-1,5)]),
  (.link 1 [(0,2),(2,6),(4,6),(5,6)] [[(1,3)],[(1,2)],[(1,4)],[(1,1)],[(1,5)]]),
  (.link 1 [(0,1),(1,2),(2,4),(5,6),(6,8)] [[(1,2)],[(1,3)],[(1,4)],[(1,1)],[(1,5)]]),
  (.clash (2,6) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.link 5 [(1,3),(2,7),(3,5),(6,7)] [[(1,1)],[(1,5)],[(1,4)],[(1,0),(-1,4),(-1,5)],[(1,3)],[(1,2)]]),
  (.clash (3,6) [(1,1),(-1,5)]),
  (.clash (0,1) [(-1,2),(1,5)]),
  (.clash (1,4) [(1,1),(1,2),(-1,4),(-1,5)]),
  (.link 1 [(1,5),(3,5),(4,6),(6,7),(7,8)] [[(1,1)],[(1,3)],[(1,5)],[(1,2)],[(1,4)]]),
  (.clash (1,5) [(-1,0),(1,1),(1,2),(1,5)]),
  (.clash (1,4) [(-1,0),(1,1),(1,2),(1,5)]),
  (.clash (2,8) [(-1,2),(1,5)]),
  (.link 5 [(1,3),(2,7),(3,5),(6,7)] [[(1,1)],[(1,0),(-1,4),(-1,5)],[(1,4)],[(1,5)],[(1,3)],[(1,2)]]),
  (.clash (2,6) [(-1,2),(1,5)]),
  (.clash (1,6) [(-1,4),(1,5)]),
  (.link 1 [(1,2),(2,4),(3,6),(5,6),(6,7),(7,8)] [[(1,1)],[(1,3)],[(1,4)],[(1,2)],[(1,5)]]),
  (.clash (1,4) [(-1,4),(1,5)]),
  (.clash (0,1) [(1,1),(-1,5)]),
  (.clash (3,6) [(-1,2),(1,5)]),
  (.clash (1,2) [(-1,0),(1,1),(1,2),(1,5)]),
  (.clash (1,3) [(-1,4),(1,5)]),
  (.link 1 [(0,2),(1,2),(2,3),(3,6),(4,6),(5,6),(7,8)] [[(1,3)],[(1,1)],[(1,4)],[(1,2)],[(1,5)]]),
  (.clash (4,6) [(-1,2),(1,5)]),
  (.clash (5,8) [(-1,2),(1,5)]),
  (.link 5 [(1,2),(2,8),(5,8),(7,8)] [[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,3)],[(1,2)],[(1,4)],[(1,5)]]),
  (.clash (2,3) [(1,0),(-1,1),(-1,4),(-1,5)]),
  (.clash (7,8) [(-1,2),(1,5)]),
  (.clash (0,4) [(1,1),(1,2),(-1,4),(-1,5)]),
  (.clash (2,6) [(-1,4),(1,5)]),
  (.clash (3,4) [(-1,0),(1,1),(1,2),(1,5)]),
  (.clash (2,4) [(-1,4),(1,5)]),
  (.clash (0,2) [(1,1),(-1,5)]),
  (.link 1 [(2,6),(3,4),(4,6),(5,6),(6,7)] [[(1,1)],[(1,2)],[(1,4)],[(1,3)],[(1,5)]]),
  (.clash (2,3) [(-1,4),(1,5)]),
  (.clash (5,7) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (5,8) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (4,6) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (0,6) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (1,3) [(1,0),(-1,1),(-1,4),(-1,5)]),
  (.link 1 [(0,1),(2,3),(3,4),(5,6),(6,8),(7,8)] [[(1,2)],[(1,1)],[(1,4)],[(1,3)],[(1,5)]]),
  (.clash (1,2) [(1,2),(-1,5)]),
  (.link 5 [(2,5),(4,6),(7,8)] [[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)]]),
  (.clash (2,3) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (0,4) [(1,1),(-1,5)]),
  (.clash (6,8) [(1,4),(-1,5)]),
  (.clash (4,5) [(1,4),(-1,5)]),
  (.clash (0,5) [(1,1),(-1,5)]),
  (.link 1 [(2,6),(3,4),(4,5),(6,7)] [[(1,1)],[(1,2)],[(1,4)],[(1,3)],[(1,5)]]),
  (.clash (0,6) [(1,1),(-1,5)]),
  (.clash (1,3) [(1,2),(-1,5)]),
  (.clash (0,8) [(1,1),(-1,5)]),
  (.clash (2,6) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (2,7) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (2,8) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (3,7) [(1,4),(-1,5)]),
  (.clash (1,4) [(1,2),(-1,5)]),
  (.link 1 [(0,2),(1,2),(2,3),(3,6),(4,8),(5,8),(6,8),(7,8)] [[(1,3)],[(1,1)],[(1,4)],[(1,2)],[(1,5)]]),
  (.link 1 [(0,1),(2,3),(3,4),(4,5),(5,6),(6,8),(7,8)] [[(1,2)],[(1,1)],[(1,4)],[(1,3)],[(1,5)]]),
  (.clash (1,5) [(1,2),(-1,5)]),
  (.link 5 [(4,6),(7,8)] [[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)]]),
  (.clash (1,7) [(1,2),(-1,5)])]

def family13 : List (List Block) := initial13 :: family12

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step13 : Over family13 := by
  apply stage step12 (small_system (T:=initial13) (by decide +kernel)) (cs:=transitions13)
  decide +kernel

def initial14 : List Block := [(0,4,8),(1,4,7),(2,4,6),(3,4,5)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions14 : List Next := [
  (.link 4 [(0,3),(1,3),(2,3),(3,8),(4,6),(5,6)] [[(1,4)],[(1,5)],[(1,1)],[(1,2)],[(1,0),(-1,4),(-1,5)],[(1,3)]]),
  (.link 4 [(0,2),(1,2),(3,8),(4,5)] [[(1,3)],[(1,5)],[(1,1)],[(1,2)],[(1,0),(-1,3),(-1,5)],[(1,4)]]),
  (.clash (0,7) [(-1,2),(1,5)]),
  (.link 4 [(0,2),(1,2),(3,8),(4,8),(5,8)] [[(1,3)],[(1,5)],[(1,1)],[(1,2)],[(1,0),(-1,3),(-1,5)],[(1,4)]]),
  (.link 4 [(0,3),(1,3),(2,3),(3,8),(4,8),(5,8),(6,8)] [[(1,4)],[(1,5)],[(1,1)],[(1,2)],[(1,0),(-1,4),(-1,5)],[(1,3)]]),
  (.clash (0,4) [(-1,2),(1,5)]),
  (.clash (1,4) [(-1,1),(1,5)]),
  (.link 4 [(0,1),(3,8),(4,5),(6,7)] [[(1,2)],[(1,5)],[(1,1)],[(1,3)],[(1,0),(-1,2),(-1,5)],[(1,4)]]),
  (.clash (0,6) [(-1,3),(1,5)]),
  (.link 4 [(0,1),(3,8),(4,8),(5,8),(6,7)] [[(1,2)],[(1,5)],[(1,1)],[(1,3)],[(1,0),(-1,2),(-1,5)],[(1,4)]]),
  (.clash (0,4) [(-1,3),(1,5)]),
  (.link 4 [(0,3),(1,3),(3,8),(4,8),(5,8),(6,8),(7,8)] [[(1,4)],[(1,5)],[(1,1)],[(1,3)],[(1,0),(-1,4),(-1,5)],[(1,2)]]),
  (.clash (2,4) [(-1,1),(1,5)]),
  (.clash (0,5) [(-1,4),(1,5)]),
  (.clash (0,4) [(-1,4),(1,5)]),
  (.link 4 [(0,1),(2,3),(3,8),(4,8),(5,8),(6,7),(7,8)] [[(1,2)],[(1,5)],[(1,1)],[(1,4)],[(1,0),(-1,2),(-1,5)],[(1,3)]]),
  (.link 4 [(0,2),(1,2),(2,3),(3,8),(4,8),(5,8),(7,8)] [[(1,3)],[(1,5)],[(1,1)],[(1,4)],[(1,0),(-1,3),(-1,5)],[(1,2)]]),
  (.clash (3,4) [(-1,1),(1,5)]),
  (.clash (0,3) [(-1,4),(1,5)]),
  (.clash (0,2) [(-1,3),(1,5)]),
  (.clash (0,1) [(-1,2),(1,5)]),
  (.link 4 [(0,1),(2,5),(3,8),(4,5),(6,7),(7,8)] [[(1,2)],[(1,5)],[(1,1)],[(1,4)],[(1,0),(-1,2),(-1,5)],[(1,3)]]),
  (.link 4 [(0,2),(1,2),(2,5),(3,8),(4,5),(7,8)] [[(1,3)],[(1,5)],[(1,1)],[(1,4)],[(1,0),(-1,3),(-1,5)],[(1,2)]]),
  (.clash (3,4) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.link 4 [(0,3),(1,3),(2,6),(3,8),(4,8),(5,8),(6,8),(7,8)] [[(1,4)],[(1,5)],[(1,1)],[(1,3)],[(1,0),(-1,4),(-1,5)],[(1,2)]]),
  (.clash (2,4) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (1,4) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.link 4 [(3,7),(4,5),(6,8),(7,8)] [[(1,1)],[(1,5)],[(1,2)],[(1,3)],[(1,0),(-1,1),(-1,5)],[(1,4)]]),
  (.clash (1,6) [(-1,3),(1,5)]),
  (.link 4 [(3,7),(4,7),(5,7),(6,8),(7,8)] [[(1,1)],[(1,5)],[(1,2)],[(1,3)],[(1,0),(-1,1),(-1,5)],[(1,4)]]),
  (.clash (1,4) [(-1,3),(1,5)]),
  (.clash (2,4) [(-1,2),(1,5)]),
  (.link 4 [(0,3),(1,3),(2,6),(3,8),(4,8),(5,8),(6,8),(7,8)] [[(1,4)],[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,3)],[(1,5)],[(1,2)]]),
  (.clash (1,5) [(-1,4),(1,5)]),
  (.clash (1,4) [(-1,4),(1,5)]),
  (.link 4 [(2,3),(3,7),(4,7),(5,7),(6,8)] [[(1,1)],[(1,5)],[(1,2)],[(1,4)],[(1,0),(-1,1),(-1,5)],[(1,3)]]),
  (.clash (3,4) [(-1,2),(1,5)]),
  (.link 4 [(0,2),(1,2),(2,5),(3,8),(4,5),(7,8)] [[(1,3)],[(1,0),(-1,3),(-1,5)],[(1,1)],[(1,4)],[(1,5)],[(1,2)]]),
  (.clash (1,3) [(-1,4),(1,5)]),
  (.clash (1,2) [(-1,3),(1,5)]),
  (.clash (0,1) [(1,1),(-1,5)]),
  (.link 4 [(2,5),(3,7),(4,5),(6,8)] [[(1,1)],[(1,5)],[(1,2)],[(1,4)],[(1,0),(-1,1),(-1,5)],[(1,3)]]),
  (.clash (3,4) [(1,0),(-1,1),(-1,3),(-1,5)]),
  (.link 4 [(0,2),(1,2),(2,3),(3,8),(4,8),(5,8),(7,8)] [[(1,3)],[(1,0),(-1,3),(-1,5)],[(1,1)],[(1,4)],[(1,5)],[(1,2)]]),
  (.clash (2,4) [(1,0),(-1,1),(-1,4),(-1,5)]),
  (.link 4 [(0,3),(1,3),(3,8),(4,8),(5,8),(6,8),(7,8)] [[(1,4)],[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,3)],[(1,5)],[(1,2)]]),
  (.clash (0,4) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.clash (2,5) [(-1,4),(1,5)]),
  (.clash (2,4) [(-1,4),(1,5)]),
  (.clash (3,4) [(-1,3),(1,5)]),
  (.link 4 [(2,5),(3,7),(4,5),(6,8)] [[(1,1)],[(1,0),(-1,1),(-1,5)],[(1,2)],[(1,4)],[(1,5)],[(1,3)]]),
  (.link 4 [(0,1),(2,5),(3,8),(4,5),(6,7),(7,8)] [[(1,2)],[(1,0),(-1,2),(-1,5)],[(1,1)],[(1,4)],[(1,5)],[(1,3)]]),
  (.clash (2,3) [(-1,4),(1,5)]),
  (.clash (1,2) [(1,2),(-1,5)]),
  (.clash (0,2) [(1,1),(-1,5)]),
  (.clash (3,4) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.link 4 [(2,3),(3,7),(4,7),(5,7),(6,8)] [[(1,1)],[(1,0),(-1,1),(-1,5)],[(1,2)],[(1,4)],[(1,5)],[(1,3)]]),
  (.link 4 [(0,1),(2,3),(3,8),(4,8),(5,8),(6,7),(7,8)] [[(1,2)],[(1,0),(-1,2),(-1,5)],[(1,1)],[(1,4)],[(1,5)],[(1,3)]]),
  (.clash (1,4) [(1,0),(-1,1),(-1,4),(-1,5)]),
  (.clash (0,4) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.link 4 [(0,3),(1,3),(2,3),(3,8),(4,8),(5,8),(6,8)] [[(1,4)],[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,2)],[(1,5)],[(1,3)]]),
  (.clash (2,3) [(1,3),(-1,5)]),
  (.clash (1,3) [(1,2),(-1,5)]),
  (.clash (0,3) [(1,1),(-1,5)]),
  (.clash (2,4) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (1,4) [(1,0),(-1,1),(-1,3),(-1,5)]),
  (.clash (0,4) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.link 4 [(3,7),(4,7),(5,7),(6,8),(7,8)] [[(1,1)],[(1,0),(-1,1),(-1,5)],[(1,2)],[(1,3)],[(1,5)],[(1,4)]]),
  (.link 4 [(0,1),(3,8),(4,8),(5,8),(6,7)] [[(1,2)],[(1,0),(-1,2),(-1,5)],[(1,1)],[(1,3)],[(1,5)],[(1,4)]]),
  (.link 4 [(0,2),(1,2),(3,8),(4,8),(5,8)] [[(1,3)],[(1,0),(-1,3),(-1,5)],[(1,1)],[(1,2)],[(1,5)],[(1,4)]]),
  (.clash (2,5) [(1,3),(-1,5)]),
  (.clash (1,5) [(1,2),(-1,5)]),
  (.clash (0,5) [(1,1),(-1,5)]),
  (.clash (1,6) [(1,2),(-1,5)]),
  (.clash (0,6) [(1,1),(-1,5)]),
  (.clash (0,7) [(1,1),(-1,5)]),
  (.link 4 [(3,7),(4,5),(6,8),(7,8)] [[(1,1)],[(1,0),(-1,1),(-1,5)],[(1,2)],[(1,3)],[(1,5)],[(1,4)]]),
  (.link 4 [(0,1),(3,8),(4,5),(6,7)] [[(1,2)],[(1,0),(-1,2),(-1,5)],[(1,1)],[(1,3)],[(1,5)],[(1,4)]]),
  (.link 4 [(0,2),(1,2),(3,8),(4,5)] [[(1,3)],[(1,0),(-1,3),(-1,5)],[(1,1)],[(1,2)],[(1,5)],[(1,4)]]),
  (.link 4 [(0,3),(1,3),(2,3),(3,8),(4,6),(5,6)] [[(1,4)],[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,2)],[(1,5)],[(1,3)]])]

def family14 : List (List Block) := initial14 :: family13

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step14 : Over family14 := by
  apply stage step13 (small_system (T:=initial14) (by decide +kernel)) (cs:=transitions14)
  decide +kernel

def initial15 : List Block := [(2,3,6),(3,4,5),(4,6,8),(5,6,7)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions15 : List Next := [
  (.clash (3,6) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.clash (2,6) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.clash (6,8) [(-1,0),(1,1),(1,4),(1,5)]),
  (.clash (6,7) [(-1,0),(1,1),(1,3),(1,5)]),
  (.link 5 [(1,2),(2,7),(5,6),(6,7)] [[(1,5)],[(1,0),(-1,2),(-1,5)],[(1,1)],[(1,4)],[(1,2)],[(1,3)]]),
  (.clash (2,4) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.clash (2,5) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (0,1) [(-1,0),(-1,1),(1,3),(1,4),(2,5)]),
  (.link 6 [(1,2),(2,5),(3,8),(5,6),(6,8),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,4)],[(1,3)],[(1,0),(-1,4),(-1,5)]]),
  (.link 6 [(1,2),(2,4),(3,7),(4,5),(5,6),(6,7)] [[(1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,0),(-1,3),(-1,5)]]),
  (.clash (0,3) [(-1,1),(1,5)]),
  (.clash (1,4) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.clash (1,5) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (0,5) [(-1,2),(1,5)]),
  (.clash (0,4) [(-1,2),(1,5)]),
  (.clash (0,2) [(-1,1),(1,5)]),
  (.link 6 [(1,7),(3,4),(7,8)] [[(1,5)],[(1,4)],[(1,1)],[(1,0),(-1,3),(-1,5)],[(1,2)],[(1,3)]]),
  (.link 6 [(1,8),(3,5),(4,5)] [[(1,5)],[(1,3)],[(1,1)],[(1,0),(-1,4),(-1,5)],[(1,2)],[(1,4)]]),
  (.clash (0,3) [(-1,2),(1,5)]),
  (.clash (0,8) [(-1,3),(1,5)]),
  (.link 6 [(1,7),(2,3),(3,8),(5,6)] [[(1,5)],[(1,4)],[(1,2)],[(1,1)],[(1,3)],[(1,0),(-1,1),(-1,5)]]),
  (.clash (0,1) [(-1,0),(1,1),(-1,3),(1,4),(2,5)]),
  (.clash (0,7) [(-1,4),(1,5)]),
  (.clash (0,1) [(-1,0),(1,1),(1,3),(-1,4),(2,5)]),
  (.link 6 [(1,8),(2,3),(3,7),(4,5),(5,6),(7,8)] [[(1,5)],[(1,3)],[(1,2)],[(1,1)],[(1,4)],[(1,0),(-1,1),(-1,5)]]),
  (.clash (0,5) [(-1,4),(1,5)]),
  (.clash (0,4) [(-1,3),(1,5)]),
  (.clash (1,3) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (0,1) [(1,0),(1,1),(-1,3),(-1,4),(-2,5)]),
  (.link 6 [(1,8),(3,5),(4,5)] [[(1,0),(-1,4),(-1,5)],[(1,3)],[(1,1)],[(1,5)],[(1,2)],[(1,4)]]),
  (.link 6 [(1,7),(3,4),(7,8)] [[(1,0),(-1,3),(-1,5)],[(1,4)],[(1,1)],[(1,5)],[(1,2)],[(1,3)]]),
  (.clash (1,3) [(-1,1),(1,5)]),
  (.clash (0,4) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.clash (0,5) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (1,5) [(-1,2),(1,5)]),
  (.clash (1,4) [(-1,2),(1,5)]),
  (.clash (1,2) [(-1,1),(1,5)]),
  (.link 6 [(1,2),(2,4),(3,7),(4,5),(5,6),(6,7)] [[(1,0),(-1,3),(-1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)]]),
  (.link 6 [(1,2),(2,5),(3,8),(5,6),(6,8),(7,8)] [[(1,0),(-1,4),(-1,5)],[(1,1)],[(1,2)],[(1,4)],[(1,3)],[(1,5)]]),
  (.clash (1,3) [(-1,2),(1,5)]),
  (.clash (1,8) [(-1,3),(1,5)]),
  (.link 6 [(1,8),(2,3),(3,7),(4,5),(5,6),(7,8)] [[(1,0),(-1,1),(-1,5)],[(1,3)],[(1,2)],[(1,1)],[(1,4)],[(1,5)]]),
  (.clash (0,1) [(1,0),(-1,1),(1,3),(-1,4),(-2,5)]),
  (.clash (1,7) [(-1,4),(1,5)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,3),(1,4),(-2,5)]),
  (.link 6 [(1,7),(2,3),(3,8),(5,6)] [[(1,0),(-1,1),(-1,5)],[(1,4)],[(1,2)],[(1,1)],[(1,3)],[(1,5)]]),
  (.clash (1,5) [(-1,4),(1,5)]),
  (.clash (1,4) [(-1,3),(1,5)]),
  (.clash (0,3) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (2,5) [(-1,2),(1,5)]),
  (.clash (2,4) [(-1,2),(1,5)]),
  (.clash (6,7) [(1,1),(-1,5)]),
  (.clash (6,8) [(1,1),(-1,5)]),
  (.clash (2,3) [(-1,2),(1,5)]),
  (.clash (2,8) [(-1,3),(1,5)]),
  (.link 2 [(2,8),(3,8),(4,8),(5,7),(7,8)] [[(1,3)],[(1,1)],[(1,5)],[(1,2)],[(1,4)]]),
  (.clash (2,6) [(-1,3),(1,5)]),
  (.clash (2,7) [(-1,4),(1,5)]),
  (.clash (2,6) [(-1,4),(1,5)]),
  (.link 2 [(2,7),(3,7),(4,7),(5,8),(7,8)] [[(1,4)],[(1,1)],[(1,5)],[(1,2)],[(1,3)]]),
  (.clash (2,5) [(-1,4),(1,5)]),
  (.clash (2,4) [(-1,3),(1,5)]),
  (.link 5 [(1,2),(2,7),(5,6),(6,7)] [[(1,0),(-1,2),(-1,5)],[(1,5)],[(1,1)],[(1,4)],[(1,2)],[(1,3)]]),
  (.clash (2,4) [(1,1),(-1,5)]),
  (.clash (5,7) [(1,2),(-1,5)]),
  (.clash (3,6) [(-1,3),(1,5)]),
  (.clash (2,5) [(1,1),(-1,5)]),
  (.clash (3,6) [(-1,4),(1,5)]),
  (.clash (4,8) [(1,2),(-1,5)]),
  (.clash (2,7) [(1,1),(-1,5)]),
  (.clash (2,8) [(1,1),(-1,5)]),
  (.link 2 [(3,4),(4,5),(5,8),(6,8),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)],[(1,5)]]),
  (.clash (3,6) [(1,2),(-1,5)]),
  (.clash (2,5) [(1,1),(-1,2),(-1,4),(1,5)]),
  (.clash (2,4) [(1,1),(-1,2),(-1,3),(1,5)]),
  (.clash (4,5) [(-1,4),(1,5)]),
  (.clash (6,7) [(1,3),(-1,5)]),
  (.clash (4,5) [(1,3),(-1,5)]),
  (.clash (6,8) [(1,4),(-1,5)]),
  (.clash (3,6) [(1,2),(-1,3),(-1,4),(1,5)])]

def family15 : List (List Block) := initial15 :: family14

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step15 : Over family15 := by
  apply stage step14 (small_system (T:=initial15) (by decide +kernel)) (cs:=transitions15)
  decide +kernel

def initial16 : List Block := [(3,4,5),(3,6,8),(4,6,7),(5,7,8)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions16 : List Next := [
  (.clash (3,7) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.clash (2,7) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.clash (2,8) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (2,6) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.clash (2,5) [(1,0),(-1,1),(-1,4),(-1,5)]),
  (.clash (2,3) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (2,4) [(1,0),(-1,1),(-1,3),(-1,5)]),
  (.clash (1,7) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.clash (1,8) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (1,6) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.clash (1,5) [(1,0),(-1,1),(-1,4),(-1,5)]),
  (.clash (1,3) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (1,4) [(1,0),(-1,1),(-1,3),(-1,5)]),
  (.clash (0,5) [(-1,1),(1,5)]),
  (.clash (0,4) [(-1,1),(1,5)]),
  (.clash (0,8) [(-1,2),(1,5)]),
  (.link 3 [(0,1),(1,2),(3,4),(4,5),(5,6)] [[(1,5)],[(1,1)],[(1,3)],[(1,4)],[(1,2)]]),
  (.clash (0,6) [(-1,2),(1,5)]),
  (.clash (0,3) [(-1,1),(1,5)]),
  (.clash (0,7) [(-1,3),(1,5)]),
  (.clash (0,6) [(-1,3),(1,5)]),
  (.link 3 [(0,1),(1,2),(4,5),(5,6),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,4)],[(1,3)]]),
  (.link 3 [(0,1),(1,2),(5,8),(6,8),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.clash (0,8) [(-1,4),(1,5)]),
  (.clash (0,7) [(-1,4),(1,5)]),
  (.clash (0,4) [(-1,3),(1,5)]),
  (.clash (0,3) [(-1,2),(1,5)]),
  (.clash (0,5) [(-1,4),(1,5)]),
  (.clash (0,7) [(1,0),(-1,3),(-1,4),(-1,5)]),
  (.clash (0,8) [(1,0),(-1,2),(-1,4),(-1,5)]),
  (.clash (0,6) [(1,0),(-1,2),(-1,3),(-1,5)]),
  (.clash (0,5) [(1,0),(-1,1),(-1,4),(-1,5)]),
  (.clash (0,3) [(1,0),(-1,1),(-1,2),(-1,5)]),
  (.clash (0,4) [(1,0),(-1,1),(-1,3),(-1,5)]),
  (.clash (1,5) [(-1,1),(1,5)]),
  (.clash (1,4) [(-1,1),(1,5)]),
  (.clash (1,8) [(-1,2),(1,5)]),
  (.link 3 [(1,2),(3,4),(4,5),(5,6)] [[(1,5)],[(1,1)],[(1,3)],[(1,4)],[(1,2)]]),
  (.clash (1,6) [(-1,2),(1,5)]),
  (.clash (1,3) [(-1,1),(1,5)]),
  (.clash (1,7) [(-1,3),(1,5)]),
  (.clash (1,6) [(-1,3),(1,5)]),
  (.link 3 [(1,2),(4,5),(5,6),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,4)],[(1,3)]]),
  (.link 3 [(1,2),(5,8),(6,8),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.clash (1,8) [(-1,4),(1,5)]),
  (.clash (1,7) [(-1,4),(1,5)]),
  (.clash (1,4) [(-1,3),(1,5)]),
  (.clash (1,3) [(-1,2),(1,5)]),
  (.clash (1,5) [(-1,4),(1,5)]),
  (.clash (2,5) [(-1,1),(1,5)]),
  (.clash (2,4) [(-1,1),(1,5)]),
  (.clash (2,8) [(-1,2),(1,5)]),
  (.link 3 [(3,4),(4,5),(5,6)] [[(1,5)],[(1,1)],[(1,3)],[(1,4)],[(1,2)]]),
  (.clash (2,6) [(-1,2),(1,5)]),
  (.clash (2,3) [(-1,1),(1,5)]),
  (.clash (2,7) [(-1,3),(1,5)]),
  (.clash (2,6) [(-1,3),(1,5)]),
  (.link 3 [(4,5),(5,6),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,4)],[(1,3)]]),
  (.link 3 [(5,8),(6,8),(7,8)] [[(1,5)],[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.clash (2,8) [(-1,4),(1,5)]),
  (.clash (2,7) [(-1,4),(1,5)]),
  (.clash (2,4) [(-1,3),(1,5)]),
  (.clash (2,3) [(-1,2),(1,5)]),
  (.clash (2,5) [(-1,4),(1,5)]),
  (.clash (3,7) [(1,1),(1,2),(-1,4),(-1,5)]),
  (.clash (3,6) [(-1,3),(1,5)]),
  (.clash (4,6) [(-1,2),(1,5)]),
  (.clash (4,6) [(1,1),(-1,5)]),
  (.clash (3,8) [(-1,4),(1,5)]),
  (.clash (3,7) [(1,1),(1,2),(-1,3),(-1,5)]),
  (.clash (3,4) [(-1,3),(1,5)]),
  (.clash (3,5) [(-1,4),(1,5)]),
  (.clash (3,6) [(1,1),(-1,5)]),
  (.clash (3,7) [(1,1),(-1,5)]),
  (.clash (3,8) [(1,1),(-1,5)]),
  (.clash (3,4) [(1,2),(-1,5)]),
  (.clash (4,5) [(-1,4),(1,5)]),
  (.clash (4,5) [(1,3),(-1,5)]),
  (.clash (3,5) [(1,2),(-1,5)]),
  (.clash (3,7) [(1,2),(-1,5)])]

def family16 : List (List Block) := initial16 :: family15

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step16 : Over family16 := by
  apply stage step15 (small_system (T:=initial16) (by decide +kernel)) (cs:=transitions16)
  decide +kernel

def initial17 : List Block := [(0,7,8),(1,5,6),(2,3,4)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions17 : List Next := [
  (.link 3 [(0,3),(1,5),(2,7),(3,7),(4,7),(5,8),(6,8)] [[(1,3)],[(1,2)],[(1,1)],[(1,4)]]),
  (.link 3 [(0,2),(1,5),(2,7),(4,7),(5,8),(6,8)] [[(1,3)],[(1,2)],[(1,1)],[(1,4)]]),
  (.link 3 [(0,2),(1,5),(2,7),(3,4),(4,7),(5,8),(6,8)] [[(1,3)],[(1,2)],[(1,1)],[(1,4)]]),
  (.clash (0,6) [(-1,2),(1,4)]),
  (.clash (0,5) [(-1,2),(1,4)]),
  (.clash (1,8) [(-1,1),(1,4)]),
  (.clash (1,7) [(-1,1),(1,4)]),
  (.clash (0,4) [(-1,0),(1,1),(1,2),(1,4)]),
  (.clash (0,3) [(-1,0),(1,1),(1,2),(1,4)]),
  (.link 3 [(0,1),(1,3),(2,7),(3,5),(4,5),(5,8),(6,7)] [[(1,2)],[(1,3)],[(1,1)],[(1,4)]]),
  (.link 3 [(0,1),(1,3),(2,7),(3,6),(4,6),(5,8),(6,7),(7,8)] [[(1,2)],[(1,3)],[(1,1)],[(1,4)]]),
  (.clash (2,8) [(-1,1),(1,4)]),
  (.clash (2,7) [(-1,1),(1,4)]),
  (.clash (0,2) [(-1,0),(1,1),(1,2),(1,4)]),
  (.link 3 [(0,1),(1,2),(2,7),(3,5),(4,7),(5,8),(6,8),(7,8)] [[(1,2)],[(1,3)],[(1,1)],[(1,4)]]),
  (.link 3 [(0,1),(1,2),(2,7),(3,6),(4,7),(5,8),(7,8)] [[(1,2)],[(1,3)],[(1,1)],[(1,4)]]),
  (.clash (3,8) [(-1,1),(1,4)]),
  (.clash (3,7) [(-1,1),(1,4)]),
  (.link 3 [(0,1),(1,2),(2,7),(3,5),(4,7),(5,8),(6,7)] [[(1,2)],[(1,3)],[(1,1)],[(1,4)]]),
  (.link 3 [(0,1),(1,2),(2,7),(3,6),(4,7),(5,8),(6,7),(7,8)] [[(1,2)],[(1,3)],[(1,1)],[(1,4)]]),
  (.clash (4,8) [(-1,1),(1,4)]),
  (.clash (4,7) [(-1,1),(1,4)]),
  (.clash (0,1) [(-1,2),(1,4)]),
  (.clash (5,8) [(-1,1),(1,4)]),
  (.clash (5,7) [(-1,1),(1,4)]),
  (.clash (6,8) [(-1,1),(1,4)]),
  (.clash (6,7) [(-1,1),(1,4)]),
  (.clash (1,4) [(-1,0),(1,1),(1,2),(1,4)]),
  (.clash (1,3) [(-1,0),(1,1),(1,2),(1,4)]),
  (.clash (2,6) [(-1,2),(1,4)]),
  (.clash (2,5) [(-1,2),(1,4)]),
  (.link 3 [(1,3),(2,5),(3,7),(4,7),(5,6),(7,8)] [[(1,1)],[(1,3)],[(1,2)],[(1,4)]]),
  (.link 3 [(1,3),(2,5),(3,8),(4,8),(5,6)] [[(1,1)],[(1,3)],[(1,2)],[(1,4)]]),
  (.clash (1,2) [(-1,0),(1,1),(1,2),(1,4)]),
  (.clash (3,6) [(-1,2),(1,4)]),
  (.clash (3,5) [(-1,2),(1,4)]),
  (.link 3 [(1,2),(2,5),(3,7),(4,5),(5,6),(6,7),(7,8)] [[(1,1)],[(1,3)],[(1,2)],[(1,4)]]),
  (.link 3 [(1,2),(2,5),(3,8),(4,5),(5,6),(6,8)] [[(1,1)],[(1,3)],[(1,2)],[(1,4)]]),
  (.clash (4,6) [(-1,2),(1,4)]),
  (.clash (4,5) [(-1,2),(1,4)]),
  (.link 3 [(1,2),(2,5),(3,7),(4,5),(5,6),(7,8)] [[(1,1)],[(1,3)],[(1,2)],[(1,4)]]),
  (.link 3 [(1,2),(2,5),(3,8),(4,5),(5,6)] [[(1,1)],[(1,3)],[(1,2)],[(1,4)]]),
  (.clash (6,7) [(1,2),(-1,4)]),
  (.clash (6,8) [(1,2),(-1,4)]),
  (.clash (5,7) [(1,2),(-1,4)]),
  (.clash (5,8) [(1,2),(-1,4)]),
  (.clash (0,1) [(1,1),(-1,4)]),
  (.clash (4,5) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (4,6) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (4,7) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (4,8) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (3,5) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (3,6) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (3,7) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (3,8) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (1,2) [(1,2),(-1,4)]),
  (.link 3 [(2,3),(3,7),(4,7),(5,7),(6,7),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(2,3),(3,8),(4,8),(5,8),(6,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(2,3),(3,7),(4,7),(5,7),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(2,3),(3,8),(4,8),(5,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.clash (0,2) [(1,1),(-1,4)]),
  (.clash (2,5) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (2,6) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (2,7) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (2,8) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (1,3) [(1,2),(-1,4)]),
  (.link 3 [(3,7),(4,7),(5,7),(6,7),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(3,8),(4,8),(5,8),(6,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(3,7),(4,7),(5,7),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(3,8),(4,8),(5,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.clash (0,3) [(1,1),(-1,4)]),
  (.clash (1,4) [(1,2),(-1,4)]),
  (.link 3 [(3,7),(5,7),(6,7),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(3,8),(5,8),(6,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(3,7),(5,7),(7,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.link 3 [(3,8),(5,8)] [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]),
  (.clash (0,4) [(1,1),(-1,4)]),
  (.clash (1,7) [(1,2),(-1,4)]),
  (.clash (1,8) [(1,2),(-1,4)]),
  (.clash (0,5) [(1,1),(-1,4)]),
  (.clash (0,6) [(1,1),(-1,4)])]

def family17 : List (List Block) := initial17 :: family16

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step17 : Over family17 := by
  apply stage step16 (small_system (T:=initial17) (by decide +kernel)) (cs:=transitions17)
  decide +kernel

def initial18 : List Block := [(2,5,8),(3,5,7),(4,5,6)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions18 : List Next := [
  (.clash (5,8) [(-1,0),(1,2),(1,3),(1,4)]),
  (.clash (5,7) [(-1,0),(1,1),(1,3),(1,4)]),
  (.clash (5,6) [(-1,0),(1,1),(1,2),(1,4)]),
  (.link 3 [(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8)] [[(1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.clash (4,5) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (3,5) [(1,0),(-1,1),(-1,3),(-1,4)]),
  (.clash (2,5) [(1,0),(-1,2),(-1,3),(-1,4)]),
  (.link 6 [(0,4),(1,4),(3,8),(4,7)] [[(1,3)],[(1,4)],[(1,1)],[(1,0),(-1,3),(-1,4)],[(1,2)]]),
  (.link 6 [(0,3),(1,3),(3,8),(4,6),(6,7),(7,8)] [[(1,2)],[(1,4)],[(1,1)],[(1,0),(-1,2),(-1,4)],[(1,3)]]),
  (.clash (0,8) [(-1,1),(1,4)]),
  (.link 6 [(0,3),(1,3),(3,8),(6,7),(7,8)] [[(1,2)],[(1,4)],[(1,1)],[(1,0),(-1,2),(-1,4)],[(1,3)]]),
  (.link 6 [(0,4),(1,4),(3,8),(4,8),(7,8)] [[(1,3)],[(1,4)],[(1,1)],[(1,0),(-1,3),(-1,4)],[(1,2)]]),
  (.clash (0,1) [(-1,0),(-1,1),(1,2),(1,3),(2,4)]),
  (.link 6 [(0,2),(1,2),(2,3),(3,7),(4,6),(6,8)] [[(1,1)],[(1,4)],[(1,2)],[(1,0),(-1,1),(-1,4)],[(1,3)]]),
  (.clash (0,7) [(-1,2),(1,4)]),
  (.link 6 [(0,2),(1,2),(2,3),(3,7),(6,8)] [[(1,1)],[(1,4)],[(1,2)],[(1,0),(-1,1),(-1,4)],[(1,3)]]),
  (.clash (0,1) [(-1,0),(1,1),(-1,2),(1,3),(2,4)]),
  (.link 6 [(0,4),(1,4),(2,3),(3,7),(4,7)] [[(1,3)],[(1,4)],[(1,2)],[(1,0),(-1,3),(-1,4)],[(1,1)]]),
  (.clash (0,6) [(-1,3),(1,4)]),
  (.clash (0,1) [(-1,0),(1,1),(1,2),(-1,3),(2,4)]),
  (.link 6 [(0,2),(1,2),(2,4),(3,6),(4,6),(6,8),(7,8)] [[(1,1)],[(1,4)],[(1,3)],[(1,0),(-1,1),(-1,4)],[(1,2)]]),
  (.link 6 [(0,3),(1,3),(2,4),(3,6),(6,7)] [[(1,2)],[(1,4)],[(1,3)],[(1,0),(-1,2),(-1,4)],[(1,1)]]),
  (.clash (0,4) [(-1,3),(1,4)]),
  (.clash (0,3) [(-1,2),(1,4)]),
  (.clash (0,2) [(-1,1),(1,4)]),
  (.link 6 [(0,2),(1,2),(2,6),(3,4),(6,8),(7,8)] [[(1,1)],[(1,4)],[(1,3)],[(1,0),(-1,1),(-1,4)],[(1,2)]]),
  (.link 6 [(0,3),(1,3),(2,6),(3,4),(4,6),(6,7)] [[(1,2)],[(1,4)],[(1,3)],[(1,0),(-1,2),(-1,4)],[(1,1)]]),
  (.link 6 [(0,4),(1,4),(2,7),(4,7)] [[(1,3)],[(1,4)],[(1,2)],[(1,0),(-1,3),(-1,4)],[(1,1)]]),
  (.link 6 [(0,4),(1,4),(2,7),(4,7)] [[(1,3)],[(1,0),(-1,3),(-1,4)],[(1,2)],[(1,4)],[(1,1)]]),
  (.link 6 [(0,3),(1,3),(2,6),(3,4),(4,6),(6,7)] [[(1,2)],[(1,0),(-1,2),(-1,4)],[(1,3)],[(1,4)],[(1,1)]]),
  (.clash (1,8) [(-1,1),(1,4)]),
  (.link 6 [(0,3),(1,3),(2,4),(3,6),(6,7)] [[(1,2)],[(1,0),(-1,2),(-1,4)],[(1,3)],[(1,4)],[(1,1)]]),
  (.link 6 [(0,4),(1,4),(2,3),(3,7),(4,7)] [[(1,3)],[(1,0),(-1,3),(-1,4)],[(1,2)],[(1,4)],[(1,1)]]),
  (.clash (0,1) [(1,0),(1,1),(-1,2),(-1,3),(-2,4)]),
  (.link 6 [(0,2),(1,2),(2,6),(3,4),(6,8),(7,8)] [[(1,1)],[(1,0),(-1,1),(-1,4)],[(1,3)],[(1,4)],[(1,2)]]),
  (.clash (1,7) [(-1,2),(1,4)]),
  (.link 6 [(0,2),(1,2),(2,4),(3,6),(4,6),(6,8),(7,8)] [[(1,1)],[(1,0),(-1,1),(-1,4)],[(1,3)],[(1,4)],[(1,2)]]),
  (.clash (0,1) [(1,0),(-1,1),(1,2),(-1,3),(-2,4)]),
  (.link 6 [(0,4),(1,4),(3,8),(4,8),(7,8)] [[(1,3)],[(1,0),(-1,3),(-1,4)],[(1,1)],[(1,4)],[(1,2)]]),
  (.clash (1,6) [(-1,3),(1,4)]),
  (.clash (0,1) [(1,0),(-1,1),(-1,2),(1,3),(-2,4)]),
  (.link 6 [(0,2),(1,2),(2,3),(3,7),(6,8)] [[(1,1)],[(1,0),(-1,1),(-1,4)],[(1,2)],[(1,4)],[(1,3)]]),
  (.link 6 [(0,3),(1,3),(3,8),(6,7),(7,8)] [[(1,2)],[(1,0),(-1,2),(-1,4)],[(1,1)],[(1,4)],[(1,3)]]),
  (.clash (1,4) [(-1,3),(1,4)]),
  (.clash (1,3) [(-1,2),(1,4)]),
  (.clash (1,2) [(-1,1),(1,4)]),
  (.link 6 [(0,2),(1,2),(2,3),(3,7),(4,6),(6,8)] [[(1,1)],[(1,0),(-1,1),(-1,4)],[(1,2)],[(1,4)],[(1,3)]]),
  (.link 6 [(0,3),(1,3),(3,8),(4,6),(6,7),(7,8)] [[(1,2)],[(1,0),(-1,2),(-1,4)],[(1,1)],[(1,4)],[(1,3)]]),
  (.link 6 [(0,4),(1,4),(3,8),(4,7)] [[(1,3)],[(1,0),(-1,3),(-1,4)],[(1,1)],[(1,4)],[(1,2)]]),
  (.link 2 [(2,6),(3,4),(4,6),(5,6)] [[(1,3)],[(1,4)],[(1,1)],[(1,2)]]),
  (.clash (2,7) [(-1,2),(1,4)]),
  (.link 2 [(2,4),(3,6),(5,6)] [[(1,3)],[(1,4)],[(1,1)],[(1,2)]]),
  (.clash (2,5) [(-1,2),(1,4)]),
  (.clash (3,5) [(-1,1),(1,4)]),
  (.clash (2,6) [(-1,3),(1,4)]),
  (.clash (2,5) [(-1,3),(1,4)]),
  (.link 2 [(2,3),(3,7),(4,7),(5,7),(6,7)] [[(1,2)],[(1,4)],[(1,1)],[(1,3)]]),
  (.clash (4,5) [(-1,1),(1,4)]),
  (.clash (2,4) [(-1,3),(1,4)]),
  (.clash (2,3) [(-1,2),(1,4)]),
  (.link 2 [(2,3),(3,7),(4,7),(5,6)] [[(1,2)],[(1,4)],[(1,1)],[(1,3)]]),
  (.clash (5,6) [(1,1),(-1,4)]),
  (.clash (5,7) [(1,1),(-1,4)]),
  (.clash (3,6) [(-1,3),(1,4)]),
  (.clash (3,5) [(-1,3),(1,4)]),
  (.clash (4,5) [(-1,2),(1,4)]),
  (.link 2 [(3,8),(4,8),(5,8),(6,8),(7,8)] [[(1,1)],[(1,4)],[(1,2)],[(1,3)]]),
  (.clash (3,4) [(-1,3),(1,4)]),
  (.clash (2,3) [(1,1),(-1,4)]),
  (.clash (5,6) [(1,2),(-1,4)]),
  (.link 2 [(3,8),(4,8),(5,6),(7,8)] [[(1,1)],[(1,4)],[(1,2)],[(1,3)]]),
  (.clash (5,8) [(1,2),(-1,4)]),
  (.clash (3,4) [(1,2),(-1,4)]),
  (.clash (2,4) [(1,1),(-1,4)]),
  (.clash (5,7) [(1,3),(-1,4)]),
  (.clash (5,8) [(1,3),(-1,4)]),
  (.link 2 [(3,8),(5,7),(6,7),(7,8)] [[(1,1)],[(1,4)],[(1,3)],[(1,2)]]),
  (.clash (3,6) [(1,2),(-1,4)]),
  (.clash (2,6) [(1,1),(-1,4)]),
  (.clash (2,7) [(1,1),(-1,4)]),
  (.link 2 [(3,8),(4,6),(5,7),(6,7),(7,8)] [[(1,1)],[(1,4)],[(1,3)],[(1,2)]])]

def family18 : List (List Block) := initial18 :: family17

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step18 : Over family18 := by
  apply stage step17 (small_system (T:=initial18) (by decide +kernel)) (cs:=transitions18)
  decide +kernel

def initial19 : List Block := [(3,4,5),(4,6,8),(5,6,7)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions19 : List Next := [
  (.clash (3,6) [(1,0),(-1,2),(-1,3),(-1,4)]),
  (.clash (2,6) [(1,0),(-1,2),(-1,3),(-1,4)]),
  (.link 7 [(1,2),(2,3),(3,5),(4,6),(5,6)] [[(1,4)],[(1,0),(-1,3),(-1,4)],[(1,1)],[(1,3)],[(1,2)]]),
  (.link 7 [(1,2),(2,3),(3,4),(4,6),(7,8)] [[(1,4)],[(1,0),(-1,2),(-1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(1,2),(2,7),(3,5),(5,6),(6,7)] [[(1,4)],[(1,0),(-1,1),(-1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (2,4) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (2,5) [(1,0),(-1,1),(-1,3),(-1,4)]),
  (.clash (1,6) [(1,0),(-1,2),(-1,3),(-1,4)]),
  (.link 7 [(2,3),(3,5),(4,6),(5,6)] [[(1,4)],[(1,0),(-1,3),(-1,4)],[(1,1)],[(1,3)],[(1,2)]]),
  (.link 7 [(2,3),(3,4),(4,6),(7,8)] [[(1,4)],[(1,0),(-1,2),(-1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(2,7),(3,5),(5,6),(6,7)] [[(1,4)],[(1,0),(-1,1),(-1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (1,4) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (1,5) [(1,0),(-1,1),(-1,3),(-1,4)]),
  (.clash (0,5) [(-1,1),(1,4)]),
  (.clash (0,4) [(-1,1),(1,4)]),
  (.link 3 [(0,1),(1,2)] [[(1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(0,1),(2,3),(3,4),(4,6),(7,8)] [[(1,0),(-1,2),(-1,4)],[(1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(0,1),(2,3),(3,5),(4,6),(5,6)] [[(1,0),(-1,3),(-1,4)],[(1,4)],[(1,1)],[(1,3)],[(1,2)]]),
  (.clash (0,3) [(-1,1),(1,4)]),
  (.clash (0,8) [(-1,2),(1,4)]),
  (.link 3 [(0,1),(1,2),(3,7),(4,5),(5,6),(7,8)] [[(1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (0,6) [(-1,2),(1,4)]),
  (.clash (0,7) [(-1,3),(1,4)]),
  (.clash (0,6) [(-1,3),(1,4)]),
  (.link 3 [(0,1),(1,2),(3,8),(5,6)] [[(1,4)],[(1,2)],[(1,1)],[(1,3)]]),
  (.clash (0,5) [(-1,3),(1,4)]),
  (.clash (0,4) [(-1,2),(1,4)]),
  (.link 7 [(0,1),(2,7),(3,5),(5,6),(6,7)] [[(1,0),(-1,1),(-1,4)],[(1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (0,6) [(1,0),(-1,2),(-1,3),(-1,4)]),
  (.link 7 [(0,1),(2,3),(3,5),(4,6),(5,6)] [[(1,4)],[(1,0),(-1,3),(-1,4)],[(1,1)],[(1,3)],[(1,2)]]),
  (.link 7 [(0,1),(2,3),(3,4),(4,6),(7,8)] [[(1,4)],[(1,0),(-1,2),(-1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(0,1),(2,7),(3,5),(5,6),(6,7)] [[(1,4)],[(1,0),(-1,1),(-1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (0,4) [(1,0),(-1,1),(-1,2),(-1,4)]),
  (.clash (0,5) [(1,0),(-1,1),(-1,3),(-1,4)]),
  (.clash (1,5) [(-1,1),(1,4)]),
  (.clash (1,4) [(-1,1),(1,4)]),
  (.link 3 [(1,2)] [[(1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(2,3),(3,4),(4,6),(7,8)] [[(1,0),(-1,2),(-1,4)],[(1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(2,3),(3,5),(4,6),(5,6)] [[(1,0),(-1,3),(-1,4)],[(1,4)],[(1,1)],[(1,3)],[(1,2)]]),
  (.clash (1,3) [(-1,1),(1,4)]),
  (.clash (1,8) [(-1,2),(1,4)]),
  (.link 3 [(1,2),(3,7),(4,5),(5,6),(7,8)] [[(1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (1,6) [(-1,2),(1,4)]),
  (.clash (1,7) [(-1,3),(1,4)]),
  (.clash (1,6) [(-1,3),(1,4)]),
  (.link 3 [(1,2),(3,8),(5,6)] [[(1,4)],[(1,2)],[(1,1)],[(1,3)]]),
  (.clash (1,5) [(-1,3),(1,4)]),
  (.clash (1,4) [(-1,2),(1,4)]),
  (.link 7 [(2,7),(3,5),(5,6),(6,7)] [[(1,0),(-1,1),(-1,4)],[(1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (2,5) [(-1,1),(1,4)]),
  (.clash (2,4) [(-1,1),(1,4)]),
  (.link 3 [] [[(1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(1,2),(2,3),(3,4),(4,6),(7,8)] [[(1,0),(-1,2),(-1,4)],[(1,4)],[(1,1)],[(1,2)],[(1,3)]]),
  (.link 7 [(1,2),(2,3),(3,5),(4,6),(5,6)] [[(1,0),(-1,3),(-1,4)],[(1,4)],[(1,1)],[(1,3)],[(1,2)]]),
  (.clash (2,3) [(-1,1),(1,4)]),
  (.clash (2,8) [(-1,2),(1,4)]),
  (.link 3 [(3,7),(4,5),(5,6),(7,8)] [[(1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (2,6) [(-1,2),(1,4)]),
  (.clash (2,7) [(-1,3),(1,4)]),
  (.clash (2,6) [(-1,3),(1,4)]),
  (.link 3 [(3,8),(5,6)] [[(1,4)],[(1,2)],[(1,1)],[(1,3)]]),
  (.clash (2,5) [(-1,3),(1,4)]),
  (.clash (2,4) [(-1,2),(1,4)]),
  (.link 7 [(1,2),(2,7),(3,5),(5,6),(6,7)] [[(1,0),(-1,1),(-1,4)],[(1,4)],[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (3,8) [(-1,2),(1,4)]),
  (.clash (5,7) [(1,1),(-1,4)]),
  (.clash (3,6) [(-1,2),(1,4)]),
  (.clash (3,7) [(-1,3),(1,4)]),
  (.clash (3,6) [(-1,3),(1,4)]),
  (.clash (4,8) [(1,1),(-1,4)]),
  (.clash (3,5) [(-1,3),(1,4)]),
  (.clash (3,4) [(-1,2),(1,4)]),
  (.link 2 [(6,8),(7,8)] [[(1,1)],[(1,4)],[(1,2)],[(1,3)]]),
  (.clash (3,6) [(1,1),(-1,4)]),
  (.clash (3,7) [(1,1),(-1,4)]),
  (.clash (3,8) [(1,1),(-1,4)]),
  (.clash (4,5) [(-1,3),(1,4)]),
  (.clash (6,7) [(1,2),(-1,4)]),
  (.clash (4,5) [(1,2),(-1,4)]),
  (.clash (6,8) [(1,3),(-1,4)]),
  (.clash (3,6) [(1,1),(-1,2),(-1,3),(1,4)])]

def family19 : List (List Block) := initial19 :: family18

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step19 : Over family19 := by
  apply stage step18 (small_system (T:=initial19) (by decide +kernel)) (cs:=transitions19)
  decide +kernel

def initial20 : List Block := [(4,6,8),(5,6,7)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions20 : List Next := [
  (.clash (3,6) [(1,0),(-1,1),(-1,2),(-1,3)]),
  (.clash (2,6) [(1,0),(-1,1),(-1,2),(-1,3)]),
  (.link 6 [(1,2),(2,5),(3,4),(4,6),(5,7),(6,8)] [[(1,3)],[(1,0),(-1,2),(-1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(1,2),(2,4),(3,5),(4,6),(5,8),(6,7)] [[(1,3)],[(1,0),(-1,1),(-1,3)],[(1,1)],[(1,2)]]),
  (.link 1 [(0,2),(1,3),(3,4),(4,5),(5,6),(6,7),(7,8)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(1,2),(2,4),(3,7),(4,6),(5,8),(6,8),(7,8)] [[(1,3)],[(1,0),(-1,1),(-1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(1,2),(2,5),(3,8),(4,6),(5,7)] [[(1,3)],[(1,0),(-1,2),(-1,3)],[(1,2)],[(1,1)]]),
  (.clash (1,6) [(1,0),(-1,1),(-1,2),(-1,3)]),
  (.link 6 [(2,5),(3,4),(4,6),(5,7),(6,8)] [[(1,3)],[(1,0),(-1,2),(-1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(2,4),(3,5),(4,6),(5,8),(6,7)] [[(1,3)],[(1,0),(-1,1),(-1,3)],[(1,1)],[(1,2)]]),
  (.link 1 [(0,1),(1,3),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,4),(3,7),(4,6),(5,8),(6,8),(7,8)] [[(1,3)],[(1,0),(-1,1),(-1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,5),(3,8),(4,6),(5,7)] [[(1,3)],[(1,0),(-1,2),(-1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(2,5),(3,4),(4,6),(5,7),(6,8),(7,8)] [[(1,3)],[(1,0),(-1,2),(-1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(2,4),(3,5),(4,6),(5,8),(6,7),(7,8)] [[(1,3)],[(1,0),(-1,1),(-1,3)],[(1,1)],[(1,2)]]),
  (.link 1 [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7),(7,8)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,4),(3,7),(4,6),(5,8),(6,8)] [[(1,3)],[(1,0),(-1,1),(-1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,5),(3,8),(4,6),(5,7),(7,8)] [[(1,3)],[(1,0),(-1,2),(-1,3)],[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (0,8) [(-1,1),(1,3)]),
  (.link 0 [(0,1),(1,2),(2,3),(5,7)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (0,6) [(-1,1),(1,3)]),
  (.clash (0,7) [(-1,2),(1,3)]),
  (.clash (0,6) [(-1,2),(1,3)]),
  (.link 0 [(0,1),(1,2),(2,3),(4,5),(5,8),(7,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.clash (0,5) [(-1,2),(1,3)]),
  (.clash (0,4) [(-1,1),(1,3)]),
  (.link 0 [(0,1),(1,2),(2,3),(4,7),(5,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.clash (0,6) [(1,0),(-1,1),(-1,2),(-1,3)]),
  (.link 6 [(2,5),(3,8),(4,6),(5,7),(7,8)] [[(1,0),(-1,2),(-1,3)],[(1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(2,4),(3,7),(4,6),(5,8),(6,8)] [[(1,0),(-1,1),(-1,3)],[(1,3)],[(1,1)],[(1,2)]]),
  (.link 1 [(1,3),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,4),(3,5),(4,6),(5,8),(6,7),(7,8)] [[(1,0),(-1,1),(-1,3)],[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,5),(3,4),(4,6),(5,7),(6,8),(7,8)] [[(1,0),(-1,2),(-1,3)],[(1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(2,5),(3,8),(4,6),(5,7)] [[(1,0),(-1,2),(-1,3)],[(1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(2,4),(3,7),(4,6),(5,8),(6,8),(7,8)] [[(1,0),(-1,1),(-1,3)],[(1,3)],[(1,1)],[(1,2)]]),
  (.link 1 [(1,2),(3,4),(4,5),(5,6),(6,7),(7,8)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,4),(3,5),(4,6),(5,8),(6,7)] [[(1,0),(-1,1),(-1,3)],[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(2,5),(3,4),(4,6),(5,7),(6,8)] [[(1,0),(-1,2),(-1,3)],[(1,3)],[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,3)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (1,8) [(-1,1),(1,3)]),
  (.link 0 [(1,2),(2,3),(5,7)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (1,6) [(-1,1),(1,3)]),
  (.clash (1,7) [(-1,2),(1,3)]),
  (.clash (1,6) [(-1,2),(1,3)]),
  (.link 0 [(1,2),(2,3),(4,5),(5,8),(7,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.clash (1,5) [(-1,2),(1,3)]),
  (.clash (1,4) [(-1,1),(1,3)]),
  (.link 0 [(1,2),(2,3),(4,7),(5,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(1,2),(2,5),(3,8),(4,6),(5,7)] [[(1,0),(-1,2),(-1,3)],[(1,3)],[(1,2)],[(1,1)]]),
  (.link 6 [(1,2),(2,4),(3,7),(4,6),(5,8),(6,8),(7,8)] [[(1,0),(-1,1),(-1,3)],[(1,3)],[(1,1)],[(1,2)]]),
  (.link 1 [(3,4),(4,5),(5,6),(6,7),(7,8)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(1,2),(2,4),(3,5),(4,6),(5,8),(6,7)] [[(1,0),(-1,1),(-1,3)],[(1,3)],[(1,1)],[(1,2)]]),
  (.link 6 [(1,2),(2,5),(3,4),(4,6),(5,7),(6,8)] [[(1,0),(-1,2),(-1,3)],[(1,3)],[(1,2)],[(1,1)]]),
  (.link 0 [(2,3)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (2,8) [(-1,1),(1,3)]),
  (.link 0 [(2,3),(5,7)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (2,6) [(-1,1),(1,3)]),
  (.clash (2,7) [(-1,2),(1,3)]),
  (.clash (2,6) [(-1,2),(1,3)]),
  (.link 0 [(2,3),(4,5),(5,8),(7,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.clash (2,5) [(-1,2),(1,3)]),
  (.clash (2,4) [(-1,1),(1,3)]),
  (.link 0 [(2,3),(4,7),(5,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.link 0 [] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (3,8) [(-1,1),(1,3)]),
  (.link 0 [(5,7)] [[(1,3)],[(1,1)],[(1,2)]]),
  (.clash (3,6) [(-1,1),(1,3)]),
  (.clash (3,7) [(-1,2),(1,3)]),
  (.clash (3,6) [(-1,2),(1,3)]),
  (.link 0 [(4,5),(5,8),(7,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.clash (3,5) [(-1,2),(1,3)]),
  (.clash (3,4) [(-1,1),(1,3)]),
  (.link 0 [(4,7),(5,8)] [[(1,3)],[(1,2)],[(1,1)]]),
  (.clash (4,7) [(-1,2),(1,3)]),
  (.clash (4,6) [(-1,2),(1,3)]),
  (.clash (5,6) [(-1,1),(1,3)]),
  (.clash (4,5) [(-1,2),(1,3)]),
  (.clash (6,7) [(1,1),(-1,3)]),
  (.clash (4,5) [(1,1),(-1,3)]),
  (.clash (6,8) [(1,2),(-1,3)]),
  (.clash (4,7) [(1,1),(-1,3)])]

def family20 : List (List Block) := initial20 :: family19

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step20 : Over family20 := by
  apply stage step19 (small_system (T:=initial20) (by decide +kernel)) (cs:=transitions20)
  decide +kernel

def initial21 : List Block := [(6,7,8)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions21 : List Next := [
  (.link 3 [(1,3),(2,6),(3,7),(4,8),(5,8),(6,8)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 3 [(1,2),(2,6),(3,7),(4,8),(5,8),(6,8),(7,8)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 3 [(1,2),(2,6),(3,7),(4,8),(5,7),(6,7)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 3 [(1,2),(2,6),(3,7),(4,8),(5,7),(6,8),(7,8)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,4),(3,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,4),(3,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,4),(3,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,8),(6,8),(7,8)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,7),(6,7)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,7),(6,8),(7,8)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,4),(3,5),(4,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,4),(3,5),(4,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,4),(3,5),(4,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,6)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,6),(6,8)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,4),(3,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,4),(3,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,4),(3,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,6),(6,7),(7,8)] [[(1,2)],[(1,0),(-1,1),(-1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,5),(4,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,5),(4,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,5),(4,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.clash (0,8) [(-1,1),(1,2)]),
  (.clash (0,7) [(-1,1),(1,2)]),
  (.clash (0,6) [(-1,1),(1,2)]),
  (.link 3 [(2,6),(3,7),(4,8),(5,6),(6,7),(7,8)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,6),(6,8)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,6)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 0 [(1,3),(2,4),(3,5),(4,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,3),(2,4),(3,5),(4,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,3),(2,4),(3,5),(4,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,7),(6,8),(7,8)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,7),(6,7)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,4),(3,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,4),(3,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,4),(3,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 3 [(2,6),(3,7),(4,8),(5,8),(6,8),(7,8)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,5),(4,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,5),(4,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,5),(4,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.clash (1,8) [(-1,1),(1,2)]),
  (.clash (1,7) [(-1,1),(1,2)]),
  (.clash (1,6) [(-1,1),(1,2)]),
  (.link 3 [(1,2),(2,6),(3,7),(4,8),(5,7),(6,8),(7,8)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 3 [(1,2),(2,6),(3,7),(4,8),(5,7),(6,7)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 0 [(2,4),(3,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(2,4),(3,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(2,4),(3,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 3 [(1,2),(2,6),(3,7),(4,8),(5,8),(6,8),(7,8)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 0 [(2,3),(3,5),(4,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(2,3),(3,5),(4,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(2,3),(3,5),(4,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(2,3),(3,4),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(2,3),(3,4),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(2,3),(3,4),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.clash (2,8) [(-1,1),(1,2)]),
  (.clash (2,7) [(-1,1),(1,2)]),
  (.clash (2,6) [(-1,1),(1,2)]),
  (.link 3 [(1,3),(2,6),(3,7),(4,8),(5,8),(6,8)] [[(1,0),(-1,1),(-1,2)],[(1,2)],[(1,1)]]),
  (.link 0 [(3,5),(4,5),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(3,5),(4,5),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(3,5),(4,5),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(3,4),(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(3,4),(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(3,4),(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.clash (3,8) [(-1,1),(1,2)]),
  (.clash (3,7) [(-1,1),(1,2)]),
  (.clash (3,6) [(-1,1),(1,2)]),
  (.link 0 [(5,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(5,6),(6,7),(7,8)] [[(1,2)],[(1,1)]]),
  (.link 0 [(5,6),(6,8)] [[(1,2)],[(1,1)]]),
  (.clash (4,8) [(-1,1),(1,2)]),
  (.clash (4,7) [(-1,1),(1,2)]),
  (.clash (4,6) [(-1,1),(1,2)]),
  (.clash (5,8) [(-1,1),(1,2)]),
  (.clash (5,7) [(-1,1),(1,2)]),
  (.clash (5,6) [(-1,1),(1,2)])]

def family21 : List (List Block) := initial21 :: family20

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step21 : Over family21 := by
  apply stage step20 (small_system (T:=initial21) (by decide +kernel)) (cs:=transitions21)
  decide +kernel

def initial22 : List Block := []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def transitions22 : List Next := [
  (.link 0 [(0,3),(1,4),(2,5),(3,6),(4,7),(5,8)] [[(1,1)]]),
  (.link 0 [(0,2),(1,4),(2,5),(3,6),(4,7),(5,8),(6,8)] [[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,5),(3,6),(4,7),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,4),(3,6),(4,7),(5,8),(6,7)] [[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,4),(3,5),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,4),(3,5),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,2),(1,3),(2,4),(3,5),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(0,1),(1,4),(2,5),(3,6),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,5),(3,6),(4,7),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,4),(3,6),(4,7),(5,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,4),(3,5),(4,7),(5,8),(6,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,4),(3,5),(4,6),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,3),(2,4),(3,5),(4,6),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,5),(3,6),(4,7),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,4),(3,6),(4,7),(5,8),(6,7)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,4),(3,5),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,4),(3,5),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,4),(3,5),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,6),(4,7),(5,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,5),(4,7),(5,8),(6,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,5),(4,6),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,5),(4,6),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(4,5),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(4,5),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)] [[(1,1)]]),
  (.link 0 [(1,4),(2,5),(3,6),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(1,3),(2,5),(3,6),(4,7),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(1,3),(2,4),(3,6),(4,7),(5,8)] [[(1,1)]]),
  (.link 0 [(1,3),(2,4),(3,5),(4,7),(5,8),(6,8)] [[(1,1)]]),
  (.link 0 [(1,3),(2,4),(3,5),(4,6),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(1,3),(2,4),(3,5),(4,6),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(1,2),(2,5),(3,6),(4,7),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,4),(3,6),(4,7),(5,8),(6,7)] [[(1,1)]]),
  (.link 0 [(1,2),(2,4),(3,5),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,4),(3,5),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,4),(3,5),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,6),(4,7),(5,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,5),(4,7),(5,8),(6,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,5),(4,6),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,5),(4,6),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(4,5),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(4,5),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(1,2),(2,3),(3,4),(4,5),(5,6)] [[(1,1)]]),
  (.link 0 [(2,5),(3,6),(4,7),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(2,4),(3,6),(4,7),(5,8),(6,7)] [[(1,1)]]),
  (.link 0 [(2,4),(3,5),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(2,4),(3,5),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(2,4),(3,5),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(2,3),(3,6),(4,7),(5,8)] [[(1,1)]]),
  (.link 0 [(2,3),(3,5),(4,7),(5,8),(6,8)] [[(1,1)]]),
  (.link 0 [(2,3),(3,5),(4,6),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(2,3),(3,5),(4,6),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(2,3),(3,4),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(2,3),(3,4),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(2,3),(3,4),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(2,3),(3,4),(4,5),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(2,3),(3,4),(4,5),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(2,3),(3,4),(4,5),(5,6)] [[(1,1)]]),
  (.link 0 [(3,6),(4,7),(5,8)] [[(1,1)]]),
  (.link 0 [(3,5),(4,7),(5,8),(6,8)] [[(1,1)]]),
  (.link 0 [(3,5),(4,6),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(3,5),(4,6),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(3,4),(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(3,4),(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(3,4),(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(3,4),(4,5),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(3,4),(4,5),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(3,4),(4,5),(5,6)] [[(1,1)]]),
  (.link 0 [(4,7),(5,8),(6,7),(7,8)] [[(1,1)]]),
  (.link 0 [(4,6),(5,8),(7,8)] [[(1,1)]]),
  (.link 0 [(4,6),(5,7)] [[(1,1)]]),
  (.link 0 [(4,5),(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(4,5),(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(4,5),(5,6)] [[(1,1)]]),
  (.link 0 [(5,8),(6,8),(7,8)] [[(1,1)]]),
  (.link 0 [(5,7),(6,7)] [[(1,1)]]),
  (.link 0 [(5,6)] [[(1,1)]]),
  (.link 0 [] [[(1,1)]])]

def family22 : List (List Block) := initial22 :: family21

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem step22 : Over family22 := by
  apply stage step21 (small_system (T:=initial22) (by decide +kernel)) (cs:=transitions22)
  decide +kernel

/-- Finite classification of the two group orders, with just one
remaining possible tangent pattern to exclude by real geometry. -/
theorem nine_orders {A B : Type} [AddCommGroup A] [AddCommGroup B] {m l : ℕ}
    {a : Ix → A} {b : Ix → B} (s : Rules m l a b) :
    recorded m l a b ∨ exceptGrid a b :=
  arithmetic_of_empty (step22 [] (.head _)) s

end GreenNine
end

/- ## 10. Four real tangent conditions on a centrally symmetric grid -/

noncomputable section
open Finset

namespace GreenNine

abbrev Plane := ℝ × ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Vec := Fin 4 → ℝ

/-- Coefficients in a general odd cubic through (±1,0) and (0,±1). -/
def point (p : Plane) : Vec :=
  let (x,y) := p
  ![x^3-x,y^3-y,x^2*y,x*y^2]

/-- Directional derivative at p in the direction of q. -/
def derivAt (p q : Plane) : Vec :=
  let (x,y) := p
  let (u,v) := q
  ![(u-x)*(3*x^2-1),(v-y)*(3*y^2-1),
    (u-x)*(2*x*y)+(v-y)*x^2,(u-x)*y^2+(v-y)*(2*x*y)]

def matLeft (b d : ℝ) : Mat :=
  Matrix.of ![point (b,-1-b),point (d,1+d),
    derivAt (-d,-1-d) (-b,1+b),derivAt (-b,1+b) (0,-1)]

def matRight (b d : ℝ) : Mat :=
  Matrix.of ![point (b,-1-b),point (d,1+d),
    derivAt (-d,-1-d) (b,-1-b),derivAt (-b,1+b) (-1,0)]

def minor3 (M : Mat) (i j k : Fin 4) : ℝ :=
  M 1 i * M 2 j * M 3 k - M 1 i * M 2 k * M 3 j -
  M 1 j * M 2 i * M 3 k + M 1 j * M 2 k * M 3 i +
  M 1 k * M 2 i * M 3 j - M 1 k * M 2 j * M 3 i

lemma expand4 (M : Mat) : M.det =
    (-1:ℝ)^0 * M 0 0 * minor3 M 1 2 3 +
    ((-1:ℝ)^1 * M 0 1 * minor3 M 0 2 3 +
    ((-1:ℝ)^2 * M 0 2 * minor3 M 0 1 3 +
    ((-1:ℝ)^3 * M 0 3 * minor3 M 0 1 2 + 0))) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Matrix.det_fin_three]
  rfl

def boundL (b d : ℝ) := b^2*d^2+b^2*d-2*b*d-b-d
def boundR (b d : ℝ) := b^2*d^2+b^2*d+2*b*d^2-b+d^2

set_option maxHeartbeats 2400000 in
lemma detL (b d : ℝ) : (matLeft b d).det =
    -16*b*d*(b+1)^2*(d+1)*(2*b*d+b+d)*boundL b d := by
  rw [expand4]
  simp [minor3,matLeft,point,derivAt,boundL]
  ring

set_option maxHeartbeats 2400000 in
lemma detR (b d : ℝ) : (matRight b d).det =
    16*b^2*d*(b+1)*(d+1)*(2*b*d+b+d)*boundR b d := by
  rw [expand4]
  simp [minor3,matRight,point,derivAt,boundR]
  ring

end GreenNine
end

/- ## 11. Order restrictions on two cubics with nine common marks -/

noncomputable section
open Finset

namespace GreenNine

structure General (b d : ℝ) : Prop where
  b0 : b ≠ 0
  b1 : b+1 ≠ 0
  d0 : d ≠ 0
  d1 : d+1 ≠ 0
  mix : 2*b*d+b+d ≠ 0

lemma not_both {b d : ℝ} (gen : General b d) (L : (matLeft b d).det = 0)
    (R : (matRight b d).det = 0) : False := by
  rw [detL] at L
  rw [detR] at R
  have x : boundL b d = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1,gen.mix] using L
  have y : boundR b d = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1,gen.mix] using R
  unfold boundL at x
  unfold boundR at y
  have f : d*(d+1)*(2*b+1)=0 := by linear_combination y-x
  have root := (mul_eq_zero.mp f).resolve_left (mul_ne_zero gen.d0 gen.d1)
  have e : b = -1/2 := by linarith
  rw [e] at x
  nlinarith [sq_nonneg (2*d+1)]

/-- The order on the grid is fixed by the triple list GreenNine.grid.
The labels of 2 and 3 have coordinates (1,0) and (0,1).
Vertex 6 is the common flex. -/
def shape (b d : ℝ) : Ix → Plane :=
  ![(-d,-1-d),(-b,1+b),(1,0),(0,1),(0,-1),(-1,0),(0,0),(b,-1-b),(d,1+d)]

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}

structure Realizes (a : Ix → A) (p : Ix → Plane) (c : Vec) : Prop where
  nz : c ≠ 0
  on : ∀ i, dotProduct (point (p i)) c = 0
  tangent : ∀ i j, i ≠ j → arrow a i j → dotProduct (derivAt (p i) (p j)) c = 0

def Charts (a : Ix → A) (b : Ix → B) : Prop :=
  ∀ σ : Equiv.Perm Ix, Holds (a ∘ σ) grid → Holds (b ∘ σ) grid →
    ∃ x y : ℝ, General x y ∧
      (∃ c : Vec, Realizes (a ∘ σ) (shape x y) c) ∧
      (∃ c : Vec, Realizes (b ∘ σ) (shape x y) c)

lemma left_of_tangents {x y : ℝ} {c : Vec} (hx : Realizes a (shape x y) c)
    (r : arrow a 0 1) (t : arrow a 1 4) : (matLeft x y).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,hx.nz,?_⟩
  funext i
  fin_cases i
  · exact hx.on 7
  · exact hx.on 8
  · exact hx.tangent 0 1 (by decide) r
  · exact hx.tangent 1 4 (by decide) t

lemma right_of_tangents {x y : ℝ} {c : Vec} (hx : Realizes b (shape x y) c)
    (r : arrow b 0 7) (t : arrow b 1 5) : (matRight x y).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,hx.nz,?_⟩
  funext i
  fin_cases i
  · exact hx.on 7
  · exact hx.on 8
  · exact hx.tangent 0 7 (by decide) r
  · exact hx.tangent 1 5 (by decide) t

theorem real_grid (h : Charts a b) : ¬exceptGrid a b := by
  rintro ⟨σ,⟨ha,hb,u,v,w,z⟩|⟨hb,ha,u,v,w,z⟩⟩
  · obtain ⟨_,_,p,⟨_,c⟩,⟨_,d⟩⟩ := h σ ha hb
    exact not_both p (left_of_tangents c u v) (right_of_tangents d w z)
  · obtain ⟨_,_,p,⟨_,c⟩,⟨_,d⟩⟩ := h σ ha hb
    exact not_both p (left_of_tangents d u v) (right_of_tangents c w z)

/-- A relabeling certificate includes the exact shape data used in all four cases. -/
theorem full_pattern (law : Rules m l a b) (h : Charts a b) : recorded m l a b :=
  (nine_orders law).resolve_right (real_grid h)

/-- A more precise version retaining the witnesses for the order-13 case. -/
theorem tangent_pattern (law : Rules m l a b) (h : Charts a b) : classified m l a b :=
  (full_pattern law h).trim

/-- The arithmetic obstruction from a real arrangement of nine simple
base points. Only the group hypotheses Rules and the coordinate hypothesis
Charts are assumed. -/
theorem tangent_orders (law : Rules m l a b) (h : Charts a b) : ordersAllowed m l :=
  (tangent_pattern law h).orders

end GreenNine
end

/- ## 12. The final real grid with a factor of thirteen -/

noncomputable section
open Finset

namespace GreenNine

def mat10 (b d : ℝ) : Mat :=
  Matrix.of ![point (b,-1-b),point (d,1+d),
    derivAt (-d,-1-d) (-b,1+b),derivAt (-b,1+b) (d,1+d)]

def mat13 (b d : ℝ) : Mat :=
  Matrix.of ![point (b,-1-b),point (d,1+d),
    derivAt (-d,-1-d) (0,1),derivAt (-b,1+b) (-1,0)]

def factor13 (b d : ℝ) :=
  b^3*d^3+b^3*d^2+2*b^2*d^3-2*b^2*d^2-4*b^2*d-b^2+b*d^3-3*b*d^2-2*b*d-d^2

set_option maxHeartbeats 2400000 in
lemma det10 (b d : ℝ) : (mat10 b d).det =
    16*b*d^2*(b+1)^2*(d+1)*(b*d+b-1)*(2*b*d+b+d)^2 := by
  rw [expand4]
  simp [minor3,mat10,point,derivAt]
  ring

set_option maxHeartbeats 2400000 in
lemma det13 (b d : ℝ) : (mat13 b d).det =
    -16*b*d*(b+1)*(d+1)*factor13 b d := by
  rw [expand4]
  simp [minor3,mat13,point,derivAt,factor13]
  ring

lemma unique13 {b d : ℝ} (gen : General b d) (L : (mat10 b d).det = 0)
    (R : (mat13 b d).det = 0) : b = d+3/2 ∧ 2*d^2+5*d+1 = 0 := by
  rw [det10] at L
  rw [det13] at R
  have x : b*d+b-1 = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1,gen.mix] using L
  have y : factor13 b d = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1] using R
  unfold factor13 at y
  have z : 2*d^2+5*d+1 = 0 := by
    linear_combination
      (b^2*d^3+b^2*d^2+2*b*d^3-b*d^2-4*b*d-b+d^3-d^2-5*d-1)*x - (d+1)*y
  refine ⟨?_,z⟩
  apply mul_right_cancel₀ gen.d1
  linear_combination x - z/2

def curve10 (d : ℝ) : Vec := ![(5*d+11)/2,1,7*d+18,(13*d+23)/2]

def curve13 (d : ℝ) : Vec := ![(13*d+27)/8,1,(7*d+21)/4,(21*d+35)/8]

def fixScale (M : Mat) : Mat := Matrix.of ![M 0,M 1,M 2,![0,1,0,0]]

lemma scale_unique {M : Mat} {c v : Vec} (nz : (fixScale M).det ≠ 0)
    (cz : M.mulVec c = 0) (vx : (fixScale M).mulVec v = ![0,0,0,1]) :
    c = c 1 • v := by
  by_contra ne
  apply nz
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c - c 1 • v,sub_ne_zero.mpr ne,?_⟩
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,vx,sub_eq_zero]
  funext i
  fin_cases i
  · have := congrFun cz 0
    simpa [fixScale,Matrix.mulVec] using this
  · have := congrFun cz 1
    simpa [fixScale,Matrix.mulVec] using this
  · have := congrFun cz 2
    simpa [fixScale,Matrix.mulVec] using this
  · simp [fixScale,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

set_option maxHeartbeats 2600000 in
lemma scale10 (d : ℝ) (q : 2*d^2+5*d+1 = 0) :
    (fixScale (mat10 (d+3/2) d)).det ≠ 0 ∧
    (fixScale (mat10 (d+3/2) d)).mulVec (curve10 d) = ![0,0,0,1] := by
  constructor
  · have e : (fixScale (mat10 (d+3/2) d)).det = -d-1/2 := by
      rw [expand4]
      simp [minor3,fixScale,mat10,point,derivAt]
      linear_combination
        (4*d^7+26*d^6+58*d^5+91*d^4/2-19*d^3/4-16*d^2-3*d/2+1/2)*q
    rw [e]
    intro h
    have := show d = -1/2 by linarith
    rw [this] at q
    norm_num at q
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,fixScale,mat10,curve10,point,derivAt]
    · linear_combination (2*d+3)*(2*d+5)/4*q
    · linear_combination 8*d*(d+1)*q
    · linear_combination (20*d^2+21*d-2)*q

set_option maxHeartbeats 2600000 in
lemma scale13 (d : ℝ) (q : 2*d^2+5*d+1 = 0) :
    (fixScale (mat13 (d+3/2) d)).det ≠ 0 ∧
    (fixScale (mat13 (d+3/2) d)).mulVec (curve13 d) = ![0,0,0,1] := by
  constructor
  · have e : (fixScale (mat13 (d+3/2) d)).det = 6*d+1 := by
      rw [expand4]
      simp [minor3,fixScale,mat13,point,derivAt]
      linear_combination (2*d^6+6*d^5-5*d^4/2-39*d^3/2-31*d^2/2-d-1)*q
    rw [e]
    intro h
    have := show d = -1/6 by linarith
    rw [this] at q
    norm_num at q
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,fixScale,mat13,curve13,point,derivAt]
    · linear_combination 5*(2*d+3)*(2*d+5)/16*q
    · linear_combination 3*d*(d+1)*q
    · linear_combination (2*d+1)*(9*d+8)/2*q

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B} {T : List Block}

lemma Realizes.recover {p : Ix → Plane} {c v : Vec} (hx : Realizes a p c)
    (hs : c = c 1 • v) : Realizes a p v := by
  have hn : c 1 ≠ 0 := by
    intro hy
    rw [hy,zero_smul] at hs
    exact hx.nz hs
  have dot (z : Vec) (hz : dotProduct z c = 0) : dotProduct z v = 0 := by
    rw [hs,dotProduct_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn
  refine ⟨?_,fun i => dot _ (hx.on i),fun i j e r => dot _ (hx.tangent i j e r)⟩
  intro h
  rw [h,smul_zero] at hs
  exact hx.nz hs

def Shape13 (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  10 ∣ m ∧ 13 ∣ l ∧
  ∃ (σ : Equiv.Perm Ix) (d : ℝ), model13 (a ∘ σ) (b ∘ σ) ∧
    2*d^2+5*d+1 = 0 ∧ General (d+3/2) d ∧
    Realizes (a ∘ σ) (shape (d+3/2) d) (curve10 d) ∧
    Realizes (b ∘ σ) (shape (d+3/2) d) (curve13 d)

lemma witnessed13.shape (v : witnessed13 m l a b) (h : Charts a b) : Shape13 m l a b := by
  obtain ⟨ma,lb,σ,e⟩ := v
  obtain ⟨x,d,g,⟨c,hc⟩,⟨f,hf⟩⟩ := h σ e.1 e.2.1
  obtain ⟨vhold,whold,u,w,r,t⟩ := e
  have ce : (mat10 x d).mulVec c = 0 := by
    funext i
    fin_cases i
    · exact hc.on 7
    · exact hc.on 8
    · exact hc.tangent 0 1 (by decide) u
    · exact hc.tangent 1 8 (by decide) w
  have fe : (mat13 x d).mulVec f = 0 := by
    funext i
    fin_cases i
    · exact hf.on 7
    · exact hf.on 8
    · exact hf.tangent 0 3 (by decide) r
    · exact hf.tangent 1 5 (by decide) t
  obtain ⟨rfl',q⟩ := unique13 g
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c,hc.nz,ce⟩)
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨f,hf.nz,fe⟩)
  subst x
  exact ⟨ma,lb,σ,d,⟨vhold,whold,u,w,r,t⟩,q,g,
    hc.recover (scale_unique (scale10 d q).1 ce (scale10 d q).2),
    hf.recover (scale_unique (scale13 d q).1 fe (scale13 d q).2)⟩

/-- Apart from the first three divisibility patterns, the normalized curves
and all nine common coordinates are forced up to real conjugacy. -/
theorem grid13_only (law : Rules m l a b) (h : Charts a b) :
    (ordinaryOrders m l ∨ ordinaryOrders l m) ∨ Shape13 m l a b ∨ Shape13 l m b a := by
  rcases tangent_pattern law h with d|e|e
  · exact .inl d
  · exact .inr (.inl (e.shape h))
  · apply Or.inr
    apply Or.inr
    apply e.shape
    intro σ hb ha
    obtain ⟨x,y,g,c,f⟩ := h σ ha hb
    exact ⟨x,y,g,f,c⟩

end GreenNine
end

/- ## 13. An axis point forced by divisibility by four -/

noncomputable section
open Finset

namespace GreenNine

/-- The factor in the Weierstrass change of coordinates at the common flex. -/
def leading (c : Vec) : ℝ := c 0 - c 2 * c 0 + c 3 * c 0 ^ 2 - c 0 ^ 3

/-- At [1:v:0] the value of the homogeneous cubic on the axis. -/
def onAxis (c : Vec) (v : ℝ) : ℝ := c 0 + c 2*v + c 3*v^2 + c 1*v^3

/-- The tangent at [1:0:1] evaluated at [1:v:0]. -/
def hitsAxis (c : Vec) (v : ℝ) : ℝ := 2*c 0 + (c 2 - c 1)*v

/-- The marked point on the order-ten curve lies strictly to the left
of the root hit by the other tangent in the monic model. -/
lemma axis13_facts {d : ℝ} (q : 2*d^2+5*d+1 = 0) :
    let E := curve10 d
    let F := curve13 d
    let v := -2*d-2
    onAxis E v = 0 ∧ hitsAxis F v = 0 ∧ leading E ≠ 0 ∧
    E 0 ≠ 0 ∧ E 0 + v ≠ 0 ∧
    leading E / E 0 = 11+5*d ∧ leading E / (E 0 + v) = 16+7*d ∧
    11+5*d < 16+7*d := by
  dsimp only
  have t : leading (curve10 d) ≠ 0 := by
    have e : leading (curve10 d) = (217+95*d)/4 := by
      simp [leading,curve10]
      linear_combination 5*(10*d+27)/4*q
    rw [e]
    intro h
    have := show d = -217/95 by linarith
    rw [this] at q
    norm_num at q
  have a : leading (curve10 d) = (11+5*d) * curve10 d 0 := by
    simp [leading,curve10]
    linear_combination 5*(5*d+11)/2*q
  have b : leading (curve10 d) = (16+7*d) * (curve10 d 0 + (-2*d-2)) := by
    simp [leading,curve10]
    linear_combination (25*d+64)/2*q
  have s : curve10 d 0 ≠ 0 := fun h => t (by rw [a,h,mul_zero])
  have u : curve10 d 0 + (-2*d-2) ≠ 0 := fun h => t (by rw [b,h,mul_zero])
  refine ⟨?_,?_,t,s,u,(div_eq_iff s).mpr a,(div_eq_iff u).mpr b,?_⟩
  · simp [onAxis,curve10]
    linear_combination 3*(6*d+5)/2*q
  · simp [hitsAxis,curve13]
    linear_combination (-7/4)*q
  · by_contra! h
    have hd : d ≤ -5/2 := by linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show d ≤ 0 by linarith) (show 2*d+5 ≤ 0 by linarith)]

variable {G : Type} [AddCommGroup G]

/-- An index-two subgroup of H contains a nonzero element of order two
if 4 divides the order of H. With an outside involution T this forces
the whole subgroup of order four, in particular the specified point R. -/
lemma force_axis (H K : AddSubgroup G) [Finite H] (T R : G)
    (index : Nat.card (H ⧸ K.addSubgroupOf H) = 2) (div : 4 ∣ Nat.card H)
    (memT : T ∈ H) (outT : T ∉ K)
    (roots : ∀ u : G, (2 : ℕ) • u = 0 → u = 0 ∨ u = T ∨ u = R ∨ u = R+T) :
    R ∈ H := by
  have h := (K.addSubgroupOf H).card_eq_card_quotient_mul_card_addSubgroup
  rw [index] at h
  have e : 2 ∣ Nat.card (K.addSubgroupOf H) := by omega
  obtain ⟨u,hu⟩ := exists_prime_addOrderOf_dvd_card' 2 e
  have en : (2 : ℕ) • u = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hu])
  have z : ((u : H) : G) ≠ 0 := by
    intro hn
    have u0 : u = 0 := Subtype.ext (Subtype.ext hn)
    rw [u0] at hu
    norm_num at hu
  have y : ((u : H) : G) ≠ T := by
    intro h'
    have hm : ((u : H) : G) ∈ K := u.property
    exact outT (h' ▸ hm)
  have hw : (2 : ℕ) • ((u : H) : G) = 0 := by
    rw [← AddSubgroup.coe_nsmul,← AddSubgroup.coe_nsmul,en]
    rfl
  have hg : ((u : H) : G) ∈ H := (u : H).property
  rcases roots _ hw with p|p|p|p
  · exact (z p).elim
  · exact (y p).elim
  · rwa [← p]
  · have := H.sub_mem hg memT
    rwa [p,add_sub_cancel_right] at this

/-- The order-ten point P and the involution R determine three distinct
marks. An additional point outside this group on their line is fatal. -/
theorem axis_triple (H K : AddSubgroup G) [Finite H] (P T R : G)
    (index : Nat.card (H ⧸ K.addSubgroupOf H) = 2) (div : 4 ∣ Nat.card H)
    (memT : T ∈ H) (outT : T ∉ K)
    (roots : ∀ u : G, (2 : ℕ) • u = 0 → u = 0 ∨ u = T ∨ u = R ∨ u = R+T)
    (memP : P ∈ H) (ordP : addOrderOf P = 10) (invR : (2 : ℕ) • R = 0) :
    R ∈ H ∧ -(P+R) ∈ H ∧ P ≠ R ∧ P ≠ -(P+R) ∧ R ≠ -(P+R) := by
  have hr := force_axis H K T R index div memT outT roots
  have hx : (4 : ℕ) • P ≠ 0 := by
    rw [Ne,← addOrderOf_dvd_iff_nsmul_eq_zero,ordP]
    decide
  refine ⟨hr,H.neg_mem (H.add_mem memP hr),?_,?_,?_⟩
  · intro h
    apply hx
    rw [h,show 4 = 2+2 by rfl,add_smul,invR,add_zero]
  · intro h
    have e : (2 : ℕ) • P = -R := by
      rw [two_smul]
      calc
        P+P = -(P+R)+P := congrArg (· + P) h
        _ = -R := by abel
    apply hx
    rw [show 4 = 2+2 by rfl,add_smul,e,← neg_add,← two_smul ℕ,invR,neg_zero]
  · intro h
    have e : P = 0 := by
      calc
        P = -(R + (-(P+R))) := by abel
        _ = -(R+R) := congrArg (fun z => -(R+z)) h.symm
        _ = 0 := by rw [← two_smul ℕ,invR,neg_zero]
    exact hx (by rw [e,smul_zero])

end GreenNine
end

/- ## 14. Rigidity of the marked curves in the other two isolated cases -/

noncomputable section
open Finset

namespace GreenNine

def matOther10 (b d : ℝ) : Mat :=
  Matrix.of ![point (b,-1-b),point (d,1+d),
    derivAt (-d,-1-d) (b,-1-b),derivAt (-b,1+b) (-d,-1-d)]

set_option maxHeartbeats 2400000 in
lemma detOther10 (b d : ℝ) : (matOther10 b d).det =
    16*b^2*d*(b+1)*(d+1)^2*(b*d+d-1)*(2*b*d+b+d)^2 := by
  rw [expand4]
  simp [minor3,matOther10,point,derivAt]
  ring

lemma unique11 {b d : ℝ} (gen : General b d) (L : (matOther10 b d).det = 0)
    (R : (matLeft b d).det = 0) : b = d/2-1 ∧ d^2-2 = 0 := by
  rw [detOther10] at L
  rw [detL] at R
  have x : b*d+d-1 = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1,gen.mix] using L
  have y : boundL b d = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1,gen.mix] using R
  unfold boundL at y
  have z : d^2-2 = 0 := by
    linear_combination y - (b*(d+1)-d-2)*x
  refine ⟨?_,z⟩
  apply mul_right_cancel₀ gen.d0
  linear_combination x - z/2

lemma unique10 {b d : ℝ} (gen : General b d) (L : (mat10 b d).det = 0)
    (R : (matOther10 b d).det = 0) : b = d ∧ d^2+d-1 = 0 := by
  rw [det10] at L
  rw [detOther10] at R
  have x : b*d+b-1 = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1,gen.mix] using L
  have y : b*d+d-1 = 0 := by
    simpa [mul_eq_zero,gen.b0,gen.b1,gen.d0,gen.d1,gen.mix] using R
  have h : b = d := by linarith
  subst b
  exact ⟨rfl,by linarith⟩

def tenSquare (d : ℝ) : Vec := ![-d-3/2,1,4*d+6,-3*d-7/2]

def elevenSquare (d : ℝ) : Vec := ![-(3*d+4)/4,1,(d+2)/2,-(3*d+4)/4]

def mirrorLeft (d : ℝ) : Vec := ![-5*d-8,1,-2*d-3,-d-2]

def mirrorRight (d : ℝ) : Vec := ![5*d+8,1,-2*d-3,d+2]

set_option maxHeartbeats 2600000 in
lemma scaleTenSquare (d : ℝ) (q : d^2-2 = 0) :
    (fixScale (matOther10 (d/2-1) d)).det ≠ 0 ∧
    (fixScale (matOther10 (d/2-1) d)).mulVec (tenSquare d) = ![0,0,0,1] := by
  constructor
  · have e : (fixScale (matOther10 (d/2-1) d)).det = 8-6*d := by
      rw [expand4]
      simp [minor3,fixScale,matOther10,point,derivAt]
      linear_combination (-d^7/2+7*d^6/4-5*d^5/4-3*d^3/2+2*d^2-3*d+4)*q
    rw [e]
    intro h
    have := show d = 4/3 by linarith
    rw [this] at q
    norm_num at q
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,fixScale,matOther10,tenSquare,point,derivAt]
    · linear_combination -d*(d-2)*q
    · ring
    · linear_combination (d+2)*(2*d-1)*q

set_option maxHeartbeats 2600000 in
lemma scaleElevenSquare (d : ℝ) (q : d^2-2 = 0) :
    (fixScale (matLeft (d/2-1) d)).det ≠ 0 ∧
    (fixScale (matLeft (d/2-1) d)).mulVec (elevenSquare d) = ![0,0,0,1] := by
  constructor
  · have e : (fixScale (matLeft (d/2-1) d)).det = 4*d-4 := by
      rw [expand4]
      simp [minor3,fixScale,matLeft,point,derivAt]
      linear_combination (d^7/2-7*d^6/4+d^5/4+3*d^4/2+2*d^3-d^2+2*d-2)*q
    rw [e]
    intro h
    have := show d = 1 by linarith
    rw [this] at q
    norm_num at q
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,fixScale,matLeft,elevenSquare,point,derivAt]
    · linear_combination -d*(d-2)/4*q
    · linear_combination -d*(d+1)*q
    · linear_combination -(d+1)*(5*d+2)/2*q

set_option maxHeartbeats 2600000 in
lemma scaleMirrorLeft (d : ℝ) (q : d^2+d-1 = 0) :
    (fixScale (mat10 d d)).det ≠ 0 ∧
    (fixScale (mat10 d d)).mulVec (mirrorLeft d) = ![0,0,0,1] := by
  constructor
  · have e : (fixScale (mat10 d d)).det = 8*d-8 := by
      rw [expand4]
      simp [minor3,fixScale,mat10,point,derivAt]
      linear_combination (8*d^7+16*d^6+8*d^5-8*d^4-8*d^3-8*d^2-8)*q
    rw [e]
    intro h
    have := show d = 1 by linarith
    rw [this] at q
    norm_num at q
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,fixScale,mat10,mirrorLeft,point,derivAt]
    · linear_combination -4*d*(d+1)*q
    · linear_combination -8*d*(d+1)*q
    · linear_combination -4*(d+1)*(2*d+1)*q

set_option maxHeartbeats 2600000 in
lemma scaleMirrorRight (d : ℝ) (q : d^2+d-1 = 0) :
    (fixScale (matOther10 d d)).det ≠ 0 ∧
    (fixScale (matOther10 d d)).mulVec (mirrorRight d) = ![0,0,0,1] := by
  constructor
  · have e : (fixScale (matOther10 d d)).det = 8-16*d := by
      rw [expand4]
      simp [minor3,fixScale,matOther10,point,derivAt]
      linear_combination (-8*d^7-16*d^6-16*d^5-8*d^4-8*d^3-8*d+8)*q
    rw [e]
    intro h
    have := show d = 1/2 by linarith
    rw [this] at q
    norm_num at q
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,fixScale,matOther10,mirrorRight,point,derivAt]
    · linear_combination 8*d*(d+1)*q
    · linear_combination 4*d*(d+1)*q
    · linear_combination 12*d*(2*d+1)*q


variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m l : ℕ} {a : Ix → A} {b : Ix → B}

def Shape10 (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  10 ∣ m ∧ 10 ∣ l ∧
  ∃ (σ : Equiv.Perm Ix) (d : ℝ), embedded .ten (a ∘ σ) (b ∘ σ) ∧
    d^2+d-1 = 0 ∧ General d d ∧
    Realizes (a ∘ σ) (shape d d) (mirrorLeft d) ∧
    Realizes (b ∘ σ) (shape d d) (mirrorRight d)

def Shape11 (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  10 ∣ m ∧ 11 ∣ l ∧
  ∃ (σ : Equiv.Perm Ix) (d : ℝ), embedded .eleven (a ∘ σ) (b ∘ σ) ∧
    d^2-2 = 0 ∧ General (d/2-1) d ∧
    Realizes (a ∘ σ) (shape (d/2-1) d) (tenSquare d) ∧
    Realizes (b ∘ σ) (shape (d/2-1) d) (elevenSquare d)

lemma found.mirror (v : found .ten m l a b) (h : Charts a b) : Shape10 m l a b := by
  obtain ⟨ma,lb,σ,e⟩ := v
  obtain ⟨x,d,g,⟨c,hc⟩,⟨f,hf⟩⟩ := h σ (grid_rows e.1) (grid_rows e.2)
  have ce : (mat10 x d).mulVec c = 0 := by
    funext i
    fin_cases i
    · exact hc.on 7
    · exact hc.on 8
    · exact hc.tangent 0 1 (by decide) (e.1 _ (.head _))
    · exact hc.tangent 1 8 (by decide) (e.1 _ (.tail _ (.head _)))
  have fe : (matOther10 x d).mulVec f = 0 := by
    funext i
    fin_cases i
    · exact hf.on 7
    · exact hf.on 8
    · exact hf.tangent 0 7 (by decide) (e.2 _ (.head _))
    · exact hf.tangent 1 0 (by decide) (e.2 _ (.tail _ (.head _)))
  obtain ⟨rfl',q⟩ := unique10 g
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c,hc.nz,ce⟩)
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨f,hf.nz,fe⟩)
  subst x
  exact ⟨ma,lb,σ,d,e,q,g,
    hc.recover (scale_unique (scaleMirrorLeft d q).1 ce (scaleMirrorLeft d q).2),
    hf.recover (scale_unique (scaleMirrorRight d q).1 fe (scaleMirrorRight d q).2)⟩

lemma found.square (v : found .eleven m l a b) (h : Charts a b) : Shape11 m l a b := by
  obtain ⟨ma,lb,σ,e⟩ := v
  obtain ⟨x,d,g,⟨c,hc⟩,⟨f,hf⟩⟩ := h σ (grid_rows e.1) (grid_rows e.2)
  have ce : (matOther10 x d).mulVec c = 0 := by
    funext i
    fin_cases i
    · exact hc.on 7
    · exact hc.on 8
    · exact hc.tangent 0 7 (by decide) (e.1 _ (.head _))
    · exact hc.tangent 1 0 (by decide) (e.1 _ (.tail _ (.head _)))
  have fe : (matLeft x d).mulVec f = 0 := by
    funext i
    fin_cases i
    · exact hf.on 7
    · exact hf.on 8
    · exact hf.tangent 0 1 (by decide) (e.2 _ (.head _))
    · exact hf.tangent 1 4 (by decide) (e.2 _ (.tail _ (.head _)))
  obtain ⟨rfl',q⟩ := unique11 g
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c,hc.nz,ce⟩)
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨f,hf.nz,fe⟩)
  subst x
  exact ⟨ma,lb,σ,d,e,q,g,
    hc.recover (scale_unique (scaleTenSquare d q).1 ce (scaleTenSquare d q).2),
    hf.recover (scale_unique (scaleElevenSquare d q).1 fe (scaleElevenSquare d q).2)⟩

/-- All four possibilities after orienting the two curves. The first
retains a grid with one extra triple and one tangent on the first curve,
and two extra triples on the second, fixing the ten common triples. -/
def geometries (m l : ℕ) (a : Ix → A) (b : Ix → B) : Prop :=
  found .nine m l a b ∨ Shape10 m l a b ∨ Shape11 m l a b ∨ Shape13 m l a b

lemma found.geometry {j : Kind} (e : found j m l a b) (h : Charts a b) :
    geometries m l a b := by
  cases j
  · exact .inl e
  · exact .inr (.inl (e.mirror h))
  · exact .inr (.inr (.inl (e.square h)))
  · exact .inr (.inr (.inr (e.thirteen.shape h)))

/-- In addition to the group orders, the actual real curve equations are
forced in each case except the pencil through a group of order nine. -/
theorem full_geometry (law : Rules m l a b) (h : Charts a b) :
    geometries m l a b ∨ geometries l m b a := by
  obtain ⟨j,e|e⟩ := full_pattern law h
  · exact .inl (e.geometry h)
  · apply Or.inr
    apply e.geometry
    intro σ hb ha
    obtain ⟨x,y,g,c,f⟩ := h σ ha hb
    exact ⟨x,y,g,f,c⟩


/-- Group labels in the variable pencil, translated to the common flex. -/
theorem nine_labels (s : Side m a) (z : Side l b) (h : embedded .nine a b) :
    (3 : ℕ) • (a 3 - a 6) = 0 ∧ (3 : ℕ) • (a 2 - a 6) = a 3 - a 6 ∧
    (3 : ℕ) • (b 3 - b 6) = 0 := by
  have t := proved s h.1 (v:=multiple 3 (3,6))
    (w:=[(1,0),(1,1),(-1,3),(-1,4),(1,5),(-2,6),(-1,7)]) (by decide +kernel)
  have r := proved s h.1 (v:=fun i => multiple 3 (2,6) i - minusRow (3,6) i)
    (w:=[(1,2),(1,3),(-1,4),(-1,8)]) (by decide +kernel)
  have u := proved z h.2 (v:=multiple 3 (3,6))
    (w:=[(2,1),(1,2),(-1,3),(-1,4),(1,5),(-2,6)]) (by decide +kernel)
  rw [eval_multiple] at t u
  rw [eval_sub,eval_multiple,eval_minus,sub_eq_zero] at r
  exact ⟨t,r,u⟩

end GreenNine
end
