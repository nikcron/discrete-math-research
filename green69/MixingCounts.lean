import Mathlib

/-!
# Counting marks on mixed lines

The results here are finite inequalities. In the application C is a
family of lines, with at most three marks on each of two cubics. The
geometric classification of the families is a separate written argument.
-/

open Finset
open scoped Classical
noncomputable section

namespace GreenMixing.Counts

def triples (n : ℕ) := n*(n-1)*(n-2)/6
def pairs (n : ℕ) := if 3 ≤ n then n*(n-1)/2 else 0
def added (f : ℕ → ℕ) (u v : ℕ) := f (u+v) - (f u + f v)

lemma three_each {u v : ℕ} (a : u ≤ 3) (b : v ≤ 3) :
    added triples u v ≤ 18 ∧ added pairs u v ≤ 9 ∧
    (u ≤ 1 ∨ v ≤ 1 → added triples u v ≤ 3 ∧ added pairs u v ≤ 3) := by
  interval_cases u <;> interval_cases v <;> decide

/-- Without a marked center, each mixed pair can be charged at most
one triple and three halves of a newly rich pair. -/
lemma two_each {u v : ℕ} (a : u ≤ 2) (b : v ≤ 2) :
    added triples u v ≤ u*v ∧ 2 * added pairs u v ≤ 3*u*v := by
  interval_cases u <;> interval_cases v <;> decide

/-- A marked center completes every cross pair. For a side with two
marks, closure ensures that its three pairs with the center are internal. -/
lemma centered {u v : ℕ} (a : u ≤ 2) (b : v ≤ 2) :
    added triples u v + u*v ≤ 2*u*v ∧
    pairs (1+u+v) - (pairs (1+u)+pairs (1+v)) ≤ 3*u*v ∧
    (u ≠ 1 → 2 * (pairs (1+u+v) - (pairs (1+u)+pairs (1+v))) ≤ 3*u*v) := by
  interval_cases u <;> interval_cases v <;> decide

/-- After centering at any common parameter, the union of the two sets
maps under doubling into their intersection. -/
theorem sum_intersections {G : Type*} [AddCommGroup G] (M N K : Finset G)
    (ker : ∀ t, t+t=0 → t ∈ K) (closed : ∀ t ∈ M ∪ N, t+t ∈ M ∩ N) :
    M.card + N.card ≤ (K.card+1)*(M ∩ N).card := by
  have bound : (M ∪ N).card ≤ K.card*(M ∩ N).card := by
    refine card_le_mul_card_image_of_maps_to (f:=fun t => t+t) closed _ ?_
    intro z _
    let S := (M ∪ N).filter (fun t => t+t=z)
    change S.card ≤ _
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      refine card_le_card_of_injOn (· - x) (fun y hy => ker _ ?_)
        (fun _ _ _ _ he => sub_left_inj.mp he)
      have ex := (mem_filter.mp hx).2
      have ey := (mem_filter.mp (show y ∈ S from hy)).2
      change x+x=z at ex
      change y+y=z at ey
      rw [sub_add_sub_comm,ex,ey,sub_self]
    · simp [not_nonempty_iff_eq_empty.mp h]
  rw [← card_union_add_card_inter,add_mul,one_mul]
  exact Nat.add_le_add_right bound _

/-- The two mark counts u and v may have arbitrary deletions. M covers
lines with at least two on the first side and one on the second. N is
the reverse cover. -/
theorem charge {α : Type*} {f : ℕ → ℕ} {c : ℕ}
    (unit : ∀ u v, u ≤ 3 → v ≤ 3 → added f u v ≤ 6+c ∧
      (u ≤ 1 ∨ v ≤ 1 → added f u v ≤ 3)) (zero : f 0 = 0)
    (S M N : Finset α) (u v : α → ℕ) (hs : ∀ t ∈ S, u t ≤ 3 ∧ v t ≤ 3)
    (left : ∀ t ∈ S, 2 ≤ u t → 1 ≤ v t → t ∈ M)
    (right : ∀ t ∈ S, 1 ≤ u t → 2 ≤ v t → t ∈ N)
    (one : added f 1 1 = 0) :
    ∑ t ∈ S, added f (u t) (v t) ≤ 3*(M.card+N.card)+c*(M ∩ N).card := by
  have cost (t : α) (ht : t ∈ S) :
      added f (u t) (v t) ≤
        (if t ∈ M then 3 else 0) + (if t ∈ N then 3 else 0) +
        (if t ∈ M ∩ N then c else 0) := by
    obtain ⟨a,b⟩ := unit _ _ (hs t ht).1 (hs t ht).2
    have h := left t ht
    have h' := right t ht
    by_cases i : u t = 0
    · simp [i,added,zero]
    by_cases j : v t = 0
    · simp [j,added,zero]
    by_cases l : u t = 1 ∧ v t = 1
    · simp [l.1,l.2,one]
    by_cases hm : t ∈ M
    · by_cases hn : t ∈ N
      · simpa [hm,hn] using a
      · have hv : v t ≤ 1 := by by_contra hv; exact hn (h' (by omega) (by omega))
        simpa [hm,hn] using b (.inr hv)
    · have hu : u t ≤ 1 := by by_contra hu; exact hm (h (by omega) (by omega))
      have hn := h' (by omega) (by omega)
      simpa [hm,hn] using b (.inl hu)
  apply (sum_le_sum cost).trans
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  have sub (T : Finset α) : (S.filter (· ∈ T)).card ≤ T.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  rw [mul_add,mul_comm 3 M.card,mul_comm 3 N.card,mul_comm c]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (sub M))
    (Nat.mul_le_mul_right _ (sub N))) (Nat.mul_le_mul_right _ (sub _))


/-- Formal cover of the common family by the two sets of parameters.
The bounds do not require all the points of either group to be retained. -/
theorem common {G : Type*} [AddCommGroup G]
    (M N K : Finset G) (ker : ∀ t, t+t=0 → t ∈ K)
    (closed : ∀ t ∈ M ∪ N, t+t ∈ M ∩ N)
    (S : Finset G) (u v : G → ℕ) (hs : ∀ t ∈ S, u t ≤ 3 ∧ v t ≤ 3)
    (left : ∀ t ∈ S, 2 ≤ u t → 1 ≤ v t → t ∈ M)
    (right : ∀ t ∈ S, 1 ≤ u t → 2 ≤ v t → t ∈ N) :
    let a := (M ∩ N).card
    let b := min (M.card+N.card) ((K.card+1)*a)
    (∑ t ∈ S, added triples (u t) (v t)) ≤ 3*b+12*a ∧
    (∑ t ∈ S, added pairs (u t) (v t)) ≤ 3*b+3*a := by
  dsimp only
  rw [min_eq_left (sum_intersections M N K ker closed)]
  exact ⟨charge (fun _ _ i j => ⟨(three_each i j).1,fun h => ((three_each i j).2.2 h).1⟩)
    rfl S M N u v hs left right rfl,
    charge (fun _ _ i j => ⟨(three_each i j).2.1,fun h => ((three_each i j).2.2 h).2⟩)
    rfl S M N u v hs left right rfl⟩

/-- g is the common divisor. u counts unordered mixed triples and v counts
unordered rich pairs with no internal completion. w counts marks on the
first cubic outside the retained first group. l is the number of shared
marks less the number of outsiders. The inequalities in this type are
the inputs from the geometry of the two curves. -/
inductive Budget (g w : ℕ) (l : ℤ) (bothOdd : Prop) (u v : ℕ) : Prop
  /-- C is g times the number of smooth centers. P is the analogous
  quantity for other centers. D counts moving chords with one specified
  point on the opposite side. -/
  | separate (C P D : ℕ)
      (centers : C ≤ 2*g) (maps : C+P ≤ 4*g) (moves : D ≤ 2*g)
      (few : 0 < D → 2*C+P ≤ 4*g)
      (parity : C+P ≤ 2*g ∨ (C+P ≤ 3*g ∧ 2*D ≤ 3*g ∧ (bothOdd → D ≤ g)) ∨ D=0)
      (tri : u ≤ 4*C+P+3*D)
      (pair : v ≤ 6*C+3*P+3*D)
      (tight : w=0 → v ≤ 3*C+3*P+3*D)
  /-- A single family in the dual plane shared by two smooth cubics.
  L counts incidences of the parameters with the two sets. X counts
  parameters belonging to both. -/
  | smooth (L X : ℕ) (size : 2*X ≤ g) (slots : (X=0 ∧ L ≤ 4*g) ∨ L ≤ 5*X)
      (tri : u ≤ 3*L+12*X) (pair : v ≤ 3*L+3*X)
  /-- The analogous conic in the dual plane. P bounds contributions
  from the exterior centers and the common node. -/
  | conic (L X P : ℕ) (size : 2*X ≤ g) (slots : (X=0 ∧ L ≤ 2*g) ∨ L ≤ 3*X)
      (parity : bothOdd → L ≤ g)
      (extra : P ≤ 4*g)
      (tight : w=0 → P ≤ 3*g ∧ (1 ≤ l → P ≤ 2*g))
      (tri : u ≤ 3*L+12*X+P) (pair : v ≤ 3*L+3*X+3*P)

def bound (w : ℕ) (l : ℤ) (bothOdd : Prop) [Decidable bothOdd] :=
  if w ≠ 0 then 36
  else (if bothOdd then 24 else 27) + (if 1 ≤ l then 0 else 3)

/-- Constants in ordered units. Any bounded exceptional sets of lines
have to be added separately. -/
theorem sharp {g w u v : ℕ} {l : ℤ} {odd : Prop} [Decidable odd]
    (h : Budget g w l odd u v) : 6*u ≤ 87*g ∧ 2*v ≤ bound w l odd * g := by
  by_cases hw : w = 0
  · by_cases ho : odd <;> by_cases hl : 1 ≤ l <;>
      simp only [bound,hw,ho,hl,ne_eq,not_true_eq_false,ite_false,ite_true] <;>
      cases h with
      | separate C P D a b c d e f h i =>
        specialize i hw
        simp [ho] at e
        by_cases hd : 0 < D
        · specialize d hd
          omega
        · omega
      | smooth => omega
      | conic L X P a b c d e f h =>
        specialize e hw
        simp [ho] at c
        simp [hl] at e
        omega
  · simp [bound,hw]
    cases h with
    | separate C P D a b c d e f h i =>
      by_cases hd : 0 < D
      · specialize d hd
        omega
      · omega
    | smooth => omega
    | conic => omega


/-- Counts of lines in the construction. The two arguments give the
unordered contributions of the mixed triples and additional pairs on
one line in each row, or of that row in total when it has just one line.
The geometric partition into rows is proved in the accompanying paper. -/
def table (g i a b c d e f h j : ℕ) :=
  (g/2-6-6*i)*a + (g/2-6*(1-i))*b + 6*c + 6*d + e + 3*f +
  (g-6)*h + 3*(g-6-4*i)*j

def mixed (g i : ℕ) := table g i 18 3 3 (9+24*i) 19 4 1 1
def rich (g i : ℕ) := table g i 9 3 3 (7+8*i) 12 6 3 3

theorem example_table (g : ℕ) (hg : 0 < g) (ht : 12 ∣ g) :
    let i := if 24 ∣ g then 1 else 0
    6 * mixed g i + 282 = 87*g + 252*i ∧
    2 * rich g i + 108 + 48*i = 36*g := by
  dsimp only
  split <;> norm_num [mixed,rich,table] <;> omega

end GreenMixing.Counts
end
