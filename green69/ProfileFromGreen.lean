import SharpProfile
import GreenCandidate

/-! # The sharp Green 69 guarantees from the qualitative line theorem -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

/-
The original input to this proof is the source by CongressionalInsights in
https://github.com/lefttosolve2/open-math-agents/pull/286368 at
e99138c368bd7b6702ca6484add575ac438770d2, with its own credits.
We use its result about whole lines. The main verifier imports the
credited revision bundled as GreenCandidate. The supplemental script
verify-profile.py uses the exact original input instead.
-/
open OrchardRoots.Motion (Marked Marks)
open OrchardRoots.Sections (Strong)
open OrchardRoots.Cascade (trace)

variable {A X : Finset Pt} {T : Finset Rec} {k : ℕ}

def labels (t : Rec) : Fin 3 → Pt := ![t.1,t.2.1,t.2.2]

lemma col_labels {t : Rec} (h : Col A t) :
    Function.Injective (labels t) ∧ (∀ i, labels t i ∈ A ∧ labels t i ∈ carrier t) ∧
    carrier t = line[ℝ,labels t 0,labels t 1] := by
  obtain ⟨a,b,c,xy,xz,yz,l⟩ := h
  refine ⟨?_,?_,rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [labels,xy,xz,yz,xy.symm,xz.symm,yz.symm]
  intro i
  fin_cases i <;> simp [carrier,labels,a,b,c,l,left_mem_affineSpan_pair,right_mem_affineSpan_pair]

lemma make_marks (v : Valid A T) :
    ∃ p : Marks, Marked A (T.image carrier) p := by
  have pick : ∀ L ∈ T.image carrier, ∃ t ∈ T, carrier t=L :=
    fun L h => mem_image.mp h
  choose! f a eq using pick
  refine ⟨fun L => labels (f L),?_⟩
  intro L l
  obtain ⟨i,m,e⟩ := col_labels (v _ (a L l))
  exact ⟨i,fun j => ⟨(m j).1, (eq L l).le (m j).2⟩,(eq L l).symm.trans e⟩

lemma on_line_limit {t : Rec} (arc : Arc A X) (v : Col A t) (all : marks A t ⊆ X) :
    (marks A t).card ≤ 3 := by
  obtain ⟨F,z,d,rfl⟩ := arc
  have m : Marked A {carrier t} (fun _ => labels t) :=
    fun L h => (mem_singleton.mp h).symm ▸ col_labels v
  apply le_trans _ d.le
  exact OrchardRoots.Sections.intersections z (by omega) m (mem_singleton_self _)
    (fun _ e => (mem_filter.mp e).2) (fun _ e => (mem_filter.mp (all e)).2)

theorem supplied (kp : 0 < k) : Law k := by
  have source : Strong k :=
    OrchardTriple.Complete.strong kp (OrchardTriple.Complete.Cut.all kp)
  refine ⟨?_,fun a b c => on_line_limit a b c,fun a b => collection_size a b,?_⟩
  · rintro A X Y ⟨F,i,u,rfl⟩ ⟨G,j,v,rfl⟩ ne
    exact OrchardRoots.Cascade.trace_bound (A:=A) i j u v ne
  intro C cp
  obtain ⟨M,N,mp,h⟩ := source (C*k^3) (by positivity)
  refine ⟨M,N,mp,?_⟩
  intro A T a hcap v mass
  obtain ⟨p,o⟩ := make_marks v
  have dense : A.card^2 ≤ C*k^3*(T.image carrier).card := by
    rw [mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ (support_size hcap v))
  obtain ⟨G,g,d,U,l,b,all⟩ := h a hcap o dense
  refine ⟨trace A G,⟨G,g,d,rfl⟩,b.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_surjOn carrier
  intro L e
  obtain ⟨t,tin,rfl⟩ := mem_image.mp (l e)
  refine ⟨t,mem_filter.mpr ⟨tin,?_⟩,rfl⟩
  intro x hx
  obtain ⟨u,w⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,all _ e _ u w⟩

/-- Sharp lower bound for the union of r actual irreducible cubic traces. -/
theorem point_profile (k r : ℕ) (kp : 0 < k) (rp : 0 < r)
    {δ c : ℝ} (p : 0<δ) (u : δ≤1) (cp : 0<c) (small : c < guarantee r δ) :
    ∃ N : ℕ, ∀ A : Finset Pt, N ≤ A.card → Green69.AtMostOnLine k A →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ V : Traces, V.card ≤ r ∧ (∀ X ∈ V, Arc A X) ∧ c*A.card < ((V.biUnion id).card:ℝ) :=
  green_many (supplied kp) rp p u cp small

/-- Selected triples, with disjoint supports after deleting shared points. -/
theorem selected_profile (k r : ℕ) (kp : 0 < k) (rp : 0 < r)
    {δ c : ℝ} (p : 0<δ) (u : δ≤1) (cp : 0<c) (small : c < guarantee r δ) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card → Attain A T r (c*A.card) :=
  sharp (supplied kp) rp p u cp small

theorem single_profile (k : ℕ) (kp : 0 < k) {δ c : ℝ} (p : 0<δ) (u : δ≤1)
    (cp : 0<c) (small : c < fraction δ) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card →
      ∃ X, Arc A X ∧ (c*A.card)^2 < ((full A T X).card:ℝ) ∧ c*A.card < (X.card:ℝ) :=
  single_sharp (supplied kp) p u cp small

end GreenProfile
end
