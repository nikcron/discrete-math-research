import SixLines

/-!
# Two simultaneous additions along ordinary vertical lines

Choose one new point on each vertical. Require their join to pass
through a prescribed old point on a third vertical. Only finitely
many slopes of the join are forbidden.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

namespace Extension

variable {A : Finset Pt} {a b c d p q r : Pt}

structure Clean (A : Finset Pt) (p : Pt) : Prop where
  fresh : p ∉ A
  vertical : ∀ a ∈ A, ∀ b ∈ A, a≠b → area a b p=0 → a.1=p.1 ∧ b.1=p.1

structure Vertical (A : Finset Pt) (a b : Pt) : Prop where
  first : a ∈ A
  second : b ∈ A
  ne : a≠b
  eq : a.1=b.1
  two : ∀ r ∈ A, r.1=a.1 → r=a ∨ r=b

lemma vertical_area (eq : a.1=b.1) (ne : a≠b) (h : area a b p=0) : p.1=a.1 := by
  have n : b.2-a.2≠0 := sub_ne_zero.mpr fun e => ne (Prod.ext eq e.symm)
  unfold area at h
  rw [←eq,sub_self,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero_iff_right n] at h
  exact sub_eq_zero.mp h

lemma Vertical.ordinary (h : Vertical A a b) : ¬ Rich A a b := by
  rintro ⟨_,r,hr,l,j,e⟩
  exact (h.two r hr (vertical_area h.eq h.ne ((on_line h.ne).mp e))).elim l j

lemma Vertical.room (h : Vertical A a b) :
    (A.filter fun t => t.1=a.1).card ≤ 2 := by
  apply le_trans _ (card_le_two (a:=a) (b:=b))
  apply card_le_card
  intro t ht
  obtain ⟨u,v⟩ := mem_filter.mp ht
  simpa only [mem_insert,mem_singleton] using h.two _ u v

def atSlope (p : Pt) (x s : ℝ) : Pt := (x,p.2+s*(x-p.1))
def evalLine (x : ℝ) (t : Pt × Pt) :=
  t.1.2+(x-t.1.1)*(t.2.2-t.1.2)/(t.2.1-t.1.1)
def exclusions (A : Finset Pt) (p : Pt) (x : ℝ) :=
  let Z := A.image Prod.snd ∪ (A ×ˢ A).image (evalLine x)
  Z.image fun z => (z-p.2)/(x-p.1)

theorem clean {x s : ℝ} (h : x ≠ p.1) (hs : s ∉ exclusions A p x) :
    Clean A (atSlope p x s) := by
  let u := atSlope p x s
  have miss : u.2 ∉ A.image Prod.snd ∪ (A ×ˢ A).image (evalLine x) := by
    intro ht
    apply hs
    refine mem_image.mpr ⟨_,ht,?_⟩
    change (p.2+s*(x-p.1) - p.2)/(x-p.1) = s
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]
  refine ⟨fun e => miss (mem_union_left _ (mem_image_of_mem Prod.snd e)),?_⟩
  intro a ha b hb ne eq
  by_cases e : a.1=b.1
  · have g := vertical_area e ne eq
    exact ⟨g.symm,e.symm.trans g.symm⟩
  apply (miss (mem_union_right _ _)).elim
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
  change a.2+(u.1-a.1)*(b.2-a.2)/(b.1-a.1) = u.2
  rw [add_comm,←eq_sub_iff_add_eq,div_eq_iff (sub_ne_zero.mpr (Ne.symm e))]
  change area a b u=0 at eq
  unfold area at eq
  linear_combination -eq

theorem choose_pair (A : Finset Pt) {x y : ℝ}
    (hx : x≠r.1) (hy : y≠r.1) :
    ∃ p q, Clean A p ∧ Clean A q ∧ p.1=x ∧ q.1=y ∧ area p q r=0 := by
  obtain ⟨s,hs⟩ := (exclusions A r x ∪ exclusions A r y).exists_notMem
  rw [mem_union,not_or] at hs
  refine ⟨_,_,clean hx hs.1,clean hy hs.2,rfl,rfl,?_⟩
  simp only [atSlope,area]
  ring

def extend (A : Finset Pt) (p q : Pt) := insert p (insert q A)
lemma sub (A : Finset Pt) (p q : Pt) : A ⊆ extend A p q :=
  (subset_insert ..).trans (subset_insert ..)
lemma size (hp : Clean A p) (hq : Clean A q) (ne : p≠q) :
    (extend A p q).card=A.card+2 := by
  rw [extend,card_insert_of_notMem (by simpa only [mem_insert,not_or] using And.intro ne hp.fresh),
    card_insert_of_notMem hq.fresh]

theorem keep_cap (cap : Green69.AtMostOnLine 4 A)
    (hp : Clean A p) (hq : Clean A q)
    (wp : (A.filter fun t => t.1=p.1).card ≤ 2)
    (wq : (A.filter fun t => t.1=q.1).card ≤ 2) :
    Green69.AtMostOnLine 4 (extend A p q) := by
  intro S hs col
  by_cases k : S ⊆ A
  · exact cap S k col
  obtain ⟨r,hr,fresh⟩ := not_subset.mp k
  have u : Clean A r ∧ (A.filter fun t => t.1=r.1).card ≤ 2 := by
    rcases mem_insert.mp (hs hr) with e|e
    · exact e.symm ▸ And.intro hp wp
    rcases mem_insert.mp e with f|f
    · exact f.symm ▸ And.intro hq wq
    exact (fresh f).elim
  have T : S ⊆ insert p (insert q (S ∩ A)) := by
    intro x hx
    simp only [mem_insert,mem_inter]
    have h := hs hx
    simp only [extend,mem_insert] at h
    tauto
  have h := (card_le_card T).trans (card_insert_le ..)
  have he := card_insert_le q (S ∩ A)
  suffices bound : (S ∩ A).card ≤ 2 by omega
  by_contra! hlarge
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (S ∩ A).card by omega)
  have same {z} (hz : z ∈ S ∩ A) (d : x ≠ z) : x.1=r.1 ∧ z.1=r.1 := by
    obtain ⟨xs,xa⟩ := mem_inter.mp hx
    obtain ⟨zs,za⟩ := mem_inter.mp hz
    exact u.1.vertical x xa z za d
      ((on_line d).mp (col.mem_affineSpan_of_mem_of_ne xs zs hr d))
  apply hlarge.not_ge
  refine le_trans (card_le_card ?_) u.2
  intro z hz
  refine mem_filter.mpr ⟨(mem_inter.mp hz).2,?_⟩
  by_cases d : x=z
  · exact d ▸ (same hy ne).1
  exact (same hz d).2

end Extension
end OrchardFour
end
