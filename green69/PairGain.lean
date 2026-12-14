import VerticalPair
import FourTriangle

/-!
# Eighteen more ordered pairs

Two old ordinary pairs acquire a third point each. The two
new points and their old pivot contribute a third triangle.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

namespace Extension

variable {A : Finset Pt} {a b c d p q r : Pt}

def fan (a b p : Pt) := ({a,b,p} : Finset Pt).offDiag

lemma fan_card (ab : a≠b) (ap : a≠p) (bp : b≠p) : (fan a b p).card=6 := by
  rw [fan,offDiag_card,show ({a,b,p} : Finset Pt).card=3 from
    card_eq_three.mpr ⟨a,b,p,ab,ap,bp,rfl⟩]

lemma fan_edges (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A)
    (ab : a≠b) (ap : a≠p) (bp : b≠p) (e : area a b p=0) :
    fan a b p ⊆ edges A A A := by
  obtain ⟨u,v,w⟩ := three_rich ha hb hp ab ap bp.symm e
  have u' := u.symm
  have v' := v.symm
  have w' := w.symm
  rintro ⟨x,y⟩ h
  simp only [fan,mem_offDiag,mem_insert,mem_singleton] at h
  rw [edge]
  dsimp only
  grind

lemma ordinary (h : ¬ Rich A a b) (f : p ∉ A) : Disjoint (edges A A A) (fan a b p) := by
  have h' : ¬ Rich A b a := fun e => h e.symm
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  simp only [edge,fan,mem_offDiag,mem_insert,mem_singleton] at hx hy
  grind

lemma apart (ha : Vertical A a b) (hc : Vertical A c d) (ne : a.1≠c.1)
    (px : p.1=a.1) (qx : q.1=c.1) :
    Disjoint (fan a b p) (fan c d q) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  simp only [fan,mem_offDiag,mem_insert,mem_singleton] at hx hy
  have a₁ := ha.eq
  have a₂ := hc.eq
  grind

lemma cross (ha : Vertical A a b) (hq : Clean A q) (ne : a.1≠r.1) :
    Disjoint (fan a b p) (fan p q r) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  simp only [fan,mem_offDiag,mem_insert,mem_singleton] at hx hy
  have a₁ := ha.eq
  have a₂ := ha.first
  have a₃ := ha.second
  have q₁ := hq.fresh
  grind

lemma upgrade (ha : Vertical A a b) (hc : Vertical A c d) (hp : Clean A p)
    (hq : Clean A q) (ne : a.1≠c.1) (px : p.1=a.1) (qx : q.1=c.1)
    (hr : r ∈ A) (ar : a.1≠r.1) (cr : c.1≠r.1) (col : area p q r=0) :
    (edges A A A).card+18 ≤ (edges (extend A p q) (extend A p q) (extend A p q)).card := by
  let L := extend A p q
  have l := sub A p q
  have lp : p ∈ L := mem_insert_self ..
  have lq : q ∈ L := mem_insert_of_mem (mem_insert_self ..)
  have pq : p≠q := fun h => ne (px.symm.trans ((congrArg Prod.fst h).trans qx))
  have af (x) (hx : x ∈ A) : x≠p := fun h => hp.fresh (h ▸ hx)
  have bf (x) (hx : x ∈ A) : x≠q := fun h => hq.fresh (h ▸ hx)
  have d₁ := ordinary ha.ordinary hp.fresh
  have d₂ : Disjoint (edges A A A ∪ fan a b p) (fan c d q) :=
    disjoint_union_left.mpr ⟨ordinary hc.ordinary hq.fresh,apart ha hc ne px qx⟩
  have e₁ : Disjoint (edges A A A) (fan p q r) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    simp only [edge,fan,mem_offDiag,mem_insert,mem_singleton] at hx hy
    have := hp.fresh
    have := hq.fresh
    grind
  have e₂ := cross (p:=p) ha hq ar
  have e₃ : Disjoint (fan c d q) (fan p q r) := by
    rw [show fan p q r=fan q p r by unfold fan; rw [insert_comm]]
    exact cross hc hp cr
  have d₃ := disjoint_union_left.mpr (And.intro (disjoint_union_left.mpr ⟨e₁,e₂⟩) e₃)
  have incl : edges A A A ∪ fan a b p ∪ fan c d q ∪ fan p q r ⊆ edges L L L := by
    apply union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · intro t h
      obtain ⟨x,y,z⟩ := edge.mp h
      exact edge.mpr ⟨l x,l y,rich_grow z l⟩
    · exact fan_edges (l ha.first) (l ha.second) lp ha.ne (af _ ha.first) (af _ ha.second)
        (by simp [area,px,ha.eq])
    · exact fan_edges (l hc.first) (l hc.second) lq hc.ne (bf _ hc.first) (bf _ hc.second)
        (by simp [area,qx,hc.eq])
    · exact fan_edges lp lq (l hr) pq (af _ hr).symm (bf _ hr).symm col
  have total := card_le_card incl
  rw [card_union_of_disjoint d₃,card_union_of_disjoint d₂,card_union_of_disjoint d₁,
    fan_card ha.ne (af _ ha.first) (af _ ha.second),
    fan_card hc.ne (bf _ hc.first) (bf _ hc.second),
    fan_card pq (af _ hr).symm (bf _ hr).symm] at total
  exact total.trans_eq rfl

end Extension
end OrchardFour
end
