import NormalizedChords

/-!
# Counting the exceptional mixed labels

A label consists of the opposite parameter u and the two
coefficients a,b of its marked line aU + bV + W = 0.
-/

open Polynomial
open scoped Classical
noncomputable section
namespace GreenMixing.Cycles

variable {m : ℕ} {a b g u x y z a' b' : ℂ}

structure Coeff (u x y z a b : ℂ) : Prop where
  left : a=(x*y+x*z+y*z)*u^2
  right : b= -(x+y+z)*u

namespace Coeff
variable (q : Coeff u x y z a b)
include q

lemma rot : Coeff u y z x a b := ⟨by linear_combination q.left,by linear_combination q.right⟩
lemma swap : Coeff u y x z a b := ⟨by linear_combination q.left,by linear_combination q.right⟩
lemma unique (r : Coeff u x y z a' b') : a=a' ∧ b=b' :=
  ⟨q.left.trans r.left.symm,q.right.trans r.right.symm⟩

end Coeff

def Label (m : ℕ) (g u a b : ℂ) :=
  ∃ x y : ℂ, Mixed m g a b u x y ∧ a*b≠g

def PairOfCommon (u a b : ℂ) :=
  ∃ x y z : ℂ, Coeff u x y z a b ∧ (x*u)^3=1 ∧ (y*u)^3=1 ∧ x≠y

def Special (m : ℕ) (g u a b : ℂ) :=
  ∃ x y z : ℂ, Ray m g u x y z ∧ Coeff u x y z a b ∧ Prescribed g u x y z

def Pent (g u a b : ℂ) :=
  ∃ x y z : ℂ, Exceptional g u x y z ∧ Coeff u x y z a b

namespace Label
variable (q : Label m g u a b)
include q

lemma coeff : ∃ x y z : ℂ, Even m ∧ Ray m g u x y z ∧ Coeff u x y z a b := by
  obtain ⟨x,y,p,h⟩ := q
  obtain ⟨z,_,e,v⟩ := p.toRay h
  obtain ⟨t,_,e',la,lb⟩ := p.third_root
  have ze : z=t := mul_left_cancel₀ (mul_ne_zero
    (nz v.npos p.hx) (nz v.npos p.hy)) (e.trans e'.symm)
  subst t
  have n := v.ux
  refine ⟨_,_,_,p.ev,v,⟨?_,?_⟩⟩
  · rw [la]; field_simp
  · rw [lb]; field_simp

lemma at_six (six : g^3= -1) : Pent g u a b := by
  obtain ⟨x,y,z,ev,r,k⟩ := q.coeff
  rcases r.six ev six with l|l|l
  · exact ⟨_,_,_,l,k⟩
  · exact ⟨_,_,_,l,k.rot⟩
  · exact ⟨_,_,_,l,k.rot.rot⟩

omit q in
lemma ordinary (r : Ray m g u x y z) (k : Coeff u x y z a b)
    (e : g^15≠ -1) (w : ¬PairOfCommon u a b)
    (h : Simple g u x y z ∨ Exceptional g u x y z) : Special m g u a b := by
  rcases h with (⟨l,t,d,_⟩|p|p)|p
  · exact (w ⟨_,_,_,k,l,t,d⟩).elim
  · exact ⟨_,_,_,r,k,p⟩
  · exact ⟨_,_,_,⟨r.pos,r.hg,r.top,r.hu,r.hy,r.hx,r.hz,r.off,
      by linear_combination r.prod,by linear_combination r.eq,r.ny,r.nx,r.nz,
      by rw [add_comm]; exact r.oy,by rw [add_comm]; exact r.ox,
      by rw [add_comm]; exact r.oz⟩,k.swap,p⟩
  · exact (e p.coefficient).elim

lemma other (e : g^15≠ -1) (w : ¬PairOfCommon u a b) : Special m g u a b := by
  obtain ⟨x,y,z,_,r,k⟩ := q.coeff
  rcases r.classify with h|h|h
  · exact ordinary r k e w h
  · exact ordinary r.rot k.rot e w h
  · exact ordinary r.rot.rot k.rot.rot e w h

end Label

lemma Pent.injective (six : g^3= -1) (q : Pent g u a b) (p : Pent g u a' b') :
    a=a' ∧ b=b' := by
  obtain ⟨x,y,z,h,k⟩ := q
  obtain ⟨x',y',z',h',k'⟩ := p
  obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h.fixed six x' y' z' h'
  · exact k.unique k'
  · exact k.swap.unique k'

lemma Special.common_cube {v : ℂ} (ev : Even m) (q : Special m g u a b)
    (p : Special m g v a' b') :
    u^3=v^3 ∧ (u=v → a=a' ∧ b=b') := by
  obtain ⟨x,y,z,r,k,l⟩ := q
  obtain ⟨x',y',z',r',k',l'⟩ := p
  obtain ⟨rfl,rfl,rfl,e⟩ := l.fixed ev r.top r.hu _ _ _ _ r'.hu l'
  exact ⟨e,by rintro rfl; exact k.unique k'⟩

abbrev Records := Finset (ℂ × ℂ × ℂ)

theorem twelve (S : Records) (six : g^3= -1)
    (h : ∀ i ∈ S, Label m g i.1 i.2.1 i.2.2) : S.card ≤ 12 := by
  have inj : Set.InjOn Prod.fst (S : Set (ℂ × ℂ × ℂ)) := by
    rintro ⟨u,a,b⟩ hi ⟨v,a',b'⟩ hj e
    change u=v at e
    subst v
    obtain ⟨e,f⟩ := Pent.injective six (Label.at_six (h (u,a,b) hi) six)
      (Label.at_six (h (u,a',b') hj) six)
    exact Prod.ext rfl (Prod.ext e f)
  let f : ℂ[X] := X^12-X^9+X^6-X^3+1
  have d : f.natDegree=12 := by unfold f; compute_degree!
  have ne : f≠0 := by intro hl; rw [hl,natDegree_zero] at d; contradiction
  rw [← Finset.card_image_of_injOn inj,← d]
  apply card_le_degree_of_subset_roots
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hu)
  obtain ⟨x,y,z,k,_⟩ := Label.at_six (h i hi) six
  obtain ⟨e,n,_⟩ := k.orders
  rw [mem_roots ne,IsRoot.def]
  simp only [f,eval_add,eval_sub,eval_pow,eval_X,eval_one]
  apply mul_left_cancel₀ (show i.1^3+1≠0 from mt add_eq_zero_iff_eq_neg.mp n)
  linear_combination e

theorem three_labels (S : Records) (e : g^15 ≠ -1)
    (h : ∀ i ∈ S, Label m g i.1 i.2.1 i.2.2 ∧ ¬PairOfCommon i.1 i.2.1 i.2.2) :
    S.card ≤ 3 := by
  rcases S.eq_empty_or_nonempty with z|⟨j,hj⟩
  · simp [z]
  have sp (i) (hi : i ∈ S) := (h i hi).1.other e (h i hi).2
  have ev : Even m := by obtain ⟨_,_,p,_⟩ := (h _ hj).1; exact p.ev
  have inj : Set.InjOn Prod.fst (S : Set (ℂ × ℂ × ℂ)) := by
    intro i hi k hk q
    obtain ⟨u,v⟩ := (Special.common_cube ev (sp _ hi) (sp _ hk)).2 q
    exact Prod.ext q (Prod.ext u v)
  rw [← Finset.card_image_of_injOn inj]
  refine le_trans (card_le_degree_of_subset_roots
    (p:= (X:ℂ[X])^3-C (j.1^3)) ?_) (by compute_degree!)
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hu)
  exact (mem_nthRoots (by decide : 0<3)).mpr (Special.common_cube ev (sp i hi) (sp j hj)).1

end GreenMixing.Cycles
end
