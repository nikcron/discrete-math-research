import RadialCount

/-! # One private polynomial per center in Green's inverse orchard problem

Given any selected family T of ordered collinear triples (x,y,z) of
distinct marks, write y=x+t(z-x). Assume that for each x some nonzero
polynomial in the three coordinates (z,t) vanishes on all its records.
Only a uniform degree bound is needed. The coefficients can depend
arbitrarily on x.

At fixed line cap and degree bound, positive density of T forces a
single irreducible cubic containing all three points of a positive
proportion of the records. See GreenPrivate.private_capture. The proof
uses the partition and radial count in the preceding files. It does
not assume any extra equation for y or z.
-/

/- # A polynomial in the endpoint and radial parameter for each first mark -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenDivide GreenForms
variable {A B W : Finset P} {k C H J K d m n : ℕ} {a : P} {L : Latin}
    {T U : Finset Triple} {D : Plan A m}

/-- The nonzero polynomial can be chosen independently at each first mark.
In coordinates (x,y,z) we write y=x+t(z-x) and use (z,t) as variables. -/
def equations (T : Finset Triple) (d : ℕ) :=
  ∀ a : P, ∃ p : Form, p ≠ 0 ∧ bounded p d ∧ ∀ r ∈ T, r.1=a →
    ∃ t : ℝ, project a (r.2.2,t)=r.2.1 ∧ applyAt p (r.2.2,t)=0

lemma equations.sub (h : equations T d) (s : U ⊆ T) : equations U d := by
  intro a
  obtain ⟨p,n,b,u⟩ := h a
  exact ⟨p,n,b,fun r h => u _ (s h)⟩

lemma tips_row (o : Planar A k L) (sub : T ⊆ L.T)
    (u : ∀ r ∈ T, r.1=a) {t : Triple → ℝ}
    (v : ∀ r ∈ T, project a (r.2.2,t r)=r.2.1) :
    Row A a (T.image fun r => (r.2.2,t r)) := by
  constructor
  · intro x hx y hy e
    obtain ⟨r,h,rfl⟩ := mem_image.mp hx
    obtain ⟨w,z,rfl⟩ := mem_image.mp hy
    exact congrArg (fun r : Triple => (r.2.2,t r))
      (xz_inj sub h z ((u r h).trans (u w z).symm) e)
  · intro x hx y hy e
    obtain ⟨r,h,rfl⟩ := mem_image.mp hx
    obtain ⟨w,z,rfl⟩ := mem_image.mp hy
    rw [v r h,v w z] at e
    have q := (u r h).trans (u w z).symm
    have m : (r.1,r.2.1,r.2.2) ∈ L.T := sub h
    rw [q,e] at m
    have g : r=w := Prod.ext q (Prod.ext e (L.xy _ _ _ _ m (sub z)))
    rw [g]
  intro x hx
  obtain ⟨r,h,rfl⟩ := mem_image.mp hx
  obtain ⟨_,y,z,ne,_⟩ := triples.of_table o sub r h
  rw [v r h]
  refine ⟨z,y,?_⟩
  intro e
  apply ne
  have b := v r h
  change t r=0 at e
  simpa only [u r h,project,e,zero_smul,zero_add] using b

end GreenPrivate
end

/- # Count the keys of a Latin table one row at a time -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenDivide GreenForms
variable {A B W : Finset P} {k C H J K d m n : ℕ} {a : P} {L : Latin}
    {T U : Finset Triple} {D : Plan A m}

lemma one_row (D : Plan A m) (mp : 0 < m) (s : Sparse A (9*d) m)
    (o : Planar A k L) (q : equations L.T d) (a : P) :
    (part (L.T.image (key D.number D.number)) Prod.fst a).card ≤
      traceCost d k*(A.card/m+1) := by
  let T := part L.T Prod.fst a
  obtain ⟨p,n,b,u⟩ := q a
  have f (r) (h : r ∈ T) := u r (mem_filter.mp h).1 (mem_filter.mp h).2
  choose! t v z using f
  let g (r : Triple) := (r.2.2,t r)
  have w := tips_row o (show T ⊆ L.T from filter_subset ..) (fun _ h => (mem_filter.mp h).2) v
  have eq (e) (h : e ∈ T.image g) : applyAt p e=0 := by
    obtain ⟨r,l,rfl⟩ := mem_image.mp h
    exact z r l
  have c := row_bound D (capped_of_green o.cap) mp s w n b eq
  apply le_trans _ c
  apply card_le_card_of_injOn (fun x => (x.2.2,x.2.1))
  · intro x hx
    obtain ⟨l,e⟩ := mem_filter.mp hx
    obtain ⟨r,h,rfl⟩ := mem_image.mp l
    have j : r ∈ T := mem_filter.mpr ⟨h,e⟩
    refine mem_image.mpr ⟨_,mem_image_of_mem g j,?_⟩
    simp only [GreenForms.key,key,g,v r j]
  intro x hx y hy e
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)

def keyCost (d k : ℕ) := 290000 + 2*traceCost d k

theorem efficient_of_equations (mp : 0 < m) (mn : m ≤ A.card)
    (s : Sparse A (9*d) m) (o : Planar A k L) (q : equations L.T d) :
    efficient A L.T m (keyCost d k) := by
  obtain ⟨D⟩ := make_plan A mp
  refine ⟨D.number,D.number,(D.range_mul mp mn).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),D.fiber mp,D.fiber mp,?_⟩
  have b : (L.T.image (key D.number D.number)).card ≤ A.card*(traceCost d k*(A.card/m+1)) := by
    apply part_le (f:=Prod.fst) _ (fun x _ => one_row D mp s o q x)
    intro x h
    obtain ⟨r,l,rfl⟩ := mem_image.mp h
    exact (valid_all o l).1
  apply (Nat.mul_le_mul_right _ b).trans
  unfold keyCost
  have t : (A.card/m+1)*m ≤ 2*A.card := by
    linarith only [Nat.div_mul_le_self A.card m,mn]
  linarith only [Nat.mul_le_mul_left (A.card*traceCost d k) t,Nat.zero_le (A.card^2)]

end GreenPrivate
end

/- # A dense core with private equations contains many complete cubic triples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenDivide GreenForms
variable {A B W : Finset P} {k C H J K d m n : ℕ} {a : P} {L : Latin}
    {T U : Finset Triple} {D : Plan A m}

lemma nonsparse (a : core A L.T C) (mp : 0 < m) (s : ¬Sparse A d m) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      A.card^2 ≤ (m*C)*(incident L.T (GreenRect.zerosIn A F)).card := by
  unfold Sparse at s
  push Not at s
  obtain ⟨F,n,f,z⟩ := s
  have g : A.card < (GreenRect.zerosIn A F).card*m :=
    (Nat.div_lt_iff_lt_mul mp).mp (by omega)
  have v := a _ (show GreenRect.zerosIn A F ⊆ A from filter_subset ..)
  exact ⟨F,n,f,by linarith only [Nat.mul_le_mul_left A.card g.le,Nat.mul_le_mul_left m v]⟩

theorem private_core (k C d : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Planar A k L → A.card^2 ≤ C*L.T.card → core A L.T C →
      equations L.T d → richCopy L.T A.card K := by
  obtain ⟨b,h⟩ := core_capture k C (keyCost d k) hk hc (by unfold keyCost;omega)
  let m := b+1
  have mp : 0 < m := Nat.succ_pos _
  obtain ⟨K,N,kp,q⟩ := h m (Nat.le_succ _)
  obtain ⟨H,M,hp,r⟩ := factor_capture k (m*C) (9*d) hk (by positivity)
  refine ⟨K+H,N+M+m,by positivity,?_⟩
  intro A L big o den a u
  by_cases s : Sparse A (9*d) m
  · have e := efficient_of_equations mp (by omega) s o u
    exact GreenLabels.rich_mono Subset.rfl (Nat.le_add_right ..)
      (q (by omega) o a Subset.rfl den e)
  obtain ⟨F,n,f,z⟩ := nonsparse a mp s
  obtain ⟨G,ir,_,v⟩ := r (by omega) o Subset.rfl n f z
  exact ⟨G,ir,v.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩

end GreenPrivate
end

/- # One private radial equation forces one common irreducible cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPrivate

open GreenBlocks GreenFreeze GreenRect GreenRecords
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenChanges GreenDivide GreenForms
variable {A B W : Finset P} {k C H J K d m n : ℕ} {a : P} {L : Latin}
    {T U : Finset Triple} {D : Plan A m}

/-- On a positive proportion of ordered collinear triples, assume just
one extra bounded-degree equation for each first mark. The equations
need have no dependence on one another. One irreducible cubic captures
a positive proportion of complete triples of the given family. -/
theorem private_capture (k C d : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Triple},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      equations T d → richCopy T A.card K := by
  let D := 2*(C*extraction k)
  have p : 0 < D := by unfold D;have := extraction_pos hk;positivity
  obtain ⟨K,N,kp,q⟩ := private_core k D d hk p
  refine ⟨D^2*K,D*N,by positivity,?_⟩
  intro A T n cap t den e
  obtain ⟨L,o,sub,sz⟩ := t.extract cap
  have a : A.card^2 ≤ C*extraction k*L.T.card := by
    rw [mul_assoc]
    exact den.trans (Nat.mul_le_mul_left _ sz)
  obtain ⟨W,ws,b,c⟩ := find_core o a
  have w : A.card ≤ D*W.card := spread_core o ws b
  have z : N ≤ W.card := Nat.le_of_mul_le_mul_left (n.trans w) p
  have incl : (trimTable L W).T ⊆ T := (filter_subset ..).trans sub
  have g : W.card^2 ≤ D*(trimTable L W).T.card :=
    (Nat.pow_le_pow_left (card_le_card ws) _).trans b
  exact rich_enlarge (q z (trim_planar o ws) g c (e.sub incl)) incl w


end GreenPrivate
end
