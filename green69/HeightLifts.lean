import HeightMinors

/-! # From homogeneous minors to actual triple counts

Any three distinct collinear marks give a primitive linear relation
among the three lifts. Each coefficient divides the content of the
other two lifts. Project all lifts to the real plane by one linear map
chosen to preserve distinctness and the line cap. Count projected
solutions by Cauchy–Schwarz and additive energy. The remaining records
use a line through one of the pairs with a large content.

The main result positive_triples needs only the existence of
nonnegative representatives. Each mark may use its own denominator.
-/

/- # Choosing a linear projection of the lifts without accidental collinearities -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}

lemma avoid_linear {I : Type} (V : Finset I) (a b : I → ℝ) :
    ∃ t : ℝ, ∀ i ∈ V, a i+t*b i=0 → a i=0 ∧ b i=0 := by
  obtain ⟨t,h⟩ := Infinite.exists_notMem_finset (V.image fun i => -a i/b i)
  refine ⟨t,?_⟩
  intro i hi e
  by_cases z : b i=0
  · rw [z,mul_zero,add_zero] at e
    exact ⟨e,z⟩
  exact (h (mem_image.mpr ⟨i,hi,(div_eq_iff z).mpr (by linarith only [e])⟩)).elim

lemma avoid_plane {I : Type} (V : Finset I) (a b c : I → ℝ) :
    ∃ v : P, ∀ i ∈ V, a i+v.1*b i+v.2*c i=0 → a i=0 ∧ b i=0 ∧ c i=0 := by
  obtain ⟨s,h⟩ := avoid_linear V a b
  obtain ⟨t,g⟩ := avoid_linear V (fun i => a i+s*b i) c
  refine ⟨(s,t),?_⟩
  intro i hi e
  obtain ⟨u,w⟩ := g _ hi e
  exact ⟨(h _ hi u).1,(h _ hi u).2,w⟩

def shadow (v : P) (a : Ray) : P := ((a.x:ℝ)+v.1*a.z,(a.y:ℝ)+v.2*a.z)
def orient (x y z : P) := OrchardRoots.Motion.wedge (x-z) (y-z)

def minor (i j : Ray → ℕ) (a b c : Ray) : ℝ :=
  ((i a:ℝ)-i c)*((j b:ℝ)-j c)-((j a:ℝ)-j c)*((i b:ℝ)-i c)

lemma orient_eq (v : P) (a b c : Ray) :
    orient (shadow v a) (shadow v b) (shadow v c) =
      minor Ray.x Ray.y a b c + v.1 * minor Ray.z Ray.y a b c +
        v.2 * minor Ray.x Ray.z a b c := by
  simp only [orient,shadow,minor,OrchardRoots.Motion.wedge,Prod.fst_sub,Prod.snd_sub]
  ring

def base : Ray := ⟨0,0,0⟩

def generic (S : Finset Ray) (v : P) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ insert base S,
  orient (shadow v a) (shadow v b) (shadow v c) = 0 →
    minor Ray.x Ray.y a b c=0 ∧ minor Ray.z Ray.y a b c=0 ∧ minor Ray.x Ray.z a b c=0

lemma choose_generic (S : Finset Ray) : ∃ v, generic S v := by
  obtain ⟨v,h⟩ := avoid_plane (S ×ˢ (S ×ˢ insert base S))
    (fun p => minor Ray.x Ray.y p.1 p.2.1 p.2.2)
    (fun p => minor Ray.z Ray.y p.1 p.2.1 p.2.2)
    (fun p => minor Ray.x Ray.z p.1 p.2.1 p.2.2)
  refine ⟨v,?_⟩
  intro a ha b hb c hc e
  rw [orient_eq] at e
  exact h (a,b,c) (mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩) e

end GreenHeight
end

/- # A generic projection respects the line cap -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}

lemma orient_zero {x y : P} : orient x x y=0 := self_wedge _

lemma generic.inj (h : generic S v) (s : Chart S H k) : Set.InjOn (shadow v) (↑S) := by
  intro a ha b hb e
  have t := h a ha b hb base (mem_insert_self ..) (by rw [e];exact orient_zero)
  have x := s.pos _ ha
  have y := s.pos _ hb
  apply s.inj ha hb
  simp only [minor,base,Nat.cast_zero,sub_zero] at t
  apply Prod.ext
  · apply (div_eq_div_iff (by positivity : (a.z:ℝ) ≠ 0) (by positivity : (b.z:ℝ) ≠ 0)).mpr
    linarith only [t.2.2]
  apply (div_eq_div_iff (by positivity : (a.z:ℝ) ≠ 0) (by positivity : (b.z:ℝ) ≠ 0)).mpr
  linarith only [t.2.1]

def volume (a b c : Ray) : ℝ :=
  (c.z:ℝ)*minor Ray.x Ray.y a b c - c.x*minor Ray.z Ray.y a b c -
    c.y*minor Ray.x Ray.z a b c

lemma volume_chart (ha : 0 < a.z) (hb : 0 < b.z) (hc : 0 < c.z) :
    volume a b c = (a.z:ℝ)*b.z*c.z*orient (readPt a) (readPt b) (readPt c) := by
  simp only [volume,minor,orient,readPt,OrchardRoots.Motion.wedge,Prod.fst_sub,Prod.snd_sub]
  field_simp
  ring

lemma generic.reflect (h : generic S v) (s : Chart S H k)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (e : orient (shadow v a) (shadow v b) (shadow v c)=0) :
    orient (readPt a) (readPt b) (readPt c)=0 := by
  obtain ⟨i,j,l⟩ := h a ha b hb c (mem_insert_of_mem hc) e
  have t := volume_chart (s.pos _ ha) (s.pos _ hb) (s.pos _ hc)
  simp only [volume,i,j,l,mul_zero,sub_zero] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (by
    have := s.pos _ ha
    have := s.pos _ hb
    have := s.pos _ hc
    positivity)

lemma orient_collinear {A : Finset P} (col : Collinear ℝ (A : Set P))
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : orient x y z=0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at col
  obtain ⟨p,v,h⟩ := col
  obtain ⟨f,xf⟩ := h _ hx
  obtain ⟨g,yg⟩ := h _ hy
  obtain ⟨l,zl⟩ := h _ hz
  rw [xf,yg,zl]
  simp only [orient,OrchardRoots.Motion.wedge,vadd_eq_add,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma generic.cap (h : generic S v) (s : Chart S H k) (hk : 1 ≤ k) :
    Green69.AtMostOnLine k (S.image (shadow v)) := by
  intro V sub col
  let L := S.filter fun a => shadow v a ∈ V
  have l : L ⊆ S := filter_subset ..
  have b : V.card ≤ (L.image readPt).card := by
    rw [card_image_of_injOn (s.inj.mono (show (↑L : Set Ray) ⊆ ↑S from l))]
    apply le_trans _ (card_image_le (s:=L) (f:=shadow v))
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hx⟩,rfl⟩
  apply b.trans
  by_cases sm : (L.image readPt).card ≤ 1
  · exact sm.trans hk
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge sm)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  apply capped_of_green s.cap _ (image_mono _ l) (readPt a) (readPt b - readPt a)
  intro z hz
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  apply det_line ne
  exact h.reflect s (l ha) (l hb) (l hc) (orient_collinear col (mem_filter.mp ha).2
    (mem_filter.mp hb).2 (mem_filter.mp hc).2)

end GreenHeight
end

/- # Primitive linear relations among integral representatives -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}
variable {i j' l : ℤ} {F G : Ray → ℕ}

def cop (i j l : ℤ) := ∃ u v w : ℤ, u*i+v*j+w*l=1

lemma normalize (i j l : ℤ) (nz : l ≠ 0) : ∃ t i' j' l' : ℤ,
    t ≠ 0 ∧ i=t*i' ∧ j=t*j' ∧ l=t*l' ∧ cop i' j' l' := by
  let g := (i.gcd j:ℤ)
  let t := (g.gcd l:ℤ)
  have gs : g=i*Int.gcdA i j+j*Int.gcdB i j := Int.gcd_eq_gcd_ab ..
  have ts : t=g*Int.gcdA g l+l*Int.gcdB g l := Int.gcd_eq_gcd_ab ..
  have td : t ∣ g := Int.gcd_dvd_left ..
  obtain ⟨i',hi⟩ := td.trans (Int.gcd_dvd_left i j)
  obtain ⟨j',hj⟩ := td.trans (Int.gcd_dvd_right i j)
  obtain ⟨l',hl⟩ := (show t ∣ l from Int.gcd_dvd_right g l)
  have pos : t ≠ 0 := by intro e;rw [e,zero_mul] at hl;exact nz hl
  refine ⟨t,i',j',l',pos,hi,hj,hl,Int.gcdA i j*Int.gcdA g l,
    Int.gcdB i j*Int.gcdA g l,Int.gcdB g l,?_⟩
  apply mul_left_cancel₀ pos
  rw [mul_one]
  linear_combination Int.gcdA i j*Int.gcdA g l*(-hi) + Int.gcdB i j*Int.gcdA g l*(-hj) +
    Int.gcdB g l*(-hl) + Int.gcdA g l*(-gs) + (-ts)

def vanishes (i j l : ℤ) (a b c : Ray) (F : Ray → ℕ) :=
  i*F a + j*F b + l*F c = 0

def relation (i j l : ℤ) (a b c : Ray) :=
  vanishes i j l a b c Ray.x ∧ vanishes i j l a b c Ray.y ∧ vanishes i j l a b c Ray.z

lemma vanishes.cancel {t : ℤ} (nt : t ≠ 0)
    (h : vanishes (t*i) (t*j') (t*l) a b c F) : vanishes i j' l a b c F := by
  unfold vanishes at *
  apply (mul_eq_zero.mp (show t*(i*F a+j'*F b+l*F c)=0 from by
    linear_combination h)).resolve_left nt

lemma relation.normalize (h : relation i j' l a b c) (nz : l ≠ 0) :
    ∃ i j l : ℤ, l ≠ 0 ∧ cop i j l ∧ relation i j l a b c := by
  obtain ⟨t,p,q,r,nt,hi,hj,hl,f⟩ := GreenHeight.normalize i j' l nz
  rw [hi,hj,hl] at h
  refine ⟨p,q,r,fun e => nz (by rw [hl,e,mul_zero]),f,?_⟩
  exact ⟨h.1.cancel nt,h.2.1.cancel nt,h.2.2.cancel nt⟩

end GreenHeight
end

/- # The signed two-row minors give a nonzero relation -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}
variable {i j' l : ℤ} {F G : Ray → ℕ}

def axis (F : Ray → ℕ) (a b : Ray) := wedge (F a) a.z (F b) b.z

lemma coordinates (pa : 0 < a.z) (pb : 0 < b.z) (h : readPt a ≠ readPt b) :
    axis Ray.x a b ≠ 0 ∨ axis Ray.y a b ≠ 0 := by
  by_contra! e
  exact h (Prod.ext (wedge_ratio pa pb e.1) (wedge_ratio pa pb e.2))

lemma axis_self (a b c : Ray) (F : Ray → ℕ) :
    vanishes (axis F b c) (axis F c a) (axis F a b) a b c F := by
  unfold vanishes axis wedge
  ring

lemma axis_z (a b c : Ray) (F : Ray → ℕ) :
    vanishes (axis F b c) (axis F c a) (axis F a b) a b c Ray.z := by
  unfold vanishes axis wedge
  ring

lemma axis_x (h : volume a b c=0) :
    relation (axis Ray.x b c) (axis Ray.x c a) (axis Ray.x a b) a b c := by
  refine ⟨axis_self ..,?_,axis_z ..⟩
  unfold vanishes
  apply Int.cast_injective (α:=ℝ)
  unfold axis wedge
  push_cast
  unfold volume minor at h
  linear_combination -h

lemma axis_y (h : volume a b c=0) :
    relation (axis Ray.y b c) (axis Ray.y c a) (axis Ray.y a b) a b c := by
  refine ⟨?_,axis_self ..,axis_z ..⟩
  unfold vanishes
  apply Int.cast_injective (α:=ℝ)
  unfold axis wedge
  push_cast
  unfold volume minor at h
  linear_combination h

lemma axis_zero (hz : z ∈ line[ℝ,x,y]) : orient x y z=0 := by
  have col : Collinear ℝ (↑({x,y,z} : Finset P) : Set P) := by
    apply Roles.col_sub (x:=x) (y:=y)
    intro w hw
    simp only [mem_coe,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact left_mem_affineSpan_pair ..
    · exact right_mem_affineSpan_pair ..
    exact hz
  exact orient_collinear col (by simp) (by simp) (by simp)

lemma has_relation (pa : 0 < a.z) (pb : 0 < b.z) (pc : 0 < c.z)
    (ne : readPt a ≠ readPt b) (col : readPt c ∈ line[ℝ,readPt a,readPt b]) :
    ∃ i j l : ℤ, l ≠ 0 ∧ cop i j l ∧ relation i j l a b c := by
  have f : volume a b c=0 := by rw [volume_chart pa pb pc,axis_zero col,mul_zero]
  rcases coordinates pa pb ne with h|h
  · exact (axis_x f).normalize h
  exact (axis_y f).normalize h

end GreenHeight
end

/- # Bounding the primitive coefficients by pair contents -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}
variable {i j' l : ℤ} {F G : Ray → ℕ}

lemma cop.next (h : cop i j' l) : cop j' l i := by
  obtain ⟨p,q,r,e⟩ := h
  exact ⟨q,r,p,by rw [add_assoc] at e;rw [add_comm _ (p*i),e]⟩

lemma vanishes.next (h : vanishes i j' l a b c F) : vanishes j' l i b c a F := by
  unfold vanishes at *
  rwa [add_assoc,add_comm] at h

lemma relation.next (h : relation i j' l a b c) : relation j' l i b c a :=
  ⟨h.1.next,h.2.1.next,h.2.2.next⟩

lemma divides_wedge (h : cop i j' l)
    (f : vanishes i j' l a b c F) (g : vanishes i j' l a b c G) :
    i ∣ wedge (F b) (G b) (F c) (G c) := by
  obtain ⟨p,q,r,z⟩ := h
  let m := wedge (F b) (G b) (F c) (G c)
  have e : j'*m = -i*wedge (F a) (G a) (F c) (G c) := by
    unfold m wedge
    unfold vanishes at f g
    linear_combination G c * f - F c * g
  have v : l*m = i*wedge (F a) (G a) (F b) (G b) := by
    unfold m wedge
    unfold vanishes at f g
    linear_combination F b * g - G b * f
  refine ⟨p*m-q*wedge (F a) (G a) (F c) (G c)+r*wedge (F a) (G a) (F b) (G b),?_⟩
  change m = _
  linear_combination -m*z + q*e + r*v

lemma cop.divides (h : cop i j' l) (v : relation i j' l a b c) :
    i.natAbs ∣ content b c := by
  rw [content,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
  exact ⟨Int.natAbs_dvd_natAbs.mpr (divides_wedge h v.1 v.2.1),
    Int.natAbs_dvd_natAbs.mpr (divides_wedge h v.1 v.2.2),
    Int.natAbs_dvd_natAbs.mpr (divides_wedge h v.2.1 v.2.2)⟩

lemma cop.size (s : Chart S H k) (hb : b ∈ S) (hc : c ∈ S) (ne : b ≠ c)
    (h : cop i j' l) (v : relation i j' l a b c) (q : content b c ≤ Q) :
    i ≠ 0 ∧ i.natAbs ≤ Q := by
  have d := h.divides v
  have nz := s.content_ne hb hc ne
  exact ⟨fun e => nz (by simpa [e] using d), (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d).trans q⟩

end GreenHeight
end

/- # Counting solutions to a fixed linear equation by their common last entry -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenRatios (copies diff energy energy_slope power_two)
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}
variable {i j' l : ℝ} {p q : P × P}

def solutions (A : Finset P) (i j l : ℝ) (z : P) :=
  (A ×ˢ A).filter fun p => i • p.1 + j • p.2 + l • z=0

lemma determines (nz : l ≠ 0) (a : p ∈ solutions A i j' l x) (b : p ∈ solutions A i j' l y) :
    x=y := by
  apply smul_right_injective P nz
  exact add_left_cancel ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)

lemma fixes_diff (nj : j' ≠ 0) (a : p ∈ solutions A i j' l z) (b : q ∈ solutions A i j' l z) :
    (p.2,q.2) ∈ copies A ((-i/j') • diff (p.1,q.1)) := by
  obtain ⟨u,e⟩ := mem_filter.mp a
  obtain ⟨v,f⟩ := mem_filter.mp b
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp u).2,(mem_product.mp v).2⟩,?_⟩
  apply smul_right_injective P nj
  change j' • (p.2-q.2)=j' • ((-i/j') • (p.1-q.1))
  rw [smul_smul,mul_div_cancel₀ _ nj,neg_smul,smul_sub,smul_sub]
  have h := add_right_cancel (e.trans f.symm)
  calc
    _ = (i • p.1 + j' • p.2) - (i • q.1 + j' • q.2) - (i • p.1-i • q.1) := by abel
    _ = _ := by rw [h];abel

def forks (A : Finset P) (i j l : ℝ) :=
  bundle A (fun z => solutions A i j l z ×ˢ solutions A i j l z)

lemma fork_bound (A : Finset P) (ni : i ≠ 0) (nj : j' ≠ 0) (nl : l ≠ 0) :
    (forks A i j' l).card ≤ energy A := by
  apply le_trans _ (energy_slope A (div_ne_zero (neg_ne_zero.mpr ni) nj))
  rw [← bundle_size]
  let f (z : P × (P × P) × (P × P)) := ((z.2.1.1,z.2.2.1),(z.2.1.2,z.2.2.2))
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨u,v⟩ := mem_product.mp (mem_bundle.mp hz).2
    exact mem_bundle.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp u).1).1,
      (mem_product.mp (mem_filter.mp v).1).1⟩,fixes_diff nj u v⟩
  intro z hz w hw h
  have eq : z.2=w.2 := by
    simp only [f,Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)
  have fz := (mem_product.mp (mem_bundle.mp hz).2).1
  have fw := (mem_product.mp (mem_bundle.mp hw).2).1
  rw [eq] at fz
  exact Prod.ext (determines nl fz fw) eq

lemma solution_bound (A : Finset P) (ni : i ≠ 0) (nj : j' ≠ 0) (nl : l ≠ 0) :
    (∑ z ∈ A, (solutions A i j' l z).card)^2 ≤ A.card*energy A := by
  have m := fork_bound A ni nj nl
  simp only [forks,bundle_size,card_product,← sq] at m
  exact (power_two A _).trans (Nat.mul_le_mul_left _ m)

end GreenHeight
end

/- # Transferring the coefficient counts from the projected set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}
variable {i j' l : ℤ} {q : ℤ × ℤ × ℤ} {t : Triple}

lemma relation.shadow_zero (h : relation i j' l a b c) (v : P) :
    (i:ℝ) • shadow v a + (j':ℝ) • shadow v b + (l:ℝ) • shadow v c=0 := by
  obtain ⟨x,y,z⟩ := h
  unfold vanishes at x y z
  have f := congrArg (fun u : ℤ => (u:ℝ)) x
  have g := congrArg (fun u : ℤ => (u:ℝ)) y
  have p := congrArg (fun u : ℤ => (u:ℝ)) z
  push_cast at f g p
  ext <;> simp only [shadow,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_zero,Prod.snd_zero,smul_eq_mul]
  · linear_combination f + v.1*p
  linear_combination g + v.2*p

def recover (S : Finset Ray) (v x : P) :=
  if h : ∃ a ∈ S, shadow v a=x then readPt h.choose else (0:P)

lemma generic.recovers (h : generic S v) (s : Chart S H k) (ha : a ∈ S) :
    recover S v (shadow v a)=readPt a := by
  have e : ∃ b ∈ S, shadow v b=shadow v a := ⟨a,ha,rfl⟩
  rw [recover,dif_pos e,h.inj s e.choose_spec.1 ha e.choose_spec.2]

def allowed (S : Finset Ray) (v : P) (q : ℤ × ℤ × ℤ) :=
  (bundle (S.image (shadow v))
    (solutions (S.image (shadow v)) q.1 q.2.1 q.2.2)).image
      fun t => (recover S v t.2.1,recover S v t.2.2,recover S v t.1)

lemma in_allowed (h : generic S v) (s : Chart S H k)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (e : relation i j' l a b c) :
    (readPt a,readPt b,readPt c) ∈ allowed S v (i,j',l) := by
  refine mem_image.mpr ⟨(shadow v c,shadow v a,shadow v b),?_,?_⟩
  · exact mem_bundle.mpr ⟨mem_image_of_mem _ hc,mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩,e.shadow_zero v⟩⟩
  exact Prod.ext (h.recovers s ha) (Prod.ext (h.recovers s hb) (h.recovers s hc))

lemma allowed_bound (S : Finset Ray) (v : P) (ni : q.1 ≠ 0) (nj : q.2.1 ≠ 0)
    (nl : q.2.2 ≠ 0) :
    (allowed S v q).card^2 ≤ S.card*GreenRatios.energy (S.image (shadow v)) := by
  unfold allowed
  apply (Nat.pow_le_pow_left card_image_le 2).trans
  rw [bundle_size]
  apply le_trans _ (Nat.mul_le_mul_right _ (card_image_le (s:=S) (f:=shadow v)))
  exact solution_bound _ (by exact_mod_cast ni) (by exact_mod_cast nj) (by exact_mod_cast nl)

end GreenHeight
end

/- # Summing the coefficient counts with a power saving -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}
variable {i j' l : ℤ} {q : ℤ × ℤ × ℤ} {t : Triple}

def choice (Q : ℕ) := (Icc (-(Q:ℤ)) (Q:ℤ)).erase 0

def choices (Q : ℕ) := choice Q ×ˢ (choice Q ×ˢ choice Q)

def small (S : Finset Ray) (v : P) (Q : ℕ) :=
  (choices Q).biUnion (allowed S v)

lemma in_choice (h : i ≠ 0 ∧ i.natAbs ≤ Q) : i ∈ choice Q :=
  mem_erase.mpr ⟨h.1,mem_Icc.mpr ⟨by omega,by omega⟩⟩

lemma choices_count (Q : ℕ) : (choices Q).card ≤ (2*Q+1)^3 := by
  have b : (choice Q).card ≤ 2*Q+1 := by
    apply (card_erase_le ..).trans
    rw [Int.card_Icc]
    omega
  unfold choices
  rw [card_product,card_product,← mul_assoc,← sq,← pow_succ]
  exact Nat.pow_le_pow_left b _

lemma small_mass (S : Finset Ray) (v : P) (Q : ℕ) :
    (small S v Q).card^2 ≤ (2*Q+1)^6*(S.card * GreenRatios.energy (S.image (shadow v))) := by
  have e (q) (hq : q ∈ choices Q) :
      (allowed S v q).card^2 ≤ S.card*GreenRatios.energy (S.image (shadow v)) := by
    obtain ⟨a,b⟩ := mem_product.mp hq
    obtain ⟨c,d⟩ := mem_product.mp b
    exact allowed_bound S v (mem_erase.mp a).1 (mem_erase.mp c).1 (mem_erase.mp d).1
  unfold small
  apply (Nat.pow_le_pow_left (card_biUnion_le ..) 2).trans
  apply (GreenRatios.power_two ..).trans
  apply (Nat.mul_le_mul_left _ (sum_le_sum e)).trans
  rw [sum_const,smul_eq_mul,← mul_assoc,← sq]
  apply Nat.mul_le_mul_right
  simpa only [← pow_mul] using Nat.pow_le_pow_left (choices_count Q) 2

lemma generic.short (h : generic S v) (s : Chart S H k) (hk : 1 ≤ k)
    (hj : 0 < j) (big : start k j ≤ H) (many : H < 2^j*S.card) :
    2^j*(small S v (reach j)).card ≤ S.card^2 := by
  have e := (energy_start k j).trans_lt (big.trans_lt many)
  have f : 2^(520*(GreenLattice.width k*j^2)^5) < (S.image (shadow v)).card := by
    rw [card_image_of_injOn (h.inj s)]
    exact Nat.lt_of_mul_lt_mul_left e
  have q := GreenPeriods.energy_drop (h.cap s hk) (width_bound k hj) f
  rw [card_image_of_injOn (h.inj s)] at q
  have m : (2^j)^2*(2*reach j+1)^6 ≤ 2^save j := by
    apply le_trans _ (menu_bound hj)
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by positivity : 0 < 2^j)
      (by decide : 2 ≤ 8)).trans (Nat.le_mul_of_pos_right _ (by decide)))
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (small_mass S v (reach j))).trans
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ m).trans
  linarith only [Nat.mul_le_mul_left S.card q.le]

end GreenHeight
end

/- # Either a small homogeneous relation or a large content on the same line -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open OrchardRoots.Energy (Line lineOf)
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {v : P} {x y z : P}
variable {i j' l : ℤ} {q : ℤ × ℤ × ℤ} {t : Triple}

def carrier (p : ↥S × ↥S) : Line := line[ℝ,readPt p.1.val,readPt p.2.val]

lemma pair_large (x : a ∈ S) (y : b ∈ S) (ne : a ≠ b) (lt : Q < content a b) :
    line[ℝ,readPt a,readPt b] ∈ (bigPairs S (log (Q+1:ℝ))).image GreenHeight.carrier := by
  let p : ↥S × ↥S := (⟨a,x⟩,⟨b,y⟩)
  have w : p ∈ pairs S := mem_offDiag.mpr
    ⟨mem_univ _,mem_univ _,fun e => ne (congrArg Subtype.val e)⟩
  have v : Q+1 ≤ size p := lt
  exact mem_image.mpr ⟨p,mem_filter.mpr
    ⟨w,Real.log_le_log (by positivity) (by exact_mod_cast v)⟩,rfl⟩

lemma generic.carrier (h : generic S v) (s : Chart S H k)
    (g : triples (S.image readPt) T) (ht : t ∈ T) (e : t ∉ small S v Q) :
    lineOf t ∈ (bigPairs S (log (Q+1:ℝ))).image GreenHeight.carrier := by
  obtain ⟨x,y,z,xy,xz,yz,col⟩ := g _ ht
  obtain ⟨a,ha,ax⟩ := mem_image.mp x
  obtain ⟨b,hb,by'⟩ := mem_image.mp y
  obtain ⟨c,hc,cz⟩ := mem_image.mp z
  have ab : a ≠ b := by rintro rfl;exact xy (ax.symm.trans by')
  have ac : a ≠ c := by rintro rfl;exact xz (ax.symm.trans cz)
  have bc : b ≠ c := by rintro rfl;exact yz (by'.symm.trans cz)
  by_cases u : Q < content a b
  · have m := pair_large ha hb ab u
    rw [ax,by'] at m
    exact m
  by_cases w : Q < content b c
  · have m := pair_large hb hc bc w
    rw [by',cz,affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..)
      col yz] at m
    exact m
  by_cases f : Q < content c a
  · have m := pair_large hc ha ac.symm f
    rw [cz,ax,affineSpan_pair_eq_of_mem_of_mem_of_ne col (left_mem_affineSpan_pair ..)
      xz.symm] at m
    exact m
  obtain ⟨i,j,l,_,cp,r⟩ := has_relation (s.pos _ ha) (s.pos _ hb) (s.pos _ hc)
    (by rwa [ax,by']) (by rwa [ax,by',cz])
  have si := in_choice (cp.size s hb hc bc r (le_of_not_gt w))
  have sj := in_choice (cp.next.size s hc ha ac.symm r.next (le_of_not_gt f))
  have sl := in_choice (cp.next.next.size s ha hb ab r.next.next (le_of_not_gt u))
  have y := in_allowed h s ha hb hc r
  rw [ax,by',cz] at y
  exact (e (mem_biUnion.mpr ⟨(i,j,l),mem_product.mpr ⟨si,mem_product.mpr ⟨sj,sl⟩⟩,y⟩)).elim

lemma generic.split (h : generic S v) (s : Chart S H k)
    (g : triples (S.image readPt) T) (Q : ℕ) :
    T.card ≤ (small S v Q).card + (bigPairs S (log (Q+1:ℝ))).card*k^3 := by
  let V := T \ small S v Q
  have sub : V ⊆ T := sdiff_subset
  have img : V.image lineOf ⊆ (bigPairs S (log (Q+1:ℝ))).image GreenHeight.carrier :=
    image_subset_iff.mpr (fun _ q => h.carrier s g (sub q) (mem_sdiff.mp q).2)
  have b := (triples.lines s.cap (g.sub sub)).trans
    (Nat.mul_le_mul_right _ ((card_le_card img).trans card_image_le))
  exact (show T.card ≤ (small S v Q).card+V.card from by
    unfold V
    have := card_le_card (show T ∩ small S v Q ⊆ small S v Q from inter_subset_right)
    have := card_sdiff_add_card_inter T (small S v Q)
    omega).trans (Nat.add_le_add_left b _)

end GreenHeight
end

/- # The triple and rich-pair bounds in the positive rational chart -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

def charge (k : ℕ) := extraction k + k + (516+8*factor k)*k^4

lemma Chart.band (s : Chart S H k) (hk : 1 ≤ k) (hj : 0 < j)
    (g : triples (S.image readPt) T) (big : start k j ≤ H) (sm : H < start k (j+1)) :
    2^j*T.card ≤ charge k*H^2*S.card := by
  by_cases a : 2^j*S.card ≤ H
  · have u := g.bound s.cap
    rw [card_image_of_injOn s.inj] at u
    have le : H ≤ H^2 := by rw [sq];nlinarith
    calc
      _ ≤ 2^j * (extraction k*S.card^2) := Nat.mul_le_mul_left _ u
      _ = extraction k*(2^j*S.card)*S.card := by ring
      _ ≤ charge k*H^2*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (by unfold charge;omega) (a.trans le))
  obtain ⟨v,h⟩ := choose_generic S
  have short := h.short s hk hj big (lt_of_not_ge a)
  have tail := s.content_rate hk hj big sm
  apply (Nat.mul_le_mul_left _ (h.split s g (reach j))).trans
  unfold charge
  linarith only [short,Nat.mul_le_mul_right S.card s.card,Nat.mul_le_mul_right (k^3) tail,
    Nat.zero_le (extraction k*H^2*S.card)]

/-- The projective height H is an upper bound on the three coordinates
of each primitive representative. The natural cardinality scale is H². -/
theorem Chart.triple_bound (s : Chart S H k) (hk : 1 ≤ k) (hj : 0 < j)
    (g : triples (S.image readPt) T) (big : start k j ≤ H) :
    2^j*T.card ≤ charge k*H^2*S.card := by
  obtain ⟨m,le,e,f⟩ := choose_scale big
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)).trans
    (s.band hk (hj.trans_le le) g e f)

theorem Chart.pair_bound (s : Chart S H k) (hk : 1 ≤ k) (hj : 0 < j)
    (big : start k j ≤ H) :
    2^j*Green69.numPairsWithThird (S.image readPt) ≤ charge k*H^2*S.card := by
  obtain ⟨T,g,e⟩ := records (S.image readPt)
  rw [← e]
  exact s.triple_bound hk hj g big


end GreenHeight
end

/- # Removing common factors from positive homogeneous coordinates -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

def represents (H : ℕ) (a : Ray) := a.x < H ∧ a.y < H ∧ a.z < H ∧ 0 < a.z
def possible (H : ℕ) (x : P) := ∃ a : Ray, represents H a ∧ readPt a=x

lemma remove_common (ok : represents H a) :
    ∃ b : Ray, represents H b ∧ primitive b ∧ readPt b=readPt a := by
  obtain ⟨hl,hm,hn,hp⟩ := ok
  let f := a.x.gcd a.y
  let g := f.gcd a.z
  have gd : g ∣ f := Nat.gcd_dvd_left ..
  obtain ⟨x,hx⟩ := gd.trans (Nat.gcd_dvd_left a.x a.y)
  obtain ⟨y,hy⟩ := gd.trans (Nat.gcd_dvd_right a.x a.y)
  obtain ⟨z,hz⟩ := (show g ∣ a.z from Nat.gcd_dvd_right f a.z)
  have dp : 0 < g := Nat.pos_of_mul_pos_right (show 0 < g*z by rwa [← hz])
  have zp : 0 < z := Nat.pos_of_mul_pos_left (show 0 < g*z by rwa [← hz])
  have low {x v} (h : x=g*v) (e : x < H) : v < H :=
    (Nat.le_mul_of_pos_left v dp).trans_lt (h.symm.trans_lt e)
  refine ⟨⟨x,y,z⟩,⟨low hx hl,low hy hm,low hz hn,zp⟩,?_,?_⟩
  · have u : (f:ℤ)=a.x*Nat.gcdA a.x a.y+a.y*Nat.gcdB a.x a.y := Nat.gcd_eq_gcd_ab ..
    have v : (g:ℤ)=f*Nat.gcdA f a.z+a.z*Nat.gcdB f a.z := Nat.gcd_eq_gcd_ab ..
    refine ⟨Nat.gcdA a.x a.y*Nat.gcdA f a.z,Nat.gcdB a.x a.y*Nat.gcdA f a.z,
      Nat.gcdB f a.z,?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast dp.ne' : (g:ℤ) ≠ 0)
    dsimp only
    rw [mul_one]
    have w := congrArg (fun t : ℕ => (t:ℤ)) hx
    have q := congrArg (fun t : ℕ => (t:ℤ)) hy
    have r := congrArg (fun t : ℕ => (t:ℤ)) hz
    push_cast at w q r
    linear_combination -(Nat.gcdA a.x a.y*Nat.gcdA f a.z)*w -
      (Nat.gcdB a.x a.y*Nat.gcdA f a.z)*q - Nat.gcdB f a.z*r - Nat.gcdA f a.z*u - v
  apply Prod.ext <;> simp only [readPt,hx,hy,hz,Nat.cast_mul] <;> field_simp

end GreenHeight
end

/- # Realizing a finite set with different denominators in one chart -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

lemma realize (h : ∀ x ∈ A, possible H x) (cap : Green69.AtMostOnLine k A) :
    ∃ S, Chart S H k ∧ S.image readPt = A := by
  have pick (x) (hx : x ∈ A) : ∃ a : Ray, represents H a ∧ primitive a ∧ readPt a=x := by
    obtain ⟨a,ok,rfl⟩ := h _ hx
    exact remove_common ok
  have _ : Nonempty Ray := ⟨base⟩
  choose! f valid pr e using pick
  have eq : (A.image f).image readPt=A := by
    rw [image_image]
    exact (image_congr (show ∀ x ∈ A, (readPt ∘ f) x=id x from e)).trans (image_id ..)
  have ok (a) (ha : a ∈ A.image f) : represents H a ∧ primitive a ∧ f (readPt a)=a := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨valid _ hx,pr _ hx,congrArg f (e _ hx)⟩
  refine ⟨A.image f,⟨fun _ ha => (ok _ ha).1.1,fun _ ha => (ok _ ha).1.2.1,
    fun _ ha => (ok _ ha).1.2.2.1,fun _ ha => (ok _ ha).1.2.2.2,
    fun _ ha => (ok _ ha).2.1,?_,by rwa [eq]⟩,eq⟩
  intro a ha b hb ab
  exact (ok _ ha).2.2.symm.trans ((congrArg f ab).trans (ok _ hb).2.2)

lemma height_card (h : ∀ x ∈ A, possible H x) (cap : Green69.AtMostOnLine k A) :
    A.card ≤ H^2*k := by
  obtain ⟨S,s,rfl⟩ := realize h cap
  exact card_image_le.trans s.card

theorem positive_triples (h : ∀ x ∈ A, possible H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples A T) (big : start k j ≤ H) :
    2^j*T.card ≤ charge k*H^2*A.card := by
  obtain ⟨S,s,rfl⟩ := realize h cap
  rw [card_image_of_injOn s.inj]
  exact s.triple_bound hk hj g big


end GreenHeight
end
