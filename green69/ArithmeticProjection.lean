import IntegerColumns

/-! # Green 69 from one short arithmetic projection

If a nonzero real linear functional on n real marks takes all its values
in an arithmetic progression of length at most L n, the conclusion of
Green 69 holds. The projection, the initial term and the step are arbitrary.
Several points may have the same projected value.

GreenAxis.green_69_arithmetic allows any projective frame defined at the
marks and needs only the first coordinate in short integer columns.
GreenAxis.green_69_progression states the linear projection case. To remove
repeated columns, select one mark per occupied column while retaining
at least a fraction 1/k³ of the nonvertical triples. The projective change
of coordinates is handled explicitly, including nonvanishing of the
homogeneous cubic pullback.
-/

/- # A random transversal retains a fixed share of triples in three distinct columns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open GreenBlocks GreenRecords
variable {J : Type} [Fintype J] {I : Type} {S : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c : P}
    {g : P → J} {w : P → Fin k}

def assigned (g : P → J) (w : P → Fin k) (f : J → Fin k) (x : P) := f (g x)=w x

def covers (g : P → J) (w : P → Fin k) (f : J → Fin k) (t : Triple) :=
  assigned g w f t.1 ∧ assigned g w f t.2.1 ∧ assigned g w f t.2.2

def apart (g : P → J) (t : Triple) :=
  g t.1 ≠ g t.2.1 ∧ g t.1 ≠ g t.2.2 ∧ g t.2.1 ≠ g t.2.2

lemma assignments_count (g : P → J) (w : P → Fin k) (t : Triple) (h : apart g t) :
    Fintype.card (J → Fin k) ≤ k^3*(univ.filter fun f => covers g w f t).card := by
  let set3 (f : J → Fin k) (i : J) :=
    if i=g t.1 then w t.1 else if i=g t.2.1 then w t.2.1 else
    if i=g t.2.2 then w t.2.2 else f i
  let save (f : J → Fin k) := ((f (g t.1),f (g t.2.1),f (g t.2.2)),set3 f)
  have pick (f : J → Fin k) : covers g w (set3 f) t := by
    obtain ⟨a,b,c⟩ := h
    simp [covers,assigned,set3,a.symm,b.symm,c.symm]
  have inject : Function.Injective save := by
    intro f q e
    obtain ⟨a,d⟩ := Prod.mk.inj e
    obtain ⟨b,v⟩ := Prod.mk.inj a
    obtain ⟨u,r⟩ := Prod.mk.inj v
    funext j
    have := congrFun d j
    unfold set3 at this
    split_ifs at this with m n g'
    · rwa [m]
    · rwa [n]
    · rwa [g']
    exact this
  have a : (univ : Finset (Fin k × Fin k × Fin k)).card=k^3 := by
    simp [pow_succ,mul_assoc]
  rw [← card_univ,← a,← card_product]
  exact card_le_card_of_injOn save
    (fun f _ => mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,pick f⟩⟩) inject.injOn

lemma choose_assignment (h : ∀ t ∈ T, apart g t) (w : P → Fin k) (hk : 0 < k) :
    ∃ f : J → Fin k, T.card ≤ k^3*(T.filter (covers g w f)).card := by
  have _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have b := sum_le_sum (s:=T) (fun t ht => assignments_count g w t (h _ ht))
  by_contra! no
  have a := sum_lt_sum_of_nonempty (univ_nonempty (α:=J → Fin k)) (fun f _ => no f)
  have e : ∑ f : J → Fin k, k^3*(T.filter (covers g w f)).card =
      ∑ t ∈ T, k^3*(univ.filter fun f => covers g w f t).card := by
    simp only [card_filter,mul_sum]
    exact sum_comm
  rw [e,sum_const,card_univ,smul_eq_mul] at a
  rw [sum_const,smul_eq_mul,mul_comm] at b
  exact a.not_ge b

end GreenAxis
end

/- # Repeated columns cost only linearly many vertical records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open GreenBlocks GreenRecords
variable {J : Type} [Fintype J] {I : Type} {S : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c : P}
    {g : P → J} {w : P → Fin k}

variable {f : P → Fin N}

structure Window (A : Finset P) (N : ℕ) (f : P → Fin N) : Prop where
  coord : ∀ x ∈ A, ((f x).val:ℝ)=x.1

lemma Window.same (v : Window A N f) (s : a ∈ A) (t : b ∈ A) :
    f a=f b ↔ a.1=b.1 := by
  rw [← v.coord _ s,← v.coord _ t,Nat.cast_inj]
  exact Fin.ext_iff

lemma Window.bound (v : Window A N f) (cap : Green69.AtMostOnLine k A) (u : Fin N) :
    (part A f u).card ≤ k := by
  apply capped_of_green cap _ (filter_subset ..) (u.val,0) (0,1)
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  refine ⟨x.2,?_⟩
  ext <;> simp [← v.coord _ a,b]

lemma Window.slots (v : Window A N f) (cap : Green69.AtMostOnLine k A) (hk : 0 < k) :
    ∃ w : P → Fin k, ∀ a ∈ A, ∀ b ∈ A, f a=f b → w a=w b → a=b := by
  have pick (i : Fin N) : Nonempty (↥(part A f i) ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using v.bound cap i)
  let e (i : Fin N) := (pick i).some
  let g (i : Fin N) (x : P) := if h : x ∈ part A f i then e i ⟨x,h⟩ else ⟨0,hk⟩
  refine ⟨fun x => g (f x) x,?_⟩
  intro a ha b hb u h
  change g (f a) a=g (f b) b at h
  rw [u] at h
  have va : a ∈ part A f (f b) := mem_filter.mpr ⟨ha,u⟩
  have vb : b ∈ part A f (f b) := mem_filter.mpr ⟨hb,rfl⟩
  simp only [g,dif_pos va,dif_pos vb] at h
  exact congrArg Subtype.val ((e _).injective h)

lemma Window.three (v : Window A N f) (g : triples A T) {t : Triple} (q : t ∈ T)
    (e : ¬ apart f t) : f t.1=f t.2.1 ∧ f t.1=f t.2.2 := by
  obtain ⟨x,y,z,xy,xz,yz,col⟩ := g _ q
  rw [v.same x y,v.same x z]
  simp only [apart,ne_eq,v.same x y,v.same x z,v.same y z] at e
  have r := GreenHeight.axis_zero col
  simp only [GreenHeight.orient,wedge,Prod.fst_sub,Prod.snd_sub] at r
  by_cases a : t.1.1=t.2.2.1
  · rw [a,sub_self,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at r
    have d := sub_eq_zero.mp (r.resolve_left
      (fun z => xz (Prod.ext a (sub_eq_zero.mp z))))
    exact ⟨a.trans d.symm,a⟩
  by_cases b : t.2.1.1=t.2.2.1
  · rw [b,sub_self,mul_zero,sub_zero,mul_eq_zero] at r
    exact (yz (Prod.ext b (sub_eq_zero.mp (r.resolve_left (sub_ne_zero.mpr a))))).elim
  have t' : t.1.1=t.2.1.1 := by tauto
  rw [t',mul_comm,← sub_mul] at r
  have p := (mul_eq_zero.mp r).resolve_right (sub_ne_zero.mpr b)
  exact (xy (Prod.ext t' (by linarith only [p]))).elim

lemma Window.nonvertical (v : Window A N f) (g : triples A T)
    (cap : Green69.AtMostOnLine k A) :
    T.card ≤ (T.filter (apart f)).card + A.card*k^2 := by
  rw [← card_filter_add_card_filter_not (s:=T) (apart f)]
  apply Nat.add_le_add_left
  apply part_le (f:=Prod.fst) (fun _ q => (g _ (mem_filter.mp q).1).1)
  intro x _
  apply le_trans _ (Nat.pow_le_pow_left (v.bound cap (f x)) 2)
  rw [sq,← card_product]
  apply card_le_card_of_injOn Prod.snd
  · intro t ht
    obtain ⟨p,rfl⟩ := mem_filter.mp ht
    obtain ⟨q,e⟩ := mem_filter.mp p
    obtain ⟨a,b⟩ := v.three g q e
    obtain ⟨_,y,z,_⟩ := g t q
    exact mem_product.mpr ⟨mem_filter.mpr ⟨y,a.symm⟩,mem_filter.mpr ⟨z,b.symm⟩⟩
  exact fun _ h _ g eq => Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) eq

end GreenAxis
end

/- # A large subset with distinct columns still carries many of the given records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open GreenBlocks GreenRecords
variable {J : Type} [Fintype J] {I : Type} {S : Finset I} {x y z : I → P} {i j : I}
    {A B : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c : P}
    {g : P → J} {w : P → Fin k}

variable {f : P → Fin N}

lemma Window.thin (v : Window A N f) (g : triples A T) (hk : 0 < k)
    (cap : Green69.AtMostOnLine k A) :
    ∃ B ⊆ A, ∃ U ⊆ T, Columns B N (fun x => (f x).val) ∧ triples B U ∧
      T.card ≤ k^3*U.card + A.card*k^2 := by
  obtain ⟨w,h⟩ := v.slots cap hk
  let R := T.filter (apart f)
  obtain ⟨c,e⟩ := choose_assignment (T:=R) (g:=f) (fun _ q => (mem_filter.mp q).2) w hk
  let B := A.filter (assigned f w c)
  let U := R.filter (covers f w c)
  have sub : U ⊆ T := (filter_subset _ R).trans (filter_subset ..)
  refine ⟨B,filter_subset ..,U,sub,⟨fun _ _ => Fin.isLt _,fun x hx =>
    v.coord _ (mem_filter.mp hx).1,?_⟩,?_,(v.nonvertical g cap).trans (Nat.add_le_add_right e _)⟩
  · intro x hx y hy d
    have r : f x=f y := Fin.ext d
    exact h _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 r
      (((mem_filter.mp hx).2 : c (f x)=w x).symm.trans
        ((congrArg c r).trans (mem_filter.mp hy).2))
  intro t ht
  obtain ⟨x,y,z,q⟩ := g _ (sub ht)
  obtain ⟨a,b,c⟩ := (mem_filter.mp ht).2
  exact ⟨mem_filter.mpr ⟨x,a⟩,mem_filter.mpr ⟨y,b⟩,mem_filter.mpr ⟨z,c⟩,q⟩

def rowCost (k C : ℕ) := 2*C*k^3
def shrinkCost (k C : ℕ) := rowCost k C*extraction k

lemma row_density (large : 2*C*k^2 ≤ n) (many : n^2 ≤ C*m)
    (t : m ≤ k^3*D + n*k^2) : n^2 ≤ rowCost k C * D := by
  unfold rowCost
  linarith only [many,Nat.mul_le_mul_left C t,Nat.mul_le_mul_right n large]

lemma row_size (g : triples B U) (cap : Green69.AtMostOnLine k B) (np : 0 < n)
    (le : B.card ≤ n) (dense : n^2 ≤ rowCost k C * U.card) :
    n ≤ shrinkCost k C * B.card := by
  have b := (g.bound cap).trans (Nat.mul_le_mul_left _ (show B.card^2 ≤ B.card*n from
    by rw [sq];exact Nat.mul_le_mul_left _ le))
  apply Nat.le_of_mul_le_mul_right _ np
  unfold shrinkCost
  linarith only [dense,Nat.mul_le_mul_left (rowCost k C) b]

def windowCost (k C : ℕ) := rowCost k C + C*shrinkCost k C + 1

theorem window_natural (k C : ℕ) (hk : 0 < k) :
    ∃ D : ℕ, 0 < D ∧ ∀ {A : Finset P} {N : ℕ} {f : P → Fin N} {T : Finset Triple},
      Window A N f → N ≤ C*A.card → Green69.AtMostOnLine k A →
      triples A T → A.card^2 ≤ C*T.card →
      ∃ B ⊆ A, A.card ≤ D*B.card ∧ Green69.OnCubic B := by
  obtain ⟨D,p,h⟩ := columns_natural k (windowCost k C) hk (Nat.succ_pos _)
  let M := 2*C*k^2+shrinkCost k C*D+1
  refine ⟨M,Nat.succ_pos _,?_⟩
  intro A N f T col len cap g t
  by_cases small : A.card ≤ M
  · exact tiny _ small (Nat.succ_pos _)
  unfold M at small
  obtain ⟨B,s,U,_,c,q,b⟩ := col.thin g hk cap
  have v := row_density (by omega : 2*C*k^2 ≤ A.card) t b
  have cb : Green69.AtMostOnLine k B := fun W u => cap W (u.trans s)
  have a := row_size q cb (by omega) (card_le_card s) v
  have m : N ≤ windowCost k C*B.card :=
    (len.trans (Nat.mul_le_mul_left _ a)).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold windowCost;omega))
  obtain ⟨W,d,i,j⟩ := h c m cb q (((Nat.pow_le_pow_left (card_le_card s) 2).trans v).trans
    (Nat.mul_le_mul_right _ (by unfold windowCost;omega)))
  refine ⟨W,d.trans s,?_,j⟩
  apply (a.trans (Nat.mul_le_mul_left _ i)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold M;omega)

end GreenAxis
end

/- # An arbitrary projective frame on a finite drawing -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenHeight (orient)
open OrchardRoots.Web (Triple)
variable {A B S : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c x y p : P}
    {F G : Curve}

structure Row where
  x : ℝ
  y : ℝ
  z : ℝ

def Row.atPt (u : Row) (p : P) := u.x*p.1+u.y*p.2+u.z

def Row.form (u : Row) := aff u.z u.x u.y

lemma Row.val (u : Row) (p : P) : value u.form p=u.atPt p := by
  rw [form,aff_value,Row.atPt]
  ring

lemma Row.deg (u : Row) : u.form.totalDegree ≤ 1 := aff_deg ..

structure Frame where
  u : Row
  v : Row
  w : Row

namespace Frame

variable {M : Frame}

def det (M : Frame) :=
  M.u.x*(M.v.y*M.w.z-M.v.z*M.w.y)-M.u.y*(M.v.x*M.w.z-M.v.z*M.w.x)+
    M.u.z*(M.v.x*M.w.y-M.v.y*M.w.x)

def adj (M : Frame) : Frame where
  u := ⟨M.v.y*M.w.z-M.v.z*M.w.y, M.u.z*M.w.y-M.u.y*M.w.z, M.u.y*M.v.z-M.u.z*M.v.y⟩
  v := ⟨M.v.z*M.w.x-M.v.x*M.w.z, M.u.x*M.w.z-M.u.z*M.w.x, M.u.z*M.v.x-M.u.x*M.v.z⟩
  w := ⟨M.v.x*M.w.y-M.v.y*M.w.x, M.u.y*M.w.x-M.u.x*M.w.y, M.u.x*M.v.y-M.u.y*M.v.x⟩

def point (M : Frame) (p : P) : P := (M.u.atPt p/M.w.atPt p,M.v.atPt p/M.w.atPt p)

def defined (M : Frame) (A : Finset P) := M.det ≠ 0 ∧ ∀ x ∈ A, M.w.atPt x ≠ 0

def action (M : Frame) (r : Row) (p : P) :=
  r.x*M.u.atPt p+r.y*M.v.atPt p+r.z*M.w.atPt p

lemma dehom (M : Frame) (r : Row) (h : M.w.atPt p ≠ 0) :
    r.atPt (M.point p)=M.action r p/M.w.atPt p := by
  change r.x*(M.u.atPt p/M.w.atPt p)+r.y*(M.v.atPt p/M.w.atPt p)+r.z=
    (r.x*M.u.atPt p+r.y*M.v.atPt p+r.z*M.w.atPt p)/M.w.atPt p
  field_simp [h]

lemma left_action (M : Frame) (p : P) :
    M.action M.adj.u p=M.det*p.1 ∧ M.action M.adj.v p=M.det*p.2 ∧
    M.action M.adj.w p=M.det := by
  simp only [action,adj,Row.atPt,det]
  constructor
  · ring
  exact ⟨by ring,by ring⟩

lemma right_action (M : Frame) (p : P) :
    M.adj.action M.u p=M.det*p.1 ∧ M.adj.action M.v p=M.det*p.2 ∧
    M.adj.action M.w p=M.det := by
  simp only [action,adj,Row.atPt,det]
  constructor
  · ring
  exact ⟨by ring,by ring⟩

lemma back (h : M.det ≠ 0) (e : M.w.atPt p ≠ 0) :
    M.adj.w.atPt (M.point p) ≠ 0 ∧ M.adj.point (M.point p)=p := by
  obtain ⟨u,v,w⟩ := M.left_action p
  have t : M.adj.w.atPt (M.point p)=M.det/M.w.atPt p := by rw [M.dehom _ e,w]
  refine ⟨by rw [t];exact div_ne_zero h e,?_⟩
  apply Prod.ext <;> change _ / M.adj.w.atPt (M.point p) = _ <;>
    rw [t,M.dehom _ e]
  · rw [u];field_simp
  rw [v];field_simp

lemma forth (h : M.det ≠ 0) (e : M.adj.w.atPt p ≠ 0) :
    M.w.atPt (M.adj.point p) ≠ 0 ∧ M.point (M.adj.point p)=p := by
  obtain ⟨u,v,w⟩ := M.right_action p
  have t : M.w.atPt (M.adj.point p)=M.det/M.adj.w.atPt p := by rw [M.adj.dehom _ e,w]
  refine ⟨by rw [t];exact div_ne_zero h e,?_⟩
  apply Prod.ext <;> change _ / M.w.atPt (M.adj.point p) = _ <;>
    rw [t,M.adj.dehom _ e]
  · rw [u];field_simp
  rw [v];field_simp

end Frame

end GreenAxis
end

/- # Transporting exact collinearity in a projective chart -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenHeight (orient)
open OrchardRoots.Web (Triple)
variable {A B S : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c x y p : P}
    {F G : Curve}

namespace Frame

variable {M : Frame}

def vol (M : Frame) (a b c : P) :=
  M.u.atPt a*(M.v.atPt b*M.w.atPt c-M.w.atPt b*M.v.atPt c) -
  M.v.atPt a*(M.u.atPt b*M.w.atPt c-M.w.atPt b*M.u.atPt c) +
  M.w.atPt a*(M.u.atPt b*M.v.atPt c-M.v.atPt b*M.u.atPt c)

set_option maxHeartbeats 1500000 in
lemma vol_eq (M : Frame) (a b c : P) : M.vol a b c=M.det * orient a b c := by
  simp only [vol,det,Row.atPt,orient,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma vol_ratio (M : Frame) (u : M.w.atPt a ≠ 0) (v : M.w.atPt b ≠ 0) (e : M.w.atPt c ≠ 0) :
    M.vol a b c=M.w.atPt a*M.w.atPt b*M.w.atPt c*orient (M.point a) (M.point b) (M.point c) := by
  simp only [vol,orient,wedge,Prod.fst_sub,Prod.snd_sub,point]
  field_simp [u,v,e]
  ring

lemma defined.transfer (v : M.defined A) : Transfer A M.point := by
  constructor
  · intro a ha b hb z
    exact (back v.1 (v.2 a ha)).2.symm.trans ((congrArg M.adj.point z).trans (back v.1 (v.2 b hb)).2)
  intro x y z hx hy hz
  have t := (M.vol_ratio (v.2 x hx) (v.2 y hy) (v.2 z hz)).symm.trans (M.vol_eq x y z)
  have f := mul_ne_zero (mul_ne_zero (v.2 x hx) (v.2 y hy)) (v.2 z hz)
  exact ((mul_eq_zero.trans (or_iff_right f)).symm.trans
    ((congrArg (fun q : ℝ => q=0) t).to_iff)).trans (mul_eq_zero.trans (or_iff_right v.1))

lemma denominator_ne (d : M.det ≠ 0) : M.adj.w.form ≠ 0 := by
  intro e
  have h (p : P) : M.adj.w.atPt p=0 := by rw [← Row.val,e];simp [value]
  have x := h (1,0)
  have y := h (0,1)
  have z := h 0
  simp only [Row.atPt,Prod.fst_zero,Prod.snd_zero,mul_zero,mul_one,zero_add,add_zero] at x y z
  have a : M.adj.w.x=0 := by linarith only [x,z]
  have b : M.adj.w.y=0 := by linarith only [y,z]
  have g := (M.left_action 0).2.2
  rw [action,a,b,z,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at g
  exact d g.symm

end Frame

end GreenAxis
end

/- # Pulling back a plane curve through a projective chart -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenHeight (orient)
open OrchardRoots.Web (Triple)
variable {A B S : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c x y p : P}
    {F G : Curve}

namespace Frame

variable {M : Frame}

open MvPolynomial

def change (M : Frame) (F : Curve) :=
  ∑ e ∈ F.support, MvPolynomial.C (MvPolynomial.coeff e F) * M.u.form^(e 0) *
    M.v.form^(e 1) * M.w.form^(F.totalDegree-weight e)

lemma change_degree (M : Frame) (F : Curve) :
    (M.change F).totalDegree ≤ F.totalDegree := by
  apply totalDegree_finsetSum_le
  intro e he
  have a (v : Row) (i : ℕ) : (v.form^i).totalDegree ≤ i :=
    (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left i v.deg)
  apply (totalDegree_mul ..).trans
  apply (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add
      (totalDegree_C (MvPolynomial.coeff e F)).le (a M.u _))) (a M.v _))) (a M.w _)).trans
  rw [zero_add]
  exact (Nat.add_sub_of_le (weight_le he)).le

lemma changed_term {a b d : ℝ} (u : d ≠ 0) (c : ℝ) {i j D : ℕ} (e : i+j ≤ D) :
    c*a^i*b^j*d^(D-(i+j))=d^D*(c*(a/d)^i*(b/d)^j) := by
  have h : d^D=d^i*d^j*d^(D-(i+j)) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le e]
  rw [h,div_pow,div_pow]
  field_simp

lemma change_val (F : Curve) (h : M.w.atPt p ≠ 0) :
    value (M.change F) p=M.w.atPt p^F.totalDegree*value F (M.point p) := by
  rw [value,change,map_sum,value_sum,mul_sum]
  apply sum_congr rfl
  intro e he
  simp only [map_mul,map_pow,eval_C]
  change MvPolynomial.coeff e F*value M.u.form p^(e 0)*value M.v.form p^(e 1)*
    value M.w.form p^(F.totalDegree-weight e) = _
  rw [Row.val,Row.val,Row.val]
  exact changed_term h _ (weight_le he)

lemma change_ne (F : Curve) (d : M.det ≠ 0) (nf : F ≠ 0) : M.change F ≠ 0 := by
  intro e
  apply mul_ne_zero (denominator_ne d) nf
  have all (p : P) : value (M.adj.w.form*F) p=0 := by
    rw [value,map_mul]
    change value M.adj.w.form p*value F p=0
    rw [Row.val]
    by_cases v : M.adj.w.atPt p=0
    · exact mul_eq_zero_of_left v _
    obtain ⟨a,b⟩ := forth d v
    have z := change_val F a
    rw [b,e] at z
    have y : M.w.atPt (M.adj.point p)^F.totalDegree*value F p=0 := by
      simpa [value] using z.symm
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp y).resolve_left (pow_ne_zero _ a))
  apply MvPolynomial.funext
  intro x
  have z := all (x 0,x 1)
  have f : OrchardRoots.Motion.atPt (x 0,x 1)=x := by funext i;fin_cases i <;> rfl
  unfold value at z
  rw [f] at z
  rw [map_zero]
  exact z

end Frame

end GreenAxis
end

/- # Projective normalization of one arithmetic pencil -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenHeight (orient)
open OrchardRoots.Web (Triple)
variable {A B S : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c x y p : P}
    {F G : Curve}

lemma Frame.defined.pullback {M : Frame} (v : M.defined A) (s : B ⊆ A.image M.point)
    (h : Green69.OnCubic B) :
    ∃ S ⊆ A, S.card=B.card ∧ Green69.OnCubic S := by
  let S := A.filter fun x => M.point x ∈ B
  have sub : S ⊆ A := filter_subset ..
  have e : S.image M.point=B := by
    ext x
    refine ⟨fun hx => ?_,fun hx => ?_⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (s hx)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have b := v.transfer.inj.mono (coe_subset.mpr sub)
  obtain ⟨F,u,d,z⟩ := h
  refine ⟨S,sub,(card_image_of_injOn b).symm.trans (congrArg Finset.card e),
    M.change F,Frame.change_ne F v.1 u,(M.change_degree F).trans d,?_⟩
  intro x hx
  change value (M.change F) x=0
  rw [Frame.change_val F (v.2 x (sub hx))]
  exact mul_eq_zero_of_right _ (z _ (mem_filter.mp hx).2)

/-- A projective chart defined on A in which the first coordinates are
integers in the interval [0,N). There may be repeated columns. -/
def arithmetic (A : Finset P) (N : ℕ) :=
  ∃ M : Frame, M.defined A ∧ ∀ x ∈ A, ∃ i : Fin N, (M.point x).1=(i.val:ℝ)

lemma arithmetic.window (h : arithmetic A N) (p : 0 < N) :
    ∃ M : Frame, M.defined A ∧ ∃ f, Window (A.image M.point) N f := by
  obtain ⟨M,a,b⟩ := h
  have v (x) (hx : x ∈ A.image M.point) : ∃ i : Fin N, (i.val:ℝ)=x.1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,e⟩ := b y hy
    exact ⟨i,e.symm⟩
  have _ : Nonempty (Fin N) := ⟨⟨0,p⟩⟩
  choose! f g using v
  exact ⟨M,a,f,⟨g⟩⟩

theorem arithmetic_natural (k C : ℕ) (hk : 0 < k) :
    ∃ D : ℕ, 0 < D ∧ ∀ {A : Finset P} {N : ℕ} {T : Finset Triple},
      arithmetic A N → N ≤ C*A.card → Green69.AtMostOnLine k A → triples A T →
      A.card^2 ≤ C*T.card → ∃ B ⊆ A, A.card ≤ D*B.card ∧ Green69.OnCubic B := by
  obtain ⟨D,p,v⟩ := window_natural k C hk
  refine ⟨D,p,?_⟩
  intro A N T col len cap g t
  rcases Nat.eq_zero_or_pos N with e|np
  · obtain ⟨M,_,u⟩ := col
    apply tiny _ _ p
    have z : A=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
      obtain ⟨i,_⟩ := u x hx;have := i.isLt;omega)
    simp [z]
  obtain ⟨M,u,f,c⟩ := col.window np
  have a := u.transfer
  have m := card_image_of_injOn a.inj
  have q := card_image_of_injOn (a.record_inj g)
  obtain ⟨B,s,h,w⟩ := v c (by rwa [m]) (a.cap cap hk) (a.triples g) (by rwa [m,q])
  obtain ⟨S,b,y,z⟩ := u.pullback s w
  exact ⟨S,b,by rwa [y,← m],z⟩

end GreenAxis
end

/- # Green 69 for an arbitrary real arithmetic projection, with repeated columns -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open GreenBlocks GreenRecords
open GreenHeight (orient)
open OrchardRoots.Web (Triple)
variable {A B S : Finset P} {T U : Finset Triple} {k N C D n m : ℕ} {a b c x y p : P}
    {F G : Curve}

def projectedProgression (A : Finset P) (N : ℕ) :=
  ∃ x y b d : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ d ≠ 0 ∧
    ∀ p ∈ A, ∃ i : Fin N, x*p.1+y*p.2=b+d*i.val

lemma projectedProgression.arithmetic (h : projectedProgression A N) : arithmetic A N := by
  obtain ⟨x,y,b,d,u,v,z⟩ := h
  let M : Frame := ⟨⟨x,y,-b⟩,⟨-y,x,0⟩,⟨0,0,d⟩⟩
  have g : 0 < x^2+y^2 := by
    rcases u with a|a
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero a)
  have e : M.det=(x^2+y^2)*d := by unfold M Frame.det;dsimp;ring
  have w (p : P) : M.w.atPt p=d := by simp [M,Row.atPt]
  refine ⟨M,⟨e.trans_ne (mul_ne_zero g.ne' v),fun p _ => (w p).trans_ne v⟩,?_⟩
  intro p hp
  obtain ⟨i,a⟩ := z p hp
  refine ⟨i,?_⟩
  change M.u.atPt p/M.w.atPt p=_
  rw [w,div_eq_iff v]
  change x*p.1+y*p.2+(-b)=_
  linarith only [a]

/-- A projective frame may depend on the input set. Only its first
coordinate is constrained, and different marks may share it. -/
theorem green_69_arithmetic (k L : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset P, Green69.AtMostOnLine k A →
      (∃ N ≤ L*A.card, arithmetic A N) →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨C,mass⟩ := density_integer hd
  obtain ⟨D,p,h⟩ := arithmetic_natural (k+1) (C+L) (Nat.succ_pos _)
  have dp : 0 < (D:ℝ) := by exact_mod_cast p
  refine ⟨(D:ℝ)⁻¹,by positivity,?_⟩
  rintro A cap ⟨N,l,u⟩ t
  obtain ⟨T,g,e⟩ := GreenLattice.records A
  rw [← e] at t
  obtain ⟨B,s,b,v⟩ := h u (l.trans (Nat.mul_le_mul_right _ (by omega)))
    (fun W sub col => (cap W sub col).trans (Nat.le_succ _)) g
    ((mass _ _ t).trans (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨B,s,(inv_mul_le_iff₀ dp).mpr (by exact_mod_cast b),v⟩

/-- Assume a nonconstant real linear projection lies in an arithmetic
progression of length at most L times the number of marks. -/
theorem green_69_progression (k L : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset P, Green69.AtMostOnLine k A →
      (∃ N ≤ L*A.card, projectedProgression A N) →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨c,p,h⟩ := green_69_arithmetic k L δ hd
  refine ⟨c,p,?_⟩
  rintro A cap ⟨N,l,u⟩
  exact h A cap ⟨N,l,u.arithmetic⟩

end GreenAxis
end
