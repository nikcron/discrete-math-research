import Lattice

/-! # Divisibility of minors of bounded-height projective points

For two primitive representatives the content of the cross product
is the gcd of their three minors. Modulo any divisor, one representative
is a scalar multiple of the other. A Farey spacing estimate for directions
through a fixed point and the real line cap control residue classes even
for composite divisors. Use the sampling estimate with a homogeneous
evaluation matrix. See Chart.content_rate for the quantitative conclusion.
-/

/- # Primitive homogeneous representatives in the positive chart -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords

structure Ray where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def readPt (a : Ray) : P := ((a.x:ℝ)/a.z,(a.y:ℝ)/a.z)

def primitive (a : Ray) := ∃ i j l : ℤ, i*a.x + j*a.y + l*a.z = 1

structure Chart (S : Finset Ray) (H k : ℕ) : Prop where
  xlt : ∀ a ∈ S, a.x < H
  ylt : ∀ a ∈ S, a.y < H
  zlt : ∀ a ∈ S, a.z < H
  pos : ∀ a ∈ S, 0 < a.z
  prim : ∀ a ∈ S, primitive a
  inj : Set.InjOn readPt (↑S)
  cap : Green69.AtMostOnLine k (S.image readPt)

def wedge (x y v w : ℕ) : ℤ := (x:ℤ)*w - y*v

def content (a b : Ray) : ℕ :=
  (wedge a.x a.y b.x b.y).natAbs.gcd
    ((wedge a.x a.z b.x b.z).natAbs.gcd (wedge a.y a.z b.y b.z).natAbs)

def agree (d : ℕ) (a b : Ray) : Prop :=
  (d:ℤ) ∣ wedge a.x a.y b.x b.y ∧ (d:ℤ) ∣ wedge a.x a.z b.x b.z ∧
    (d:ℤ) ∣ wedge a.y a.z b.y b.z

variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

lemma dvd_content : d ∣ content a b ↔ agree d a b := by
  simp only [content,agree,Nat.dvd_gcd_iff,Int.natCast_dvd]

lemma wedge_flip (x y v w : ℕ) : wedge x y v w = -wedge v w x y := by unfold wedge; ring

lemma agree.flip (m : agree d a b) : agree d b a := by
  unfold agree
  rw [wedge_flip b.x b.y,wedge_flip b.x b.z,wedge_flip b.y b.z]
  exact ⟨dvd_neg.mpr m.1,dvd_neg.mpr m.2.1,dvd_neg.mpr m.2.2⟩

lemma wedge_ratio {x y v w : ℕ} (a : 0 < y) (b : 0 < w) (e : wedge x y v w=0) :
    (x:ℝ)/y=(v:ℝ)/w := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm (v:ℝ)]
  exact_mod_cast sub_eq_zero.mp e

lemma Chart.content_ne (s : Chart S H k) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    content a b ≠ 0 := by
  intro e
  have v := dvd_content.mp (show 0 ∣ content a b from by rw [e])
  simp only [agree,Nat.cast_zero,zero_dvd_iff] at v
  apply ne
  exact s.inj ha hb (Prod.ext (wedge_ratio (s.pos _ ha) (s.pos _ hb) v.2.1)
    (wedge_ratio (s.pos _ ha) (s.pos _ hb) v.2.2))

end GreenHeight
end

/- # Proportionality modulo a composite divisor of the minors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

lemma proportional (e : agree d a b) (h : primitive b) :
    ∃ t : ℤ, (a.x:ℤ) ≡ t*b.x [ZMOD d] ∧ (a.y:ℤ) ≡ t*b.y [ZMOD d] ∧
      (a.z:ℤ) ≡ t*b.z [ZMOD d] := by
  obtain ⟨i,j,l,bz⟩ := h
  let t := i*a.x + j*a.y + l*a.z
  refine ⟨t,Int.modEq_iff_dvd.mpr ?_,Int.modEq_iff_dvd.mpr ?_,Int.modEq_iff_dvd.mpr ?_⟩
  · have eq : t*b.x-a.x = -j*wedge a.x a.y b.x b.y - l*wedge a.x a.z b.x b.z := by
      unfold t wedge
      linear_combination a.x*bz
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right e.1 _) (dvd_mul_of_dvd_right e.2.1 _)
  · have eq : t*b.y-a.y = i*wedge a.x a.y b.x b.y - l*wedge a.y a.z b.y b.z := by
      unfold t wedge
      linear_combination a.y*bz
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right e.1 _) (dvd_mul_of_dvd_right e.2.2 _)
  have eq : t*b.z-a.z = i*wedge a.x a.z b.x b.z + j*wedge a.y a.z b.y b.z := by
    unfold t wedge
    linear_combination a.z*bz
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right e.2.1 _) (dvd_mul_of_dvd_right e.2.2 _)

lemma compare_wedge {x y u v s t : ℕ} {l m : ℤ}
    (a : (x:ℤ) ≡ l*s [ZMOD d]) (b : (y:ℤ) ≡ l*t [ZMOD d])
    (c : (u:ℤ) ≡ m*s [ZMOD d]) (e : (v:ℤ) ≡ m*t [ZMOD d]) :
    (d:ℤ) ∣ wedge x y u v := by
  have f := (a.mul e).sub (b.mul c)
  rw [show l*s*(m*t)-l*t*(m*s)=0 by ring] at f
  simpa only [sub_zero,wedge] using f.symm.dvd

lemma related (h : primitive c) (u : agree d a c) (v : agree d b c) : agree d a b := by
  obtain ⟨_,x,y,z⟩ := proportional u h
  obtain ⟨_,p,q,r⟩ := proportional v h
  exact ⟨compare_wedge x y p q,compare_wedge x z p r,compare_wedge y z q r⟩

lemma wedge_zero {x y u v : ℕ} (a : x < H) (b : y < H) (c : u < H) (e : v < H)
    (big : H^2 ≤ d) (dv : (d:ℤ) ∣ wedge x y u v) : wedge x y u v=0 := by
  have m : y*u ≡ x*v [MOD d] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact dv
  have s : y*u < H^2 := by rw [sq];gcongr
  have t : x*v < H^2 := by rw [sq];gcongr
  have eq := GreenSmooth.mod_limit s t big m
  unfold wedge
  exact sub_eq_zero.mpr (by exact_mod_cast eq.symm)

lemma Chart.limit (s : Chart S H k) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    content a b < H^2 := by
  by_contra! h
  have m := dvd_content.mp (dvd_refl (content a b))
  have x := wedge_zero (s.xlt _ ha) (s.zlt _ ha) (s.xlt _ hb) (s.zlt _ hb) h m.2.1
  have y := wedge_zero (s.ylt _ ha) (s.zlt _ ha) (s.ylt _ hb) (s.zlt _ hb) h m.2.2
  exact ne (s.inj ha hb (Prod.ext (wedge_ratio (s.pos _ ha) (s.pos _ hb) x)
    (wedge_ratio (s.pos _ ha) (s.pos _ hb) y)))

end GreenHeight
end

/- # Separating rational slopes using a divisor of every minor -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

def bin (H d x y : ℕ) := H^2*x/(d*y)

lemma bin_lt {x y : ℕ} (dp : 0 < d) (yp : 0 < y) (le : x ≤ y) :
    bin H d x y < H^2/d+1 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos dp yp)).mpr
  rw [← mul_assoc,mul_comm (H^2/d+1)]
  exact (Nat.mul_le_mul_left _ le).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ _ dp) yp)

lemma bin_order {x y s t : ℕ} (dp : 0 < d) (yp : 0 < y) (tp : 0 < t)
    (yl : y ≤ H) (tl : t ≤ H) (e : bin H d x y = bin H d s t)
    (v : (d:ℤ) ∣ wedge x y s t) : x*t ≤ y*s := by
  by_contra! h
  have g : y*s ≡ x*t [MOD d] := by rw [Nat.modEq_iff_dvd];push_cast;exact v
  have a : d ≤ x*t-y*s :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp g)
  have f : d+y*s ≤ x*t := by omega
  have p := Nat.lt_mul_div_succ (H^2*x) (Nat.mul_pos dp yp)
  have q := Nat.div_mul_le_self (H^2*s) (d*t)
  unfold bin at e
  rw [e] at p
  have l : y*t ≤ H^2 := by rw [sq];exact Nat.mul_le_mul yl tl
  linarith only [Nat.mul_le_mul_left (H^2) f,Nat.mul_lt_mul_of_pos_right p tp,
    Nat.mul_le_mul_right y q,Nat.mul_le_mul_left d l]

lemma bin_eq {x y s t : ℕ} (dp : 0 < d) (yp : 0 < y) (tp : 0 < t)
    (yl : y ≤ H) (tl : t ≤ H) (e : bin H d x y = bin H d s t)
    (v : (d:ℤ) ∣ wedge x y s t) : wedge x y s t=0 := by
  have w : (d:ℤ) ∣ wedge s t x y := by rw [wedge_flip];exact dvd_neg.mpr v
  have a := bin_order dp yp tp yl tl e v
  have b := bin_order dp tp yp tl yl e.symm w
  unfold wedge
  apply sub_eq_zero.mpr
  rw [mul_comm (y:ℤ)]
  exact_mod_cast (show x*t=s*y by rw [mul_comm y] at a;rw [mul_comm t] at b;exact le_antisymm a b)

def bucket (H d : ℕ) (a : Ray) : Bool × ℕ :=
  if a.x ≤ a.z then (false,bin H d a.x a.z) else (true,bin H d a.z a.x)

lemma bucket_mem (dp : 0 < d) (h : 0 < a.z) :
    bucket H d a ∈ (univ : Finset Bool) ×ˢ range (H^2/d+1) := by
  apply mem_product.mpr
  refine ⟨mem_univ _,mem_range.mpr ?_⟩
  unfold bucket
  split
  · exact bin_lt dp h (by omega)
  exact bin_lt dp (by omega) (by omega)

lemma Chart.bucket_eq (s : Chart S H k) (ha : a ∈ S) (hb : b ∈ S) (dp : 0 < d)
    (v : agree d a b) (e : bucket H d a = bucket H d b) :
    (readPt a).1=(readPt b).1 := by
  apply wedge_ratio (s.pos _ ha) (s.pos _ hb)
  have x := s.pos _ ha
  have y := s.pos _ hb
  unfold bucket at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq,Bool.false_eq_true,
    Bool.true_eq_false,false_and,true_and] at e
  · exact bin_eq dp x y (s.zlt _ ha).le (s.zlt _ hb).le e v.2.1
  have q : wedge a.z a.x b.z b.x = -wedge a.x a.z b.x b.z := by unfold wedge; ring
  have t := bin_eq dp (by omega : 0 < a.x) (by omega : 0 < b.x)
    (s.xlt _ ha).le (s.xlt _ hb).le e (by rw [q];exact dvd_neg.mpr v.2.1)
  rwa [q,neg_eq_zero] at t

end GreenHeight
end

/- # A uniform count for points in one projective residue class -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

lemma Chart.sub_inj (s : Chart S H k) : Function.Injective (fun a : ↥S => readPt a.val) :=
  fun x y e => Subtype.ext (s.inj x.property y.property e)

lemma Chart.same_column (s : Chart S H k) {V : Finset ↥S}
    (same : ∀ a ∈ V, ∀ b ∈ V, (readPt a.val).1=(readPt b.val).1) : V.card ≤ k := by
  rw [← card_image_of_injective V s.sub_inj]
  refine same_x (capped_of_green s.cap)
    (image_subset_iff.mpr (fun x _ => mem_image_of_mem readPt x.property)) ?_
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact same _ ha _ hb

lemma Chart.near (s : Chart S H k) (dp : 0 < d) (y : ↥S) :
    (univ.filter fun x : ↥S => agree d x.val y.val).card ≤ 2*(H^2/d+1)*k := by
  have count : ((univ : Finset Bool) ×ˢ range (H^2/d+1)).card = 2*(H^2/d+1) := by simp
  rw [← count]
  apply part_le (f:=fun a : ↥S => bucket H d a.val)
  · exact fun a _ => bucket_mem dp (s.pos _ a.property)
  intro j _
  apply s.same_column
  intro a ha b hb
  obtain ⟨m,e⟩ := mem_filter.mp ha
  obtain ⟨n,f⟩ := mem_filter.mp hb
  have t := related (s.prim _ y.property) (mem_filter.mp m).2 (mem_filter.mp n).2
  exact s.bucket_eq a.property b.property dp t (e.trans f.symm)

lemma Chart.card (s : Chart S H k) : S.card ≤ H^2*k := by
  have a : (univ : Finset ↥S).card ≤ (range H ×ˢ range H).card*k := by
    apply part_le (f:=fun x : ↥S => (x.val.x,x.val.z))
    · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (s.xlt _ x.property),
        mem_range.mpr (s.zlt _ x.property)⟩
    intro i _
    apply s.same_column
    intro x hx y hy
    have h : (x.val.x,x.val.z)=(y.val.x,y.val.z) :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rw [Prod.mk.injEq] at h
    simp [readPt,h.1,h.2]
  simpa [sq] using a

def meet (S : Finset Ray) (W p : ℕ) (u v : ↥S) := W < p ∧ agree p u.val v.val

lemma Chart.neighbor (s : Chart S H k) (W : ℕ) :
    neighborBound ↥S (meet S W) (2*(H^2/(W+1)+1)*k) := by
  intro p nz y
  by_cases a : W < p
  · have t := s.near (Nat.pos_of_ne_zero nz) y
    have b := t.trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.div_le_div_left a (Nat.succ_pos W)) 1)))
    exact (card_le_card (show (univ.filter fun x => meet S W p x y) ⊆
      (univ.filter fun x : ↥S => agree p x.val y.val) from
        fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩)).trans b
  simp [meet,a]

end GreenHeight
end

/- # The smooth tail for contents of homogeneous minors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth (control mult smooth smooth_tail)
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {q : ↥S × ↥S} {t : ℝ}

def pairs (S : Finset Ray) := windows ↥S

def size (p : ↥S × ↥S) := content p.1.val p.2.val

lemma pairs_mem (h : q ∈ pairs S) : q.1.val ≠ q.2.val :=
  fun e => (mem_offDiag.mp h).2.2 (Subtype.ext e)


lemma Chart.pairs_nz (s : Chart S H k) (h : q ∈ pairs S) : size q ≠ 0 :=
  s.content_ne q.1.property q.2.property (pairs_mem h)

lemma Chart.pair_count (s : Chart S H k) (dp : 0 < d) :
    (mult (pairs S) size d).card ≤ S.card*(2*(H^2/d+1)*k) := by
  rw [← Fintype.card_coe S,← card_univ]
  apply part_le (f:=Prod.snd) (fun _ _ => mem_univ _)
  intro y _
  apply le_trans _ (s.near dp y)
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    obtain ⟨v,e⟩ := mem_filter.mp ht
    rw [← e]
    exact mem_filter.mpr ⟨mem_univ _,dvd_content.mp (mem_filter.mp v).2⟩
  exact fun _ h _ g eq => Prod.ext eq ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)


def budget (k H n : ℕ) := 4*k*H^2*n

lemma Chart.domination (s : Chart S H k) :
    control (pairs S) size (budget k H S.card) := by
  intro d dp
  apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℝ)<d)).mpr
  suffices v : (mult (pairs S) size d).card*d ≤ budget k H S.card by exact_mod_cast v
  by_cases h : d ≤ H^2
  · have m : (H^2/d+1)*d ≤ 2*H^2 := by
      rw [add_mul,one_mul,two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) h
    apply (Nat.mul_le_mul_right d (s.pair_count dp)).trans
    unfold budget
    calc
      _ = S.card*2*k*((H^2/d+1)*d) := by ring
      _ ≤ S.card*2*k*(2*H^2) := Nat.mul_le_mul_left _ m
      _ = _ := by ring
  have v : mult (pairs S) size d=∅ := by
    ext p
    simp only [notMem_empty,iff_false]
    intro hp
    obtain ⟨z,w⟩ := mem_filter.mp hp
    have e : d ≤ size p := Nat.le_of_dvd (Nat.pos_of_ne_zero (s.pairs_nz z)) w
    exact h (e.trans (s.limit p.1.property p.2.property (pairs_mem z)).le)
  simp [v]

def hasLarge (W : ℕ) (u v : Ray) :=
  u ≠ v ∧ ∃ p : ℕ, Nat.Prime p ∧ W < p ∧ agree p u v

def primePairs (S : Finset Ray) (W : ℕ) :=
  (univ : Finset (↥S × ↥S)).filter fun q => hasLarge W q.1.val q.2.val

def bigPairs (S : Finset Ray) (b : ℝ) :=
  (pairs S).filter fun p => b ≤ log (size p)

lemma smooth_residual (h : q ∈ pairs S) (u : q ∉ primePairs S W) : smooth W (size q) := by
  intro q hq
  obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp hq
  have m : q ≤ W := by
    by_contra! e
    exact u (mem_filter.mpr ⟨mem_univ _,pairs_mem h,q,qp,e,dvd_content.mp dv⟩)
  exact Nat.mem_primeFactors.mpr ⟨qp,qp.dvd_factorial.mpr m,Nat.factorial_ne_zero _⟩

theorem Chart.tail (s : Chart S H k)
    (wp : 0 < W) (ha : 0 ≤ t) (aw : t*log W ≤ 1/4) (b : ℝ) :
    ((bigPairs S b).card:ℝ) ≤ (primePairs S W).card +
      (budget k H S.card:ℝ)*exp (3-t*b) := by
  let T := bigPairs S b \ primePairs S W
  have cond (p) (hp : p ∈ T) : smooth W (size p) ∧ b ≤ log (size p) := by
    obtain ⟨z,v⟩ := mem_sdiff.mp hp
    obtain ⟨x,y⟩ := mem_filter.mp z
    exact ⟨smooth_residual x v,y⟩
  have sub : T ⊆ pairs S := sdiff_subset.trans (filter_subset ..)
  have tail := smooth_tail (fun _ q => s.pairs_nz q) (Nat.cast_nonneg _) s.domination
    wp ha aw sub cond
  have bound : (bigPairs S b).card ≤ (primePairs S W).card+T.card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro p hp
    by_cases v : p ∈ primePairs S W
    · exact mem_union_left _ v
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,v⟩)
  exact (show ((bigPairs S b).card:ℝ) ≤ (primePairs S W).card+(T.card:ℝ)
    by exact_mod_cast bound).trans (add_le_add_right tail _)


end GreenHeight
end

/- # Taking a slice of the homogeneous evaluation matrix -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open Matrix
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

def xy (a : Ray) : Cell := (a.x,a.y)

lemma read_eq (a : Ray) : readPt a = (a.z:ℝ)⁻¹ • pt (xy a) := by
  ext <;> simp [readPt,xy,pt,div_eq_inv_mul]

lemma slice_cap (s : Chart S H k) {V : Finset ↥S} {l : ℕ} (lp : 0 < l)
    (level : ∀ a ∈ V, a.val.z=l) : Capped ((V.image fun a => xy a.val).image pt) k := by
  let f (x : P) := (l:ℝ)⁻¹ • x
  have inj : Function.Injective f := smul_right_injective P (by positivity : (l:ℝ)⁻¹ ≠ 0)
  intro U sub p v col
  rw [← card_image_of_injective U inj]
  refine capped_of_green s.cap _ ?_ (f p) (f v) ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub hy)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨_,a.property,?_⟩
    rw [read_eq,level a ha]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht⟩ := col y hy
  exact ⟨t,by unfold f;rw [ht,smul_add,smul_comm (l:ℝ)⁻¹ t]⟩

def extra {d : ℕ} (j : Index d) := 2*d-(j.1.val+j.2.val)

lemma degree_sum (j : Index d) : j.1.val+j.2.val+extra j=2*d := by
  unfold extra
  omega

def power (d : ℕ) (a : Ray) (j : Index d) : ℤ :=
  powers d (xy a) j * (a.z:ℤ)^extra j

def rows (S : Finset Ray) (d : ℕ) (a : ↥S) (j : Index d) : ℝ := power d a.val j

def change (l : ℕ) (c : Index d → ℝ) (j : Index d) := (l:ℝ)^extra j * c j

lemma change_ne {l : ℕ} (lp : 0 < l) {c : Index d → ℝ} (nz : c ≠ 0) : change l c ≠ 0 := by
  intro e
  apply nz
  funext j
  have h : (l:ℝ)^extra j*c j=0 := congrFun e j
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

lemma row_slice (a : ↥S) (c : Index d → ℝ)
    {U : Finset Cell} {b : ↥U} (e : xy a.val=b.val) :
    rows S d a ⬝ᵥ c = row U d b ⬝ᵥ change a.val.z c := by
  apply sum_congr rfl
  intro i _
  simp [rows,GreenGrid.row,power,e,change,mul_assoc]

end GreenHeight
end

/- # A homogeneous hyperplane cuts few rows -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open Matrix
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}

lemma Chart.slice_thin (s : Chart S H k) (hr : 0 < r)
    {c : Index d → ℝ} (nz : c ≠ 0) {V : Finset ↥S} (l : ℕ)
    (level : ∀ a ∈ V, a.val.z=l) (v : ∀ a ∈ V, rows S d a ⬝ᵥ c=0) :
    V.card ≤ polyCost k H r (2*d) := by
  rcases V.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  have lp : 0 < l := (s.pos _ a.property).trans_eq (level _ ha)
  let U := V.image fun a => xy a.val
  have sub : U ⊆ range H ×ˢ range H := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (s.xlt _ b.property),mem_range.mpr (s.ylt _ b.property)⟩
  have b := row_thin sub (slice_cap s lp level) hr d _ (change_ne lp nz)
  apply le_trans _ b
  let f (z : ↥V) : ↥U := ⟨xy z.val.val,mem_image_of_mem _ z.property⟩
  rw [← card_attach]
  apply card_le_card_of_injOn f
  · intro z _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have q := row_slice z.val c (b:=f z) rfl
    rw [v _ z.property,level _ z.property] at q
    exact q.symm
  intro z _ w _ h
  apply Subtype.ext
  apply s.sub_inj
  have t : xy z.val.val = xy w.val.val := congrArg Subtype.val h
  dsimp only
  rw [read_eq,read_eq,level _ z.property,level _ w.property,t]

lemma Chart.thin (s : Chart S H k) (hr : 0 < r) (d : ℕ) :
    GreenGrid.thin (rows S d) (H*polyCost k H r (2*d)) := by
  intro c nz
  rw [← card_range H]
  conv_rhs => rhs; rw [card_range]
  apply part_le (f:=fun a : ↥S => a.val.z)
  · intro a _
    exact mem_range.mpr (s.zlt _ a.property)
  intro l _
  apply s.slice_thin hr nz l
  · exact fun _ h => (mem_filter.mp h).2
  exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2

end GreenHeight
end

/- # A common projective residue makes the homogeneous determinant vanish -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open Matrix
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {key : ↥S → ↥S → ℕ} {f : Index d → ↥S}

def sampleMat (f : Index d → ↥S) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of (fun i j => power d (f i).val j)

lemma det_nonzero (ok : f ∉ defective (rows S d)) : (sampleMat f).det ≠ 0 := by
  intro e
  apply ok
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have v := congrArg (Int.castRingHom ℝ) e
  rw [RingHom.map_det,map_zero] at v
  exact v

lemma Chart.small_entry (s : Chart S H k) (f : Index d → ↥S) (i j) :
    |sampleMat f i j| ≤ ((H+1:ℕ)^(2*d) : ℕ) := by
  let a := (f i).val
  have b : a.x^j.1.val*a.y^j.2.val*a.z^extra j ≤ (H+1)^(2*d) := by
    calc
      _ ≤ (H+1)^j.1.val * (H+1)^j.2.val * (H+1)^extra j := by
        have h := s.xlt _ (f i).property
        have g := s.ylt _ (f i).property
        have t := s.zlt _ (f i).property
        unfold a
        gcongr <;> omega
      _ = _ := by rw [← pow_add,← pow_add,degree_sum]
  change |(a.x:ℤ)^j.1.val*(a.y:ℤ)^j.2.val*(a.z:ℤ)^extra j| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast b

lemma proportional_rows {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
    {M : Matrix I I R} {i j : I} (ne : i ≠ j) {s : R} (e : M i=s • M j) :
    M.det=0 := by
  calc
    _ = (M.updateRow i (M i)).det := by simp
    _ = 0 := by rw [e,det_updateRow_smul,det_updateRow_eq_zero ne.symm,mul_zero]

lemma det_factor (s : Chart S H k) {i j : Index d} (ne : i ≠ j)
    (v : agree p (f i).val (f j).val) : (p:ℤ) ∣ (sampleMat f).det := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  change (Int.castRingHom (ZMod p)) (sampleMat f).det=0
  rw [RingHom.map_det]
  obtain ⟨t,x,y,z⟩ := proportional v (s.prim _ (f j).property)
  apply proportional_rows ne (s:=(t:ZMod p)^(2*d))
  funext u
  change (power d (f i).val u : ZMod p) = (t:ZMod p)^(2*d) * (power d (f j).val u : ZMod p)
  unfold power powers xy
  dsimp only
  rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_pow,
    (ZMod.intCast_eq_intCast_iff ..).mpr x,(ZMod.intCast_eq_intCast_iff ..).mpr y,
    (ZMod.intCast_eq_intCast_iff ..).mpr z]
  push_cast
  rw [← degree_sum u,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  ring

end GreenHeight
end

/- # Random sampling controls all pairs with a large prime in the minors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
variable {S M : Finset Ray} {H N k d r p W Q u j : ℕ} {a b c : Ray}
    {T U : Finset Triple} {A : Finset P}
variable {key : ↥S → ↥S → ℕ} {f : Index d → ↥S}

def tagged (S : Finset Ray) (W : ℕ) (key : ↥S → ↥S → ℕ) :=
  ∀ a b, key a b ≠ 0 → Nat.Prime (key a b) ∧ W < key a b ∧ agree (key a b) a.val b.val

lemma tagged.rule (h : tagged S W key) : respect key (meet S W) := by
  intro a b nz
  obtain ⟨_,lt,m⟩ := h a b nz
  exact ⟨⟨lt,m⟩,lt,m.flip⟩

lemma choose_prime (S : Finset Ray) (W : ℕ) :
    ∃ key : ↥S → ↥S → ℕ, tagged S W key ∧ positive key = primePairs S W := by
  let k (a b : ↥S) := if h : hasLarge W a.val b.val then h.2.choose else 0
  refine ⟨k,?_,?_⟩
  · intro a b nz
    by_cases h : hasLarge W a.val b.val
    · simp only [k,dif_pos h]
      exact h.2.choose_spec
    exact (nz (dif_neg h)).elim
  ext q
  simp only [positive,primePairs,mem_filter,mem_univ,true_and]
  by_cases h : hasLarge W q.1.val q.2.val
  · rw [iff_true_intro h]
    simp only [k,dif_pos h,iff_true]
    exact h.2.choose_spec.1.ne_zero
  simp [k,h]


lemma colors_le (s : Chart S H k) (h : tagged S W key) (ok : f ∉ defective (rows S d)) :
    (colors key f).card ≤ Fintype.card (Index d)*bits (Fintype.card (Index d)) ((H+1)^(2*d)) := by
  apply determinant_colors (s.small_entry f) (det_nonzero ok)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨ne,nz⟩ := seen_mem hq
  obtain ⟨pr,_,m⟩ := h (f q.1) (f q.2) nz
  exact ⟨pr,det_factor s ne m⟩

def primeBudget (k H r d W : ℕ) :=
  GreenGrid.loss (d^2) (2*(H^2/(W+1)+1)*k) (H*polyCost k H r (2*d))

theorem Chart.prime_pairs (s : Chart S H k)
    (hr : 0 < r) (hd : 2 ≤ d) (W : ℕ) :
    d^2 * (primePairs S W).card ≤
      2*primeBudget k H r d W*d^2*S.card + 2*(bitCost H d*2)*S.card^2 := by
  rcases S.eq_empty_or_nonempty with h|ne
  · have e : primePairs S W = ∅ := by
      ext t
      exact iff_of_false (fun _ => ((Finset.nonempty_iff_ne_empty.mp ⟨_,t.1.property⟩) h)) (notMem_empty _)
    simp [e]
  have _ : Nonempty ↥S := ne.to_subtype
  obtain ⟨q,h,e⟩ := choose_prime S W
  have count : Fintype.card (Index d)=d^2 := by simp [Index,sq]
  have b : 2 ≤ Fintype.card (Index d) := by rw [count]; nlinarith
  have z := sampling b h.rule (s.neighbor W) (singular_bound (s.thin hr d))
    (fun f hf => colors_le s h hf)
  rw [count,e,Fintype.card_coe] at z
  exact z


end GreenHeight
end

/- # A uniform tail bound for large contents at height H -/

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

lemma prime_budget_le (hk : 1 ≤ k) (hu : 1 ≤ u) (big : u^200 ≤ H) :
    u*primeBudget k H (u^50) (u^12) (u^100) ≤ 200*k*H^2 := by
  have p := curve_loss hk hu big
  have m : H ≤ H^2 := by simpa [sq] using Nat.mul_le_mul_right H (show 1 ≤ H from
    (Nat.one_le_pow _ _ hu).trans big)
  have q := column_loss (k:=k) hu (big.trans m)
  unfold primeBudget GreenGrid.loss
  linarith only [Nat.mul_le_mul_left H p,q,Nat.zero_le (k*H^2)]

lemma Chart.prime_rate (s : Chart S H k) (hk : 1 ≤ k) (hu : 2 ≤ u)
    (big : u^200 ≤ H) {B : ℕ} (small : Nat.clog 2 (H+1) ≤ B*u^10) :
    u*(primePairs S (u^100)).card ≤ (408+8*B)*k*H^2*S.card := by
  have pos : 1 ≤ u := by omega
  have d : 2 ≤ u^12 := hu.trans (by
    simpa using Nat.pow_le_pow_right pos (show 1 ≤ 12 by decide))
  have p := s.prime_pairs (by positivity : 0 < u^50) d (u^100)
  have b := bits_scaled pos small
  have m := prime_budget_le hk pos big
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (u^12)^2)
  linarith only [Nat.mul_le_mul_left u p,Nat.mul_le_mul_right (S.card^2) b,
    Nat.mul_le_mul_right ((u^12)^2*S.card) m,
    Nat.mul_le_mul_left ((2+2*B)*(u^12)^2*S.card) s.card]

lemma Chart.content_rate (s : Chart S H k) (hk : 1 ≤ k) (hj : 0 < j)
    (big : start k j ≤ H) (small : H < start k (j+1)) :
    2^j*(bigPairs S (log (reach j+1:ℝ))).card ≤ (516+8*factor k)*k*H^2*S.card := by
  let u := 2^j
  have hu : 2 ≤ u := by simpa [u] using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have a := s.tail (by positivity : 0 < u^100) (weight_nonneg j) (weight_small hj)
    (log (reach j+1:ℝ))
  have b : (u:ℝ)*(primePairs S (u^100)).card ≤
      (408+8*(factor k:ℝ))*k*(H:ℝ)^2*S.card := by
    exact_mod_cast s.prime_rate hk hu ((start_lower k j).trans big) (width_small small)
  have z : (u:ℝ)*exp (3-weight j * log (reach j+1:ℝ)) ≤ 27 := smooth_scale hj
  have c : (budget k H S.card:ℝ)=4*(k:ℝ)*(H:ℝ)^2*S.card := by simp [budget]
  rw [c] at a
  change u*_ ≤ _
  exact_mod_cast (show (u:ℝ)*(bigPairs S (log (reach j+1:ℝ))).card ≤
      (516+8*(factor k:ℝ))*k*(H:ℝ)^2*S.card by
    linarith only [b,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) u),
      mul_le_mul_of_nonneg_left z (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
        (sq_nonneg (H:ℝ))) (Nat.cast_nonneg S.card))])


end GreenHeight
end
