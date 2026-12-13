import RationalModel

/-! # Removing common prime factors from a rational drawing

Suppose the denominators are individually below 2^s. Call a prime
popular if it divides more than a fraction 1/s² of them. There are at
most s³ such primes. Multiply the translated ordinates by the product
of their s-th powers. After primitive reduction, no popular prime can
divide any denominator, so at most a fraction 1/s of all ordered pairs
have a common denominator prime.

See GreenAxis.clear_model and GreenAxis.Rare.exceptions. An AxisChart
has distinct column indices, primitive homogeneous coordinates, an
ordinary line cap and quantitatively rare denominator conflicts. The
normalization preserves all the selected records and cubic graph
transfer, with a bound on the new coordinates.
-/

/- # A small common multiplier to remove frequent denominator primes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {I : Type} {S : Finset I} {d : I → ℕ} {u p H N : ℕ} {x : I}

def multiples (S : Finset I) (d : I → ℕ) (p : ℕ) :=
  S.filter fun x => p ∣ d x

def popular (S : Finset I) (d : I → ℕ) (u : ℕ) :=
  (S.biUnion fun i => (d i).primeFactors).filter fun p =>
    S.card < u^2*(multiples S d p).card

def multiplier (S : Finset I) (d : I → ℕ) (u : ℕ) :=
  ∏ p ∈ popular S d u, p^u

def bounded (S : Finset I) (d : I → ℕ) (u : ℕ) :=
  ∀ x ∈ S, 0 < d x ∧ d x < 2^u

lemma bounded.count (h : bounded S d u) (hx : x ∈ S) :
    (d x).primeFactors.card ≤ u :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((GreenGrid.factor_bound _ (h x hx).1).trans (h x hx).2.le)

lemma popular_prime (e : p ∈ popular S d u) :
    Nat.Prime p ∧ ∃ x ∈ S, p ∣ d x := by
  obtain ⟨x,hx,f⟩ := mem_biUnion.mp (mem_filter.mp e).1
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp f
  exact ⟨a,x,hx,b⟩

lemma popular_cost (h : bounded S d u) :
    ∑ p ∈ popular S d u, (multiples S d p).card ≤ S.card*u := by
  let R (p : ℕ) (x : I) := p ∣ d x
  change (∑ p ∈ popular S d u, (S.bipartiteAbove R p).card) ≤ _
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  apply sum_le_card_nsmul
  intro x hx
  apply le_trans _ (h.count hx)
  apply card_le_card
  intro p hp
  obtain ⟨e,q⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(popular_prime e).1,q,(h x hx).1.ne'⟩

lemma popular_bound (h : bounded S d u) : (popular S d u).card ≤ u^3 := by
  rcases S.eq_empty_or_nonempty with z|s
  · simp [z,popular]
  have a := sum_le_sum (s:=popular S d u) (fun p hp =>
    (show S.card < u^2*(multiples S d p).card from (mem_filter.mp hp).2).le)
  rw [sum_const,smul_eq_mul,← mul_sum] at a
  apply Nat.le_of_mul_le_mul_right _ s.card_pos
  exact (a.trans (Nat.mul_le_mul_left _ (popular_cost h))).trans (le_of_eq (by ring))

lemma mult_pos (S : Finset I) (d : I → ℕ) (u : ℕ) : 0 < multiplier S d u :=
  prod_pos fun _ q => pow_pos (popular_prime q).1.pos _

lemma multiplier_size (h : bounded S d u) : multiplier S d u ≤ 2^(u^5) := by
  have b (p) (hp : p ∈ popular S d u) : p^u ≤ (2^u)^u := by
    obtain ⟨_,x,hx,e⟩ := popular_prime hp
    exact Nat.pow_le_pow_left ((Nat.le_of_dvd (h x hx).1 e).trans (h x hx).2.le) _
  apply (prod_le_pow_card _ _ _ b).trans
  apply le_trans (Nat.pow_le_pow_right (by positivity) (popular_bound h))
  rw [← pow_mul,← pow_mul]
  exact le_of_eq (by ring)

lemma frequent_cleared (h : bounded S d u) (hx : x ∈ S) (hp : Nat.Prime p)
    (dv : p ∣ d x) (many : S.card < u^2*(multiples S d p).card) :
    p^u ∣ multiplier S d u :=
  dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨x,hx,Nat.mem_primeFactors.mpr ⟨hp,dv,(h x hx).1.ne'⟩⟩,many⟩)

end GreenAxis
end

/- # Pair cost after clearing popular primes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {I : Type} {S : Finset I} {d : I → ℕ} {u p H N : ℕ} {x : I}

structure Rare (S : Finset I) (d : I → ℕ) (u : ℕ) : Prop where
  size : ∀ x ∈ S, 0 < d x ∧ (d x).primeFactors.card ≤ u
  cost : ∀ p, Nat.Prime p → u^2*(multiples S d p).card ≤ S.card

def shared (S : Finset I) (d : I → ℕ) (x : I) :=
  S.filter fun y => ¬ (d x).Coprime (d y)

lemma Rare.neighbors (h : Rare S d u) (hu : 0 < u) (hx : x ∈ S) :
    u*(shared S d x).card ≤ S.card := by
  have t : shared S d x ⊆ (d x).primeFactors.biUnion (multiples S d) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    obtain ⟨p,hp,r,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp b
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,r,(h.size x hx).1.ne'⟩,
      mem_filter.mpr ⟨a,e⟩⟩
  apply Nat.le_of_mul_le_mul_left _ hu
  rw [← mul_assoc,← sq]
  apply (Nat.mul_le_mul_left _ ((card_le_card t).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply le_trans _ (Nat.mul_le_mul_right S.card (h.size x hx).2)
  exact sum_le_card_nsmul _ _ _ (fun p hp => h.cost p (Nat.mem_primeFactors.mp hp).1)

def spoiled (S : Finset I) (d : I → ℕ) :=
  (S ×ˢ S).filter fun z => ¬ (d z.1).Coprime (d z.2)

lemma Rare.exceptions (h : Rare S d u) (hu : 0 < u) :
    u*(spoiled S d).card ≤ S.card^2 := by
  have sub : spoiled S d ⊆ S.biUnion fun x => (shared S d x).image (Prod.mk x) := by
    rintro ⟨x,y⟩ hy
    obtain ⟨e,g⟩ := mem_filter.mp hy
    obtain ⟨a,b⟩ := mem_product.mp e
    exact mem_biUnion.mpr ⟨x,a,mem_image.mpr ⟨y,mem_filter.mpr ⟨b,g⟩,rfl⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum,sq]
  apply sum_le_card_nsmul
  intro x hx
  exact (Nat.mul_le_mul_left _ card_image_le).trans (h.neighbors hu hx)

lemma Rare.image {J : Type} [DecidableEq J] {a : I → J} {z : J → ℕ}
    (h : Rare S (fun x => z (a x)) u) (inj : Set.InjOn a (↑S)) :
    Rare (S.image a) z u := by
  constructor
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact h.size x hx
  intro p hp
  rw [card_image_of_injOn inj]
  apply le_trans _ (h.cost p hp)
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_image_le (f:=a))
  apply card_le_card
  intro y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩,rfl⟩

end GreenAxis
end

/- # Primitive homogeneous coordinates have sparse denominator conflicts -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {I : Type} {S : Finset I} {d : I → ℕ} {u p H N : ℕ} {x : I}

open GreenHeight
variable {a : Ray} {i m b E : ℕ} {r : I → Ray}

lemma unit_ordinate (v : primitive a) (e : a.x=i*a.z) : a.z.Coprime a.y := by
  apply Nat.coprime_of_dvd'
  intro p _ z y
  obtain ⟨l,m,n,g⟩ := v
  have x : p ∣ a.x := e ▸ dvd_mul_of_dvd_right z i
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_one,← g]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr x) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr y) _))
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr z) _)

lemma remnant_dvd (cop : a.z.Coprime a.y) (e : a.y*m=E*b*a.z) : a.z ∣ m :=
  cop.dvd_of_dvd_mul_left (e.symm ▸ (dvd_mul_left a.z (E*b)))

lemma impossible_survivor (hp : Nat.Prime p) (cop : a.z.Coprime a.y) (e : a.y*m=E*b*a.z)
    (z : p ∣ a.z) (clear : p^u ∣ E) (pos : 0 < m) (sm : m < 2^u) : False := by
  have c := cop.coprime_dvd_left z
  have dv : p^u ∣ a.y*m := by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left clear _) _
  exact sm.not_ge ((Nat.pow_le_pow_left hp.two_le u).trans
    (Nat.le_of_dvd pos ((c.pow_left u).dvd_of_dvd_mul_left dv)))

theorem reduced_rare (h : bounded S d u)
    (cop : ∀ x ∈ S, (r x).z.Coprime (r x).y)
    (pos : ∀ x ∈ S, 0 < (r x).z)
    (eq : ∀ x ∈ S, ∃ b, (r x).y*d x=multiplier S d u*b*(r x).z) :
    Rare S (fun x => (r x).z) u := by
  have dv (x) (hx : x ∈ S) : (r x).z ∣ d x := by
    obtain ⟨b,e⟩ := eq _ hx
    exact remnant_dvd (cop _ hx) e
  constructor
  · intro x hx
    exact ⟨pos x hx,(card_le_card (Nat.primeFactors_mono (dv x hx) (h x hx).1.ne')).trans
      (h.count hx)⟩
  intro p hp
  by_contra! many
  have sub : multiples S (fun x => (r x).z) p ⊆ multiples S d p := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,b.trans (dv _ a)⟩
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt many))
  obtain ⟨a,z⟩ := mem_filter.mp hx
  obtain ⟨b,e⟩ := eq x a
  exact impossible_survivor hp (cop x a) e z (frequent_cleared h a hp (z.trans (dv _ a))
    (many.trans_le (Nat.mul_le_mul_left _ (card_le_card sub)))) (h x a).1 (h x a).2

end GreenAxis
end

/- # Translating the rational ordinates into nonnegative fractions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

open GreenHeight (Ray readPt Chart represents primitive)
variable {R s E : ℕ} {d q : P → ℕ} {r : P → Ray} {V : Finset Ray}

structure Positive (S : Finset P) (R : ℕ) (d q : P → ℕ) : Prop where
  pos : ∀ x ∈ S, 0 < d x
  den : ∀ x ∈ S, d x ≤ R
  num : ∀ x ∈ S, q x ≤ R*R+R
  eq : ∀ x ∈ S, (d x:ℝ)*(x.2+R) = q x

lemma positive_den {m b : ℤ} {y : ℝ} (e : (m:ℝ)*y=b) (h : b.natAbs ≤ R) :
    ∃ c : ℤ, c.natAbs ≤ R ∧ (m.natAbs:ℝ)*y=c := by
  rcases le_or_gt 0 m with p|p
  · have u : (m.natAbs:ℝ) = m := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg p]
    exact ⟨b,h,u.symm ▸ e⟩
  have t : (m.natAbs:ℤ) = -m := by omega
  have u : (m.natAbs:ℝ) = -m := by rw [← Int.cast_natCast,t,Int.cast_neg]
  exact ⟨-b,by simpa using h, by rw [u,neg_mul,e,Int.cast_neg]⟩

lemma positive_num {m : ℕ} {c : ℤ} {y : ℝ} (e : (m:ℝ)*y=c) (p : 0 < m)
    (b : m ≤ R) (h : c.natAbs ≤ R) :
    ∃ v : ℕ, v ≤ R*R+R ∧ (m:ℝ)*(y+R)=v := by
  have a : R ≤ m*R := Nat.le_mul_of_pos_left _ p
  have l : m*R ≤ R*R := Nat.mul_le_mul_right _ b
  let v : ℕ := ((m:ℤ)*R+c).toNat
  have vo : (v:ℤ)=(m:ℤ)*R+c := by
    unfold v
    rw [← Nat.cast_mul]
    omega
  refine ⟨v,?_,?_⟩
  · rw [← Nat.cast_mul] at vo
    omega
  have v' : (v:ℝ)=(m:ℝ)*R+c := by exact_mod_cast vo
  rw [mul_add,e,v',add_comm]

lemma smallModel.positive (g : smallModel S R Prod.snd) : ∃ d q, Positive S R d q := by
  have a (x) (hx : x ∈ S) : ∃ m v : ℕ, 0 < m ∧ m ≤ R ∧ v ≤ R*R+R ∧
      (m:ℝ)*(x.2+R)=v := by
    obtain ⟨m,b,ne,dm,bc,e⟩ := g x hx
    obtain ⟨c,h,t⟩ := positive_den e bc
    obtain ⟨v,l,f⟩ := positive_num t (Int.natAbs_pos.mpr ne) dm h
    exact ⟨_,v,Int.natAbs_pos.mpr ne,dm,l,f⟩
  choose! d q pos den num eq using a
  exact ⟨d,q,pos,den,num,eq⟩

lemma Positive.bounded (g : Positive S R d q) (e : R < 2^s) : bounded S d s :=
  fun x hx => ⟨g.pos x hx,(g.den x hx).trans_lt e⟩

def rescale (E R : ℕ) (x : P) := (E:ℝ)*(x.2+R)
def liftBound (N R s : ℕ) := N*R+2^(s^5)*(R*R+R)+R+1

lemma Positive.possible (g : Positive S R d q) (col : Columns S N f) (h : E ≤ 2^(s^5))
    (hx : x ∈ S) : GreenHeight.possible (liftBound N R s) (replaceY (rescale E R) x) := by
  have a := Nat.mul_le_mul (col.bound _ hx).le (g.den _ hx)
  have b := Nat.mul_le_mul h (g.num _ hx)
  have c := g.den _ hx
  have p := g.pos _ hx
  refine ⟨⟨f x*d x,E*q x,d x⟩,⟨?_,?_,?_,p⟩,?_⟩
  · dsimp [liftBound];omega
  · dsimp [liftBound];omega
  · dsimp [liftBound];omega
  apply Prod.ext
  · simp [readPt,replaceY,col.coord _ hx,p.ne']
  simp only [readPt,replaceY,rescale,Nat.cast_mul]
  rw [← g.eq x hx]
  field_simp

end GreenAxis
end

/- # Transporting triples and cubic graphs under normalization -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

open GreenHeight (Ray readPt Chart represents primitive)
variable {R s E : ℕ} {d q : P → ℕ} {r : P → Ray} {V : Finset Ray}
variable {F : P → P}

structure Transfer (A : Finset P) (F : P → P) : Prop where
  inj : Set.InjOn F (↑A)
  det : ∀ {x y z}, x ∈ A → y ∈ A → z ∈ A →
    (orient (F x) (F y) (F z)=0 ↔ orient x y z=0)

def byMap (F : P → P) (t : Triple) : Triple := (F t.1,F t.2.1,F t.2.2)

lemma Transfer.record_inj (h : Transfer A F) (p : triples A T) :
    Set.InjOn (byMap F) (↑T) := by
  intro u hu v hv e
  obtain ⟨x,y,z,_⟩ := p _ hu
  obtain ⟨l,m,r,_⟩ := p _ hv
  have a := h.inj
  exact Prod.ext (a x l (congrArg Prod.fst e))
    (Prod.ext (a y m (congrArg (fun t : Triple => t.2.1) e))
      (a z r (congrArg (fun t : Triple => t.2.2) e)))

lemma Transfer.cap (h : Transfer A F)
    (cap : Green69.AtMostOnLine k A) (hk : 1 ≤ k) :
    Green69.AtMostOnLine k (A.image F) := by
  intro V sub col
  let L := A.filter fun a => F a ∈ V
  have b : V.card ≤ L.card := by
    apply le_trans _ (card_image_le (s:=L) (f:=F))
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hx⟩,rfl⟩
  apply b.trans
  by_cases sm : L.card ≤ 1
  · exact sm.trans hk
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge sm)
  apply capped_of_green cap L (filter_subset ..) x (y-x)
  intro z hz
  apply det_line ne
  exact (h.det (mem_filter.mp hx).1 (mem_filter.mp hy).1
    (mem_filter.mp hz).1).mp (orient_collinear col (mem_filter.mp hx).2
      (mem_filter.mp hy).2 (mem_filter.mp hz).2)

lemma Transfer.triples (h : Transfer A F)
    (q : triples A T) : GreenRecords.triples (A.image F) (T.image (byMap F)) := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨x,y,z,xy,xz,yz,col⟩ := q _ ht
  have a : F t.1 ≠ F t.2.1 := fun e => xy (h.inj x y e)
  refine ⟨mem_image_of_mem _ x,mem_image_of_mem _ y,mem_image_of_mem _ z,
    a,fun e => xz (h.inj x z e),fun e => yz (h.inj y z e),?_⟩
  obtain ⟨r,e⟩ := det_line a ((h.det x y z).mpr (axis_zero col))
  change F t.2.2 ∈ line[ℝ,F t.1,F t.2.1]
  rw [e]
  exact affine_mem ..

lemma scale_transfer (col : Columns S N f) (pos : 0 < E) (R : ℕ) :
    Transfer S (replaceY (rescale E R)) := by
  refine ⟨col.inject _,?_⟩
  intro x y z _ _ _
  let M := replaceY (rescale E R)
  have e : orient (M x) (M y) (M z) = (E:ℝ)*orient x y z := by
    simp only [orient,OrchardRoots.Motion.wedge,M,replaceY,rescale,Prod.fst_sub,Prod.snd_sub]
    ring
  change orient (M x) (M y) (M z) = 0 ↔ _
  rw [e,mul_eq_zero,or_iff_right (by positivity : (E:ℝ) ≠ 0)]

lemma scale_graph (pos : 0 < E) (h : polygraph (S.image (replaceY (rescale E R)))) :
    polygraph S := by
  obtain ⟨c,h⟩ := h
  refine ⟨fun i => c i/E - (if i=0 then (R:ℝ) else 0),?_⟩
  intro x hx
  have p := h _ (mem_image_of_mem _ hx)
  simp only [replaceY,rescale] at p
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true,Fin.val_zero,pow_zero,mul_one,div_mul_eq_mul_div,← sum_div]
  rw [← p]
  field_simp
  ring

lemma returns.rescale (ret : returns A S) (col : Columns S N f) (pos : 0 < E) (R : ℕ) :
    returns A (S.image (replaceY (GreenAxis.rescale E R))) := by
  intro W sub h g
  let F := replaceY (GreenAxis.rescale E R)
  let Z := S.filter fun x => F x ∈ W
  have z : Z ⊆ S := filter_subset ..
  have r : Z.image F=W := by
    ext x
    refine ⟨fun hx => ?_,fun hx => ?_⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hu).2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have a : Z.card=W.card :=
    (card_image_of_injOn ((col.mono z).inject _)).symm.trans (congrArg Finset.card r)
  have p : polygraph (Z.image F) := by rwa [r]
  obtain ⟨X,s,b,c⟩ := ret Z z (by rwa [a]) (scale_graph pos p)
  exact ⟨X,s,b.trans a,c⟩

end GreenAxis
end

/- # Realizing a primitive chart with few common denominator primes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

open GreenHeight (Ray readPt Chart represents primitive)
variable {R s E : ℕ} {d q : P → ℕ} {r : P → Ray} {V : Finset Ray}

lemma nat_abscissa {a : Ray} {i : ℕ} (p : 0 < a.z) (h : (i:ℝ) = (readPt a).1) :
    a.x = i*a.z := by
  change (i:ℝ) = (a.x:ℝ)/a.z at h
  exact_mod_cast ((eq_div_iff (by positivity)).mp h).symm

lemma Positive.relation (g : Positive S R d q) (hx : x ∈ S) {a : Ray}
    (p : 0 < a.z) (e : readPt a=replaceY (rescale E R) x) :
    a.y*d x=E*q x*a.z := by
  have t := congrArg Prod.snd e
  change (a.y:ℝ)/a.z=(E:ℝ)*(x.2+R) at t
  have b := (div_eq_iff (by positivity)).mp t
  apply Nat.cast_injective (R:=ℝ)
  simp only [Nat.cast_mul]
  rw [b,← g.eq x hx]
  ring

lemma Positive.lift (g : Positive S R d q) (col : Columns S N f) (small : R < 2^s)
    (cap : Green69.AtMostOnLine k S) (hk : 0 < k) :
    ∃ V, Chart V (liftBound N R s) k ∧ Rare V Ray.z s ∧ V.card=S.card ∧
      V.image readPt = S.image (replaceY (rescale (multiplier S d s) R)) := by
  have bd := g.bounded small
  let E := multiplier S d s
  let F := replaceY (rescale E R)
  have pe : 0 < E := mult_pos ..
  have tr : Transfer S F := scale_transfer col pe R
  let H := liftBound N R s
  have pick (x) (hx : x ∈ S) : ∃ a : Ray, represents H a ∧ primitive a ∧ readPt a=F x := by
    obtain ⟨a,ok,e⟩ := g.possible col (multiplier_size bd) hx
    obtain ⟨b,h,u,t⟩ := GreenHeight.remove_common ok
    exact ⟨b,h,u,t.trans e⟩
  have _ : Nonempty Ray := ⟨GreenHeight.base⟩
  choose! r valid pr e using pick
  have eq : (S.image r).image readPt = S.image F := by
    rw [image_image]
    exact image_congr (show ∀ x ∈ S, (readPt ∘ r) x = F x from e)
  have inj : Set.InjOn r (↑S) := by
    intro x hx y hy a
    exact tr.inj hx hy ((e x hx).symm.trans ((congrArg readPt a).trans (e y hy)))
  have ok (a) (ha : a ∈ S.image r) : represents H a ∧ primitive a := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨valid _ hx,pr _ hx⟩
  refine ⟨S.image r,⟨fun _ ha => (ok _ ha).1.1,fun _ ha => (ok _ ha).1.2.1,
    fun _ ha => (ok _ ha).1.2.2.1,fun _ ha => (ok _ ha).1.2.2.2,
    fun _ ha => (ok _ ha).2,?_,by rw [eq]; exact tr.cap cap hk⟩,
    Rare.image (z:=Ray.z) ?_ inj,card_image_of_injOn inj,eq⟩
  · intro a ha b hb ab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact congrArg r (tr.inj hx hy ((e x hx).symm.trans (ab.trans (e y hy))))
  have pos (x) (hx : x ∈ S) : 0 < (r x).z := (valid x hx).2.2.2
  apply reduced_rare (r:=r) bd _ pos
  · intro x hx
    exact ⟨q x,g.relation hx (pos _ hx) (e x hx)⟩
  intro x hx
  apply unit_ordinate (pr x hx) (nat_abscissa (i:=f x) (pos x hx) _)
  rw [e x hx]
  exact col.coord x hx

def indexX (x : P) := ⌊x.1⌋₊

structure AxisChart (V : Finset Ray) (H k N s : ℕ) : Prop extends Chart V H k, Rare V Ray.z s where
  col : Columns (V.image readPt) N indexX

/-- Rational ordinates are allowed to have different denominators. A single affine
change makes conflicts between the resulting primitive denominators sparse. -/
theorem clear_model (col : Columns S N f) (cap : Green69.AtMostOnLine k S) (hk : 0 < k)
    (tr : triples S T) (ret : returns A S) (small : R < 2^s) (m : smallModel S R Prod.snd) :
    ∃ V U, AxisChart V (liftBound N R s) k N s ∧ V.card=S.card ∧ U.card=T.card ∧
      triples (V.image readPt) U ∧ returns A (V.image readPt) := by
  obtain ⟨d,q,g⟩ := m.positive
  obtain ⟨V,h,w,b,e⟩ := g.lift col small cap hk
  let E := multiplier S d s
  have p : 0 < E := mult_pos ..
  have t := scale_transfer col p R
  refine ⟨V,T.image (byMap (replaceY (rescale E R))),⟨h,w,?_⟩,b,
    card_image_of_injOn (t.record_inj tr),?_,?_⟩
  · rw [e]
    exact replace_columns col _
  · rw [e]
    exact t.triples tr
  rw [e]
  exact ret.rescale col p R

end GreenAxis
end
