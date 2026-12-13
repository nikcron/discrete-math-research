import HeightLifts

/-! # Green 69 for marks of small rational height

Use arbitrary signed representatives, allowing different denominators
and common factors. Seven changes of coordinates put every triple in
a common positive chart with bounded height loss. For projective height
below H, the number of ordered collinear triples is at most
price k * H² * n / 2^j when H ≥ 2^(factor k * j^10). The same holds for
the ordered pairs in the exact statement of Green 69.
See rational_triples, rational_pairs, rational_obstruction, green_69_of_height.
-/

/- # Seven bounded changes of projective coordinates suffice -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {H k j i l N : ℕ} {a b c : ℤ} {x y z : P}
    {A B : Finset P} {T U : Finset Triple}

def coord (i : ℕ) (x : P) := 1 + (i:ℝ)*x.1 + (i:ℝ)^2*x.2
def mass (x : P) := |x.1|+|x.2|
def good (i : ℕ) (x : P) := mass x ≤ 60*|coord i x|
def bad (x : P) := (range 7).filter fun i => ¬ good i x

lemma good.nz (h : good i x) : coord i x ≠ 0 := by
  intro e
  unfold good mass at h
  rw [e,abs_zero,mul_zero] at h
  have a : x.1=0 := abs_eq_zero.mp (by linarith [abs_nonneg x.2,abs_nonneg x.1])
  have b : x.2=0 := abs_eq_zero.mp (by linarith [abs_nonneg x.2,abs_nonneg x.1])
  simp [coord,a,b] at e

lemma gap (ne : i ≠ j) : 1 ≤ |(i:ℝ)-j| := by
  rcases ne.lt_or_gt with lt|lt
  · have h : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
    linarith [neg_le_abs ((i:ℝ)-j)]
  have h : (j:ℝ)+1 ≤ i := by exact_mod_cast lt
  linarith [le_abs_self ((i:ℝ)-j)]

lemma cancel_gap (ne : i ≠ j) (t : ℝ) : |t| ≤ |((i:ℝ)-j)*t| := by
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (gap ne)

lemma bad_two (a : i ∈ bad x) (b : j ∈ bad x) (ne : i ≠ j) :
    60 * |x.1 + ((i:ℝ)+j)*x.2| < 2*mass x := by
  have e : 60*|coord i x| < mass x := lt_of_not_ge (mem_filter.mp a).2
  have f : 60*|coord j x| < mass x := lt_of_not_ge (mem_filter.mp b).2
  have p := cancel_gap ne (x.1+((i:ℝ)+j)*x.2)
  rw [show ((i:ℝ)-j)*(x.1+((i:ℝ)+j)*x.2)=coord i x-coord j x by unfold coord;ring] at p
  linarith only [e,f,p,abs_sub (coord i x) (coord j x)]

lemma few_bad (x : P) : (bad x).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,a,j,b,l,c,ij,il,jl⟩ := two_lt_card.mp h
  have p := bad_two a b ij
  have q := bad_two b c jl
  have g : 60*|x.2| < 4*mass x := by
    have d := cancel_gap il x.2
    have r := abs_sub (x.1+((i:ℝ)+j)*x.2) (x.1+((j:ℝ)+l)*x.2)
    rw [show (x.1+((i:ℝ)+j)*x.2)-(x.1+((j:ℝ)+l)*x.2)=((i:ℝ)-l)*x.2 by ring] at r
    linarith only [p,q,d,r]
  have z : (i:ℝ)+j ≤ 12 := by
    have s := mem_range.mp (mem_filter.mp a).1
    have t := mem_range.mp (mem_filter.mp b).1
    exact_mod_cast (show i+j ≤ 12 by omega)
  have f := abs_sub (x.1+((i:ℝ)+j)*x.2) (((i:ℝ)+j)*x.2)
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+j)] at f
  unfold mass at p g
  linarith only [p,g,f,mul_le_mul_of_nonneg_right z (abs_nonneg x.2),
    abs_nonneg x.2,abs_nonneg x.1]

lemma together (x y z : P) :
    ∃ i ∈ range 7, good i x ∧ good i y ∧ good i z := by
  have h : ¬ range 7 ⊆ bad x ∪ bad y ∪ bad z := by
    intro s
    have e := (card_le_card s).trans (card_union_le ..)
    rw [card_range] at e
    have := card_union_le (bad x) (bad y)
    have := few_bad x
    have := few_bad y
    have := few_bad z
    omega
  obtain ⟨i,p,q⟩ := not_subset.mp h
  simp [bad,p] at q
  exact ⟨i,p,q⟩

end GreenHeight
end

/- # A signed representative becomes nonnegative at bounded cost -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {H k j i l N : ℕ} {a b c : ℤ} {x y z : P}
    {A B : Finset P} {T U : Finset Triple}

/-- Height strictly below H. No common denominator or primitivity required. -/
def rational (H : ℕ) (x : P) :=
  ∃ a b c : ℤ, a.natAbs < H ∧ b.natAbs < H ∧ c.natAbs < H ∧ c ≠ 0 ∧
    x=((a:ℝ)/c,(b:ℝ)/c)

def move (i : ℕ) (x : P) : P := (x.1/coord i x + 60,x.2/coord i x + 60)
def den (i : ℕ) (a b c : ℤ) := c + i*a + (i:ℤ)^2*b

lemma den_lt (hi : i ∈ range 7) (ha : a.natAbs < H) (hb : b.natAbs < H)
    (hc : c.natAbs < H) : (den i a b c).natAbs < 43*H := by
  have t : i ≤ 6 := by have := mem_range.mp hi;omega
  have e : (i:ℤ).natAbs = i := Int.natAbs_natCast _
  have f : ((i:ℤ)*a).natAbs ≤ 6*H := by
    rw [Int.natAbs_mul,e]
    exact Nat.mul_le_mul t ha.le
  have g : ((i:ℤ)^2*b).natAbs ≤ 36*H := by
    rw [Int.natAbs_mul,Int.natAbs_pow,e]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left t 2) hb.le
  unfold den
  have m := Int.natAbs_add_le c (i*a)
  have n := Int.natAbs_add_le (c + i*a) ((i:ℤ)^2*b)
  omega

lemma shift_lt (ha : a.natAbs < H) (hb : b.natAbs < 43*H) :
    (a+60*b).natAbs < 2600*H := by
  have p := Int.natAbs_add_le a (60*b)
  rw [Int.natAbs_mul,show (60:ℤ).natAbs=60 from rfl] at p
  omega

lemma move_unit {t l : ℝ} (p : l ≠ 0) (h : |t| ≤ 60*|l|) : 0 ≤ t/l+60 := by
  have e : |t/l| ≤ 60 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr p)]
    exact h
  linarith only [(abs_le.mp e).1]

lemma positive_fraction (nz : b ≠ 0) (h : 0 ≤ (a:ℝ)/b+60) :
    ((a+60*b).natAbs:ℝ)/b.natAbs = (a:ℝ)/b+60 := by
  have e : (a:ℝ)/b+60 = ((a+60*b:ℤ):ℝ)/b := by
    push_cast
    field_simp
  rw [← abs_of_nonneg h,e,abs_div]
  have cast (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [cast,cast]

end GreenHeight
end

/- # Each good chart preserves incidences and costs a constant factor in height -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {H k j i l N : ℕ} {a b c : ℤ} {x y z : P}
    {A B : Finset P} {T U : Finset Triple}

lemma to_positive (hi : i ∈ range 7) (h : rational H x) (g : good i x) :
    possible (2600*H) (move i x) := by
  obtain ⟨a,b,c,ha,hb,hc,nc,e⟩ := h
  let d := den i a b c
  have p := g.nz
  have m : (d:ℝ)=c*coord i x := by rw [e];unfold d den coord;push_cast;field_simp
  have nd : d ≠ 0 := by
    intro z
    rw [z,Int.cast_zero] at m
    exact (mul_ne_zero (by exact_mod_cast nc) p) m.symm
  have size : d.natAbs < 43*H := den_lt hi ha hb hc
  have q : x.1/coord i x=(a:ℝ)/d := by
    rw [m,← div_div,e]
  have r : x.2/coord i x=(b:ℝ)/d := by
    rw [m,← div_div,e]
  refine ⟨⟨(a+60*d).natAbs,(b+60*d).natAbs,d.natAbs⟩,⟨shift_lt ha size,shift_lt hb size,
    by dsimp;omega,by dsimp;omega⟩,?_⟩
  have a' : 0 ≤ x.1/coord i x+60 :=
    move_unit p ((le_add_of_nonneg_right (abs_nonneg _)).trans g)
  have b' : 0 ≤ x.2/coord i x+60 :=
    move_unit p ((le_add_of_nonneg_left (abs_nonneg _)).trans g)
  rw [q] at a'
  rw [r] at b'
  simp only [move,readPt,q,r,positive_fraction nd a',positive_fraction nd b']

lemma good.inj (hx : good i x) (hy : good i y) (e : move i x=move i y) : x=y := by
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [move,add_left_inj] at a b
  have s := hx.nz
  have t := hy.nz
  rw [div_eq_div_iff s t] at a b
  have q : coord i x=coord i y := by
    have d : coord i y*(coord i x-1) = coord i x*(coord i y-1) := by
      conv_lhs => rhs;lhs;unfold coord
      conv_rhs => rhs;lhs;unfold coord
      linear_combination (i:ℝ)*a + (i:ℝ)^2*b
    linarith only [d]
  rw [q] at a b
  exact Prod.ext (mul_right_cancel₀ t a) (mul_right_cancel₀ t b)

end GreenHeight
end

/- # Transporting a capped family of points between good charts -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {H k j i l N : ℕ} {a b c : ℤ} {x y z : P}
    {A B : Finset P} {T U : Finset Triple}

lemma transport (a : good i x) (b : good i y) (c : good i z) :
    orient (move i x) (move i y) (move i z)=0 ↔ orient x y z=0 := by
  have p := a.nz
  have q := b.nz
  have r := c.nz
  have h : coord i x * coord i y * coord i z *
      orient (move i x) (move i y) (move i z) = orient x y z := by
    simp only [orient,move,OrchardRoots.Motion.wedge,Prod.fst_sub,Prod.snd_sub,add_sub_add_right_eq_sub]
    field_simp
    unfold coord
    ring
  rw [← h,mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero p q) r)]

def region (A : Finset P) (i : ℕ) := A.filter (good i)

lemma region_inj (A : Finset P) (i : ℕ) : Set.InjOn (move i) (↑(region A i)) :=
  fun _ a _ b e => good.inj (mem_filter.mp a).2 (mem_filter.mp b).2 e

lemma region_cap (cap : Green69.AtMostOnLine k A) (hk : 1 ≤ k) (i : ℕ) :
    Green69.AtMostOnLine k ((region A i).image (move i)) := by
  intro V sub col
  let L := (region A i).filter fun a => move i a ∈ V
  have g (a) (ha : a ∈ L) : good i a := (mem_filter.mp (mem_filter.mp ha).1).2
  have b : V.card ≤ L.card := by
    apply le_trans _ (card_image_le (s:=L) (f:=move i))
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hx⟩,rfl⟩
  apply b.trans
  by_cases sm : L.card ≤ 1
  · exact sm.trans hk
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge sm)
  apply capped_of_green cap _ ((filter_subset ..).trans (filter_subset ..)) x (y-x)
  intro z hz
  apply det_line ne
  exact (transport (g _ hx) (g _ hy) (g _ hz)).mp (orient_collinear col
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2)

lemma carry_third (hx : good i x) (hy : good i y) (hz : good i z)
    (ne : x ≠ y) (h : z ∈ line[ℝ,x,y]) :
    move i z ∈ line[ℝ,move i x,move i y] := by
  have q : move i x ≠ move i y := fun e => ne (hx.inj hy e)
  obtain ⟨t,f⟩ := det_line q ((transport hx hy hz).mpr (axis_zero h))
  rw [← vsub_vadd (move i z) (move i x),vadd_left_mem_affineSpan_pair]
  refine ⟨t,?_⟩
  rw [f]
  change t • (move i y-move i x) = move i x+t • (move i y-move i x)-move i x
  abel

end GreenHeight
end

/- # Moving all records using one of seven choices -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {H k j i l N : ℕ} {a b c : ℤ} {x y z : P}
    {A B : Finset P} {T U : Finset Triple}

def visible (T : Finset Triple) (i : ℕ) :=
  T.filter fun t => good i t.1 ∧ good i t.2.1 ∧ good i t.2.2

def mapTriple (i : ℕ) (t : Triple) := (move i t.1,move i t.2.1,move i t.2.2)

lemma visible_inj (T : Finset Triple) (i : ℕ) :
    Set.InjOn (mapTriple i) (↑(visible T i)) := by
  intro t ht u hu e
  obtain ⟨_,x,y,z⟩ := mem_filter.mp ht
  obtain ⟨_,a,b,c⟩ := mem_filter.mp hu
  simp only [mapTriple,Prod.mk.injEq] at e
  exact Prod.ext (x.inj a e.1) (Prod.ext (y.inj b e.2.1) (z.inj c e.2.2))

lemma visible_triples (h : triples A T) (i : ℕ) :
    triples ((region A i).image (move i)) ((visible T i).image (mapTriple i)) := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨f,x,y,z⟩ := mem_filter.mp ht
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := h _ f
  exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨a,x⟩),
    mem_image_of_mem _ (mem_filter.mpr ⟨b,y⟩),mem_image_of_mem _ (mem_filter.mpr ⟨c,z⟩),
    fun u => ab (x.inj y u),fun u => ac (x.inj z u),fun u => bc (y.inj z u),
    carry_third x y z ab e⟩

lemma cover (T : Finset Triple) : T.card ≤ ∑ i ∈ range 7, (visible T i).card := by
  apply le_trans _ (card_biUnion_le ..)
  apply card_le_card
  intro t ht
  obtain ⟨i,p,q⟩ := together t.1 t.2.1 t.2.2
  exact mem_biUnion.mpr ⟨i,p,mem_filter.mpr ⟨ht,q⟩⟩

lemma visible_bound (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples A T) (big : start k j ≤ H) (hi : i ∈ range 7) :
    2^j*(visible T i).card ≤ charge k*(2600*H)^2*A.card := by
  have p (x) (hx : x ∈ (region A i).image (move i)) : possible (2600*H) x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨t,u⟩ := mem_filter.mp ha
    exact to_positive hi (h _ t) u
  have b := positive_triples p (region_cap cap hk i) hk hj (visible_triples g i)
    (big.trans (Nat.le_mul_of_pos_left H (by decide)))
  rw [card_image_of_injOn (visible_inj T i)] at b
  exact b.trans (Nat.mul_le_mul_left _ (card_image_le.trans (card_filter_le ..)))

end GreenHeight
end

/- # Arbitrary signed coordinates with independent denominators -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {H k j i l N : ℕ} {a b c : ℤ} {x y z : P}
    {A B : Finset P} {T U : Finset Triple}

lemma rational_card (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) : A.card ≤ 7*((2600*H)^2*k) := by
  have b (i) (hi : i ∈ range 7) : (region A i).card ≤ (2600*H)^2*k := by
    rw [← card_image_of_injOn (region_inj A i)]
    apply height_card _ (region_cap cap hk i)
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨m,n⟩ := mem_filter.mp ha
    exact to_positive hi (h _ m) n
  have sub : A ⊆ (range 7).biUnion (region A) := by
    intro x hx
    obtain ⟨i,hi,g,_⟩ := together x x x
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,g⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le ..).trans
  simpa only [smul_eq_mul,card_range] using
    sum_le_card_nsmul (range 7) (fun i => (region A i).card) ((2600*H)^2*k) b

def price (k : ℕ) := 7*2600^2*charge k

/-- All signed rational points of height strictly below H are allowed,
with arbitrary denominators. The cap applies to ordinary real lines. -/
theorem rational_triples (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples A T) (big : start k j ≤ H) :
    2^j*T.card ≤ price k*H^2*A.card := by
  apply (Nat.mul_le_mul_left _ (cover T)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun i hi => visible_bound h cap hk hj g big hi)).trans
  rw [sum_const,card_range,smul_eq_mul]
  unfold price
  exact le_of_eq (by ring)

theorem rational_pairs (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (big : start k j ≤ H) :
    2^j*Green69.numPairsWithThird A ≤ price k*H^2*A.card := by
  obtain ⟨T,g,e⟩ := records A
  rw [← e]
  exact rational_triples h cap hk hj g big

theorem rational_lower (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (big : start k j ≤ H)
    {D : ℕ} (many : A.card^2 ≤ D*Green69.numPairsWithThird A) :
    2^j*A.card ≤ D*price k*H^2 := by
  by_cases ne : A.Nonempty
  · have g := rational_pairs h cap hk hj big
    apply Nat.le_of_mul_le_mul_right _ ne.card_pos
    linarith only [Nat.mul_le_mul_left (2^j) many,Nat.mul_le_mul_left D g]
  simp [not_nonempty_iff_eq_empty.mp ne]


end GreenHeight
end

/- # A necessary lower bound on projective height in Green’s problem -/

noncomputable section
open scoped Classical
open Finset

namespace GreenHeight

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenLattice
variable {H k j i l N : ℕ} {a b c : ℤ} {x y z : P}
    {A B : Finset P} {T U : Finset Triple}
variable {δ : ℝ}

theorem rational_obstruction (k L : ℕ) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ {A : Finset P} {H : ℕ}, (∀ x ∈ A, rational H x) →
      Green69.AtMostOnLine k A → H^2 ≤ L*A.card →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A → A.card ≤ M := by
  obtain ⟨D,mass⟩ := density_integer hd
  let j := D*price (k+1)*L+1
  have pos : 0 < j := Nat.succ_pos _
  have lt : D*price (k+1)*L < 2^j :=
    (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self (n:=j))
  refine ⟨7*((2600*start (k+1) j)^2*(k+1)),?_⟩
  intro A H s cap small many
  have cp : Green69.AtMostOnLine (k+1) A :=
    fun B sub h => (cap B sub h).trans (Nat.le_succ _)
  by_cases big : start (k+1) j ≤ H
  · have h := (rational_lower s cp (Nat.succ_pos _) pos big (mass _ _ many)).trans
      (Nat.mul_le_mul_left _ small)
    rw [← mul_assoc] at h
    by_cases ne : A.Nonempty
    · exact (lt.not_ge (Nat.le_of_mul_le_mul_right h ne.card_pos)).elim
    simp [not_nonempty_iff_eq_empty.mp ne]
  apply (rational_card s cp (Nat.succ_pos _)).trans
  have := le_of_not_ge big
  gcongr

theorem green_69_of_height (k L : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset P, Green69.AtMostOnLine k A →
      (∃ H, H^2 ≤ L*A.card ∧ ∀ x ∈ A, rational H x) →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ U ⊆ A, c*A.card ≤ U.card ∧ Green69.OnCubic U := by
  obtain ⟨M,h⟩ := rational_obstruction k L hd
  refine ⟨((M:ℝ)+1)⁻¹,by positivity,?_⟩
  rintro A cap ⟨H,small,s⟩ many
  have t : (A.card:ℝ) ≤ M := by exact_mod_cast h s cap small many
  apply small_capture
  rw [inv_mul_le_iff₀ (by positivity : 0 < (M:ℝ)+1),mul_one]
  linarith only [t]


end GreenHeight
end
