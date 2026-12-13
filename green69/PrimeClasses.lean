import MiddleSigns

/-! # A sum of powers of residue class sizes

One step towards retaining the additive-energy exponent in the
arithmetic case of Green 69. Work on a clique for a divisor d.
Partition into classes for each new divisor d*p, where p is a prime
in a given interval and may already divide d. Ignore singletons.
For the small classes the label assigned to a pair records just one
of its primes. Sampling can then bound the size of the union. To
return to a sum, observe that each distinct pair appears at most
as many times as it has distinct prime divisors. This multiplicity
bound on its own suffices for the large classes.

The conclusion Space.cost holds under the abstract sampling
hypothesis Detect. It will be applied to integer grids and to
primitive projective points, using the earlier determinant bounds.
-/

/- # Divisor classes in a finite set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}

def together (g : α → α → ℕ) (d : ℕ) (T : Finset α) :=
  ∀ x ∈ T, ∀ y ∈ T, d ∣ g x y

/-- All distinct pairs have positive content with at most L prime
divisors. Agreement modulo d is transitive, and a class containing at
least two marks has at most B/d marks. -/
structure Space (S : Finset α) (g : α → α → ℕ) (L B : ℕ) : Prop where
  diag : ∀ x ∈ S, g x x = 0
  nz : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x y ≠ 0
  count : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (g x y).primeFactors.card ≤ L
  joint : ∀ d : ℕ, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d ∣ g x z → d ∣ g y z → d ∣ g x y
  cap : ∀ d : ℕ, 0 < d → ∀ T ⊆ S, 2 ≤ T.card → together g d T → d*T.card ≤ B

omit [DecidableEq α] in
lemma Space.mono (s : Space S g L B) (t : T ⊆ S) : Space T g L B where
  diag x hx := s.diag x (t hx)
  nz x hx y hy := s.nz x (t hx) y (t hy)
  count x hx y hy := s.count x (t hx) y (t hy)
  joint d x hx y hy z hz := s.joint d x (t hx) y (t hy) z (t hz)
  cap d dp V h := s.cap d dp V (h.trans t)

def cl (S : Finset α) (g : α → α → ℕ) (d : ℕ) (y : α) :=
  S.filter fun x => d ∣ g x y

omit [DecidableEq α] in
lemma Space.self (s : Space S g L B) (hx : x ∈ S) (d : ℕ) : x ∈ cl S g d x :=
  mem_filter.mpr ⟨hx,by rw [s.diag x hx];exact dvd_zero _⟩

omit [DecidableEq α] in
lemma Space.same (s : Space S g L B) (hz : z ∈ S) : together g d (cl S g d z) := by
  intro x hx y hy
  exact s.joint d x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z hz
    (mem_filter.mp hx).2 (mem_filter.mp hy).2

omit [DecidableEq α] in
lemma Space.recenter (s : Space S g L B) (hz : z ∈ S) (hx : x ∈ cl S g d z) :
    cl S g d z = cl S g d x := by
  have xs : x ∈ S := (mem_filter.mp hx).1
  have h : z ∈ cl S g d x := mem_filter.mpr ⟨hz,s.same hz z (s.self hz d) x hx⟩
  exact Subset.antisymm
    (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,s.same hz y hy x hx⟩)
    (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,s.same xs y hy z h⟩)

def cells (S : Finset α) (g : α → α → ℕ) (d : ℕ) (P : Finset ℕ) :=
  ((P ×ˢ S).image fun t => (t.1,cl S g (d*t.1) t.2)).filter fun a => 2 ≤ a.2.card

lemma cells_mem (h : a ∈ cells S g d P) :
    a.1 ∈ P ∧ a.2 ⊆ S ∧ 2 ≤ a.2.card ∧ ∃ x ∈ S, a.2 = cl S g (d*a.1) x := by
  obtain ⟨q,sz⟩ := mem_filter.mp h
  obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp q
  exact ⟨(mem_product.mp hp).1,filter_subset ..,sz,x,(mem_product.mp hp).2,rfl⟩

lemma Space.cell (s : Space S g L B) (h : a ∈ cells S g d P) :
    together g (d*a.1) a.2 := by
  obtain ⟨x,hx,e⟩ := (cells_mem h).2.2.2
  rw [e]
  exact s.same hx

lemma Space.at_mark (s : Space S g L B) (h : a ∈ cells S g d P) (hx : x ∈ a.2) :
    a.2 = cl S g (d*a.1) x := by
  obtain ⟨y,hy,e⟩ := (cells_mem h).2.2.2
  rw [e] at hx ⊢
  exact s.recenter hy hx

lemma Space.unique (s : Space S g L B) (h : a ∈ cells S g d P) (k : b ∈ cells S g d P)
    (hx : x ∈ a.2) (hy : x ∈ b.2) (e : a.1=b.1) : a=b := by
  apply Prod.ext e
  rw [s.at_mark h hx,s.at_mark k hy,e]

lemma Space.found (s : Space S g L B) (hp : p ∈ P)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (dv : d*p ∣ g x y) :
    ∃ a ∈ cells S g d P, a.1=p ∧ (x,y) ∈ a.2.offDiag := by
  have l : x ∈ cl S g (d*p) y := mem_filter.mpr ⟨hx,dv⟩
  have m := s.self hy (d*p)
  refine ⟨(p,cl S g (d*p) y),mem_filter.mpr ⟨mem_image.mpr
    ⟨(p,y),mem_product.mpr ⟨hp,hy⟩,rfl⟩,?_⟩,rfl,mem_offDiag.mpr ⟨l,m,ne⟩⟩
  exact Finset.one_lt_card.mpr ⟨x,l,y,m,ne⟩

end GreenContent
end

/- # Two bounds on total class sizes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}

lemma load_bound {I Y : Type} [DecidableEq Y] (R : Finset I) (V : Finset Y)
    (f : I → Finset Y) (sub : ∀ a ∈ R, f a ⊆ V)
    (bound : ∀ x ∈ V, (R.filter fun a => x ∈ f a).card ≤ L) :
    ∑ a ∈ R, (f a).card ≤ V.card*L := by
  let rel (a : I) (x : Y) := x ∈ f a
  have eq (a : I) (h : a ∈ R) : (f a).card=(V.bipartiteAbove rel a).card := by
    congr 1
    ext x
    exact ⟨fun h' => mem_filter.mpr ⟨sub _ h h',h'⟩,
      fun h' => (mem_filter.mp h').2⟩
  rw [sum_congr rfl eq,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  exact sum_le_card_nsmul _ _ _ bound

lemma Space.first (s : Space S g L B) (h : F ⊆ cells S g d P) :
    ∑ a ∈ F, a.2.card ≤ S.card*P.card := by
  apply load_bound _ _ (fun a => a.2) (fun _ q => (cells_mem (h q)).2.1)
  intro x _
  refine card_le_card_of_injOn Prod.fst (fun a u => (cells_mem (h (mem_filter.mp u).1)).1) ?_
  exact fun _ u _ w => s.unique (h (mem_filter.mp u).1) (h (mem_filter.mp w).1)
    (mem_filter.mp u).2 (mem_filter.mp w).2

def links (F : Finset (ℕ × Finset α)) := F.biUnion fun a => a.2.offDiag

lemma link_sub (h : F ⊆ cells S g d P) : links F ⊆ S.offDiag := by
  intro t ht
  obtain ⟨a,ha,w⟩ := mem_biUnion.mp ht
  obtain ⟨x,y,nz⟩ := mem_offDiag.mp w
  have sub := (cells_mem (h ha)).2.1
  exact mem_offDiag.mpr ⟨sub x,sub y,nz⟩

lemma link_bound (h : F ⊆ cells S g d P) : (links F).card ≤ S.card^2 := by
  apply (card_le_card (link_sub h)).trans
  rw [offDiag_card,sq]
  exact Nat.sub_le ..

lemma Space.visits (s : Space S g L B) (h : F ⊆ cells S g d P)
    (pp : ∀ p ∈ P, Nat.Prime p) :
    ∑ a ∈ F, a.2.offDiag.card ≤ (links F).card*L := by
  apply load_bound F _ (fun a => a.2.offDiag) (fun a ha _ hx => mem_biUnion.mpr ⟨a,ha,hx⟩)
  intro t ht
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp (link_sub h ht)
  apply le_trans _ (s.count _ hx _ hy ne)
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    obtain ⟨u,v⟩ := mem_filter.mp ha
    obtain ⟨x,y,_⟩ := mem_offDiag.mp v
    exact Nat.mem_primeFactors.mpr ⟨pp _ (cells_mem (h u)).1,
      dvd_trans (dvd_mul_left _ d) (s.cell (h u) _ x _ y),s.nz _ hx _ hy ne⟩
  exact fun _ u _ w => s.unique (h (mem_filter.mp u).1) (h (mem_filter.mp w).1)
    (mem_offDiag.mp (mem_filter.mp u).2).1 (mem_offDiag.mp (mem_filter.mp w).2).1

lemma Space.second (s : Space S g L B) (h : F ⊆ cells S g d P)
    (pp : ∀ p ∈ P, Nat.Prime p) :
    ∑ a ∈ F, a.2.card^2 ≤ 2*((links F).card*L) := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (s.visits h pp))
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have c := (cells_mem (h ha)).2.2.1
  rw [offDiag_card,sq]
  have z := Nat.mul_le_mul_left a.2.card c
  omega

end GreenContent
end

/- # Selecting one prime for each pair in a small class -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}
open GreenGrid (positive respect neighborBound)

/-- A sampling estimate for a single set. Only pairs with a label
different from zero are counted. The allowed relation may demand
more than congruence modulo the label. -/
def Detect (S : Finset α) (g : α → α → ℕ) (v : ℕ) :=
  ∀ (key : ↥S → ↥S → ℕ) (R : ℕ → ↥S → ↥S → Prop),
    (∀ x y, key x y ≠ 0 → Nat.Prime (key x y) ∧ key x y ∣ g x.val y.val) →
    respect key R → neighborBound ↥S R (S.card/v^200) →
    v^16*(positive key).card ≤ S.card^2

def Small (n v : ℕ) (a : ℕ × Finset α) := v^200*a.2.card ≤ n

def joined (F : Finset (ℕ × Finset α)) (p : ℕ) (x y : α) :=
  ∃ a ∈ F, a.1=p ∧ x ∈ a.2 ∧ y ∈ a.2

lemma Space.thin (s : Space S g L B) (h : F ⊆ cells S g d P)
    (tiny : ∀ a ∈ F, Small S.card v a) (vp : 0 < v) :
    neighborBound ↥S (fun p x y => joined F p x.val y.val) (S.card/v^200) := by
  intro p _ y
  let V := univ.filter fun x : ↥S => joined F p x.val y.val
  change V.card ≤ _
  rcases V.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨a,ha,pe,_,hy⟩ := (mem_filter.mp hx).2
  have b : a.2.card ≤ S.card/v^200 := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm];exact tiny a ha)
  apply le_trans _ b
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ => Subtype.ext)
  intro z hz
  obtain ⟨c,hc,cp,hz',yc⟩ := (mem_filter.mp hz).2
  have eq := s.unique (h hc) (h ha) yc hy (cp.trans pe.symm)
  exact eq ▸ hz'

lemma Space.light (s : Space S g L B) (h : F ⊆ cells S g d P)
    (pp : ∀ p ∈ P, Nat.Prime p) (tiny : ∀ a ∈ F, Small S.card v a)
    (vp : 0 < v) (det : Detect S g v) :
    v^16*(links F).card ≤ S.card^2 := by
  let K (x y : ↥S) (q : (x.val,y.val) ∈ links F) := (mem_biUnion.mp q).choose
  let key (x y : ↥S) := if q : (x.val,y.val) ∈ links F then (K x y q).1 else 0
  have mark (x y : ↥S) (q : (x.val,y.val) ∈ links F) :
      K x y q ∈ F ∧ (x.val,y.val) ∈ (K x y q).2.offDiag :=
    (mem_biUnion.mp q).choose_spec
  have info (x y : ↥S) (nz : key x y ≠ 0) : ∃ a ∈ F, a.1=key x y ∧
      (x.val,y.val) ∈ a.2.offDiag := by
    by_cases q : (x.val,y.val) ∈ links F
    · exact ⟨_,(mark x y q).1,by simp only [key,dif_pos q],(mark x y q).2⟩
    exact (nz (dif_neg q)).elim
  have pr (x y : ↥S) (nz : key x y ≠ 0) :
      Nat.Prime (key x y) ∧ key x y ∣ g x.val y.val := by
    obtain ⟨a,ha,e,w⟩ := info x y nz
    obtain ⟨m,n,_⟩ := mem_offDiag.mp w
    rw [← e]
    exact ⟨pp _ (cells_mem (h ha)).1,dvd_trans (dvd_mul_left _ d) (s.cell (h ha) _ m _ n)⟩
  have rule : respect key (fun p x y => joined F p x.val y.val) := by
    intro x y nz
    obtain ⟨a,ha,e,w⟩ := info x y nz
    obtain ⟨m,n,_⟩ := mem_offDiag.mp w
    exact ⟨⟨a,ha,e,m,n⟩,⟨a,ha,e,n,m⟩⟩
  apply le_trans _ (det key _ pr rule (s.thin h tiny vp))
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_image_le (s:=positive key)
    (f:=fun t : ↥S × ↥S => (t.1.val,t.2.val)))
  apply card_le_card
  intro t ht
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (link_sub h ht)
  let x : ↥S := ⟨t.1,hx⟩
  let y : ↥S := ⟨t.2,hy⟩
  have q : (x.val,y.val) ∈ links F := ht
  refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  change key x y ≠ 0
  rw [show key x y=(K x y q).1 from dif_pos q]
  exact (pp _ (cells_mem (h (mark x y q).1)).1).ne_zero

end GreenContent
end

/- # The sum of three-halves powers of the class sizes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}

def expense (F : Finset (ℕ × Finset α)) :=
  ∑ a ∈ F, (a.2.card:ℝ)*√(a.2.card:ℝ)

omit [DecidableEq α] in
lemma charge_cs (h : (∑ a ∈ F, a.2.card^2)*(∑ a ∈ F, a.2.card) ≤ v^1012*n^3) :
    expense F ≤ (v:ℝ)^506*n*√(n:ℝ) := by
  have b := sum_mul_sq_le_sq_mul_sq F (fun a => (a.2.card:ℝ)) (fun a => √(a.2.card:ℝ))
  simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply b.trans
  have t : (∑ a ∈ F, (a.2.card:ℝ)^2)*(∑ a ∈ F, (a.2.card:ℝ)) ≤
      (v:ℝ)^1012*(n:ℝ)^3 := by exact_mod_cast h
  exact t.trans (le_of_eq (by ring))

lemma Space.light_cost (s : Space S g L B) (h : F ⊆ cells S g d P)
    (pp : ∀ p ∈ P, Nat.Prime p) (tiny : ∀ a ∈ F, Small S.card v a)
    (vp : 2 ≤ v) (lg : L ≤ v) (cnt : P.card ≤ v^1025) (det : Detect S g v) :
    expense F ≤ (v:ℝ)^506*S.card*√(S.card:ℝ) := by
  have b := s.light h pp tiny (by omega) det
  have m : 2*L ≤ v^2 := by rw [sq];gcongr
  apply charge_cs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v^16 by positivity)
  calc
    _ ≤ v^16 * ((2*((links F).card*L)) * (S.card*v^1025)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (s.second h pp)
        ((s.first h).trans (Nat.mul_le_mul_left _ cnt)))
    _ = (v^16*(links F).card)*(2*L)*(S.card*v^1025) := by ring
    _ ≤ S.card^2 * v^2 * (S.card*v^1025) := by gcongr
    _ = v^1027*S.card^3 := by ring
    _ ≤ v^1028*S.card^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0<2) vp) (by decide))
    _ = _ := by ring

lemma Space.heavy_cost (s : Space S g L B) (h : F ⊆ cells S g d P)
    (pp : ∀ p ∈ P, Nat.Prime p) (large : ∀ a ∈ F, ¬ Small S.card v a)
    (vp : 2 ≤ v) (lg : L ≤ v) (sn : 0 < S.card) :
    expense F ≤ (v:ℝ)^506*S.card*√(S.card:ℝ) := by
  have m : 2*L ≤ v^2 := by rw [sq];gcongr
  have f : ∑ a ∈ F, a.2.card^2 ≤ v^2*S.card^2 := calc
    _ ≤ 2*((links F).card*L) := s.second h pp
    _ = (2*L)*(links F).card := by ring
    _ ≤ _ := Nat.mul_le_mul m (link_bound h)
  have e : S.card*(∑ a ∈ F, a.2.card) ≤ v^200*(∑ a ∈ F, a.2.card^2) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun a ha => ?_
    have h' : S.card ≤ v^200*a.2.card := (lt_of_not_ge (large _ ha)).le
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ h'
  apply charge_cs
  apply Nat.le_of_mul_le_mul_left _ sn
  rw [mul_left_comm S.card]
  calc
    _ ≤ (v^2*S.card^2)*(v^200*(v^2*S.card^2)) :=
      Nat.mul_le_mul f (e.trans (Nat.mul_le_mul_left _ f))
    _ = S.card*(v^204*S.card^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0<2) vp) (by decide)))

theorem Space.cost (s : Space S g L B) (pp : ∀ p ∈ P, Nat.Prime p)
    (vp : 2 ≤ v) (lg : L ≤ v) (cnt : P.card ≤ v^1025) (det : Detect S g v)
    (sn : 0 < S.card) (d : ℕ) :
    expense (cells S g d P) ≤ 2*((v:ℝ)^506*S.card*√(S.card:ℝ)) := by
  let R := cells S g d P
  have a := s.light_cost (d:=d) (filter_subset (Small S.card v) R) pp
    (fun _ q => (mem_filter.mp q).2) vp lg cnt det
  have b := s.heavy_cost (d:=d) (filter_subset (fun x => ¬ Small S.card v x) R) pp
    (fun _ q => (mem_filter.mp q).2) vp lg sn
  have q := add_le_add a b
  unfold expense at *
  rw [sum_filter_add_sum_filter_not,← two_mul] at q
  exact q

end GreenContent
end
