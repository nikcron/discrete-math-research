import FifthRoot

/-! # A small set of starting ordinates suffices on a dense subtable

With integer abscissae, an edge gives a linear equation in its
ordinates with small integer coefficients. On a Latin core either
many edges already have two known marks or one new mark generates
a fixed fraction of the existing number of known marks. Thus a
logarithmic number of new inputs suffices before a final step with
two known marks. Only one input to each earlier computation needs
a nontrivial denominator.

See GreenAxis.seeds. This is the first step towards Green 69 with
a single short arithmetic progression of first coordinates. No
restriction on the original real ordinates is made.
-/

/- # One new seed grows the known portion of a dense system -/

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

lemma latin_pair (q : t ∈ L.T) (e : v ∈ L.T)
    (ne : a ≠ b) (x : mark t a = mark v a) (y : mark t b = mark v b) :
    t=v := by
  obtain ⟨i,j,k⟩ := t
  obtain ⟨l,m,n⟩ := v
  fin_cases a <;> fin_cases b <;> simp [mark] at x y ne <;> subst_vars <;>
    first
    | rw [L.xy _ _ _ _ q e]
    | rw [L.xz _ _ _ _ q e]
    | rw [L.yz _ _ _ _ q e]

def known (S : Finset P) (i : Fin 3) (T : Finset Triple) :=
  T.filter fun t => mark t i ∈ S

lemma incident_cost (S : Finset P) (T : Finset Triple) :
    (incident T S).card ≤ ∑ i : Fin 3, (known S i T).card := by
  apply le_trans _ (card_biUnion_le (s:=univ) (t:=fun i => known S i T))
  apply card_le_card
  intro t ht
  obtain ⟨q,h⟩ := mem_filter.mp ht
  rcases h with a|b|c
  · exact mem_biUnion.mpr ⟨0,mem_univ _,mem_filter.mpr ⟨q,a⟩⟩
  · exact mem_biUnion.mpr ⟨1,mem_univ _,mem_filter.mpr ⟨q,b⟩⟩
  exact mem_biUnion.mpr ⟨2,mem_univ _,mem_filter.mpr ⟨q,c⟩⟩

lemma one_role (c : core A L.T C) (sub : S ⊆ A) :
    ∃ i : Fin 3, A.card*S.card ≤ 3*C*(known S i L.T).card := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i : Fin 3 => (known S i L.T).card)
    (univ_nonempty)
  have f := (incident_cost S L.T).trans (sum_le_card_nsmul _ _ _ hi)
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at f
  refine ⟨i,(c S sub).trans ?_⟩
  exact (Nat.mul_le_mul_left _ f).trans (le_of_eq (by ring))

def twice (S : Finset P) (i : Fin 3) (T : Finset Triple) :=
  known S (i+2) (known S i T)

def fresh (S : Finset P) (i : Fin 3) (T : Finset Triple) :=
  (known S i T).filter fun t => mark t (i+2) ∉ S

lemma count_two (S : Finset P) (L : Latin) (i : Fin 3) :
    (twice S i L.T).card ≤ S.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun t => (mark t i,mark t (i+2)))
  · intro t h
    obtain ⟨q,w⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨(mem_filter.mp q).2,w⟩
  intro x hx y hy e
  exact latin_pair (mem_filter.mp (mem_filter.mp hx).1).1
    (mem_filter.mp (mem_filter.mp hy).1).1 (by fin_cases i <;> decide : i ≠ i+2)
    (Prod.mk.inj e).1 (Prod.mk.inj e).2

def gains (S : Finset P) (i : Fin 3) (T : Finset Triple) (z : P) :=
  (part (fresh S i T) (fun t => mark t (i+1)) z).image fun t => mark t (i+2)

lemma gains_mem (g : x ∈ gains S i L.T z) :
    x ∉ S ∧ ∃ t ∈ L.T, mark t i ∈ S ∧ mark t (i+1)=z ∧ mark t (i+2)=x := by
  obtain ⟨t,h,rfl⟩ := mem_image.mp g
  obtain ⟨q,e⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_filter.mp q
  exact ⟨b,t,(mem_filter.mp a).1,(mem_filter.mp a).2,e,rfl⟩

lemma gains_count (S : Finset P) (L : Latin) (i : Fin 3) (z : P) :
    (gains S i L.T z).card =
      (part (fresh S i L.T) (fun t => mark t (i+1)) z).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  obtain ⟨a,f⟩ := mem_filter.mp hx
  obtain ⟨b,g⟩ := mem_filter.mp hy
  exact latin_pair (L:=L) (mem_filter.mp (mem_filter.mp a).1).1
    (mem_filter.mp (mem_filter.mp b).1).1 (by fin_cases i <;> decide : i+1 ≠ i+2)
    (f.trans g.symm) e

lemma all_gains (p : Planar A k L) (S : Finset P) (i : Fin 3) :
    (fresh S i L.T).card = ∑ z ∈ A, (gains S i L.T z).card := by
  simp_rw [gains_count]
  exact card_eq_sum_card_fiberwise
    (fun t h => ((p.valid t (mem_filter.mp (mem_filter.mp h).1).1).2.1 (i+1)).1)

end GreenAxis
end

/- # Large sets of triples with two known ordinates -/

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

lemma grow_or_pay (p : Planar A k L) (c : core A L.T C) (sub : S ⊆ A) (sn : 0 < S.card) :
    (∃ i : Fin 3, A.card^2 ≤ (6*C)^2*(twice S i L.T).card) ∨
    (∃ (i : Fin 3) (z : P), z ∈ A ∧ S.card ≤ 6*C*(gains S i L.T z).card) := by
  obtain ⟨i,e⟩ := one_role c sub
  have eq : (twice S i L.T).card + (fresh S i L.T).card = (known S i L.T).card :=
    card_filter_add_card_filter_not ..
  by_cases many : A.card*S.card ≤ 6*C*(twice S i L.T).card
  · have u : A.card ≤ 6*C*S.card := by
      apply Nat.le_of_mul_le_mul_right _ sn
      exact many.trans ((Nat.mul_le_mul_left _ (count_two S L i)).trans (le_of_eq (by ring)))
    left
    refine ⟨i,?_⟩
    linarith only [Nat.mul_le_mul_left A.card u,Nat.mul_le_mul_left (6*C) many]
  right
  have f : A.card*S.card ≤ 6*C*(fresh S i L.T).card := by
    linarith only [e,many,congrArg (fun t => 3*C*t) eq]
  have an := sn.trans_le (card_le_card sub)
  obtain ⟨z,hz,b⟩ := A.exists_max_image (fun z => (gains S i L.T z).card) (card_pos.mp an)
  have w := (all_gains p S i).le.trans (sum_le_card_nsmul _ _ _ b)
  rw [smul_eq_mul] at w
  refine ⟨i,z,hz,Nat.le_of_mul_le_mul_left ?_ an⟩
  exact f.trans ((Nat.mul_le_mul_left _ w).trans (le_of_eq (by ring)))

lemma double_power (m : ℕ) (p : 0 < m) : 2*m^m ≤ (m+1)^m := by
  have f (i : ℕ) : (m+i)*m^i ≤ m*(m+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ]
      have g := Nat.mul_le_mul_right (m+1) ih
      linarith only [g,Nat.zero_le (i*m^i)]
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [f m]

end GreenAxis
end

/- # Logarithmically many steps with a single new input -/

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

def rounds (C n : ℕ) := 6*C * (Nat.clog 2 n + 1)

lemma exceeds (cp : 0 < C) (n : ℕ) :
    (6*C)^(rounds C n)*n < (6*C+1)^(rounds C n) := by
  let d := 6*C
  let l := Nat.clog 2 n
  have p : 0 < d := by unfold d;positivity
  have h : n < 2^(l+1) := (Nat.le_pow_clog (by decide : 1<2) n).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self l))
  change d^(d*(l+1))*n < (d+1)^(d*(l+1))
  apply lt_of_lt_of_le _ (show (2*d^d)^(l+1) ≤ _ from by
    rw [pow_mul (d+1)];exact Nat.pow_le_pow_left (double_power d p) _)
  rw [mul_pow 2 (d^d),mul_comm _ n,← pow_mul d d]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

lemma grow_size (p : Planar A k L) (sub : S ⊆ A)
    (e : S.card ≤ 6*C*(gains S i L.T z).card) :
    S ∪ gains S i L.T z ⊆ A ∧
    (6*C+1)*S.card ≤ 6*C*(S ∪ gains S i L.T z).card := by
  constructor
  · apply union_subset sub
    intro x h
    obtain ⟨_,t,q,_,_,rfl⟩ := gains_mem h
    exact ((p.valid t q).2.1 _).1
  have a : Disjoint S (gains S i L.T z) := disjoint_left.mpr fun _ h q => (gains_mem q).1 h
  rw [card_union_of_disjoint a]
  linarith only [e]

def spreads (A : Finset P) (L : Latin) (F : ℕ → Finset P → Prop) :=
  (∀ x ∈ A, F 0 {x}) ∧ ∀ j S, S ⊆ A → F j S →
    ∀ i : Fin 3, ∀ z ∈ A, F (j+1) (S ∪ gains S i L.T z)

theorem grow {F : ℕ → Finset P → Prop} (p : Planar A k L)
    (c : core A L.T C) (cp : 0 < C) (an : A.Nonempty) (law : spreads A L F) :
    ∃ j ≤ rounds C A.card, ∃ S ⊆ A, F j S ∧
      ∃ i : Fin 3, A.card^2 ≤ (6*C)^2*(twice S i L.T).card := by
  by_contra no
  have f (m) (small : m ≤ rounds C A.card) :
      ∃ S ⊆ A, F m S ∧ (6*C+1)^m ≤ (6*C)^m*S.card := by
    induction m with
    | zero =>
      obtain ⟨x,hx⟩ := an
      exact ⟨{x},singleton_subset_iff.mpr hx,law.1 _ hx,by simp⟩
    | succ m ih =>
      have u := (Nat.le_succ m).trans small
      obtain ⟨S,sub,good,sz⟩ := ih u
      have sn : 0 < S.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) sz)
      rcases grow_or_pay p c sub sn with e|⟨i,z,hz,e⟩
      · exact (no ⟨m,u,S,sub,good,e⟩).elim
      obtain ⟨a,b⟩ := grow_size p sub e
      refine ⟨_,a,law.2 m S sub good i z hz,?_⟩
      rw [pow_succ,pow_succ]
      exact (Nat.mul_le_mul_right _ sz).trans
        ((le_of_eq (by ring : (6*C)^m*S.card*(6*C+1)=(6*C)^m*((6*C+1)*S.card))).trans
          ((Nat.mul_le_mul_left _ b).trans (le_of_eq (by ring))))
  obtain ⟨S,sub,_,sz⟩ := f _ le_rfl
  exact (exceeds cp A.card).not_ge (sz.trans (Nat.mul_le_mul_left _ (card_le_card sub)))

end GreenAxis
end

/- # Integer column labels turn a line into a small linear equation -/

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
variable {f : P → ℕ} {a₁ a₂ a₃ : ℤ} {X₀ Y₀ Z₀ : ℝ}

/-- Distinct integer abscissae in a short interval. -/
structure Columns (A : Finset P) (N : ℕ) (f : P → ℕ) : Prop where
  bound : ∀ x ∈ A, f x < N
  coord : ∀ x ∈ A, (f x:ℝ)=x.1
  inj : Set.InjOn f (↑A)

lemma Columns.mono (h : Columns A N f) (s : S ⊆ A) : Columns S N f where
  bound x hx := h.bound x (s hx)
  coord x hx := h.coord x (s hx)
  inj := h.inj.mono (coe_subset.mpr s)

def delta (f : P → ℕ) (x y : P) := (f x:ℤ) - f y

lemma Columns.diff (h : Columns A N f) (hx : x ∈ A) (hy : y ∈ A) :
    (delta f x y).natAbs ≤ N := by
  have a := h.bound x hx
  have b := h.bound y hy
  unfold delta
  omega

lemma Columns.nonzero (h : Columns A N f) (hx : x ∈ A) (hy : y ∈ A) (e : x ≠ y) :
    delta f x y ≠ 0 := by
  intro t
  exact e (h.inj hx hy (Int.ofNat_inj.mp (sub_eq_zero.mp t)))

lemma Columns.eqn (h : Columns A N f) (p : triples A T) (q : t ∈ T) :
    (delta f t.2.1 t.2.2:ℝ)*t.1.2 + (delta f t.2.2 t.1:ℝ)*t.2.1.2 +
      (delta f t.1 t.2.1:ℝ)*t.2.2.2 = 0 := by
  obtain ⟨a,b,c,_,_,_,hz⟩ := p _ q
  have e := GreenHeight.axis_zero hz
  simp only [GreenHeight.orient,OrchardRoots.Motion.wedge,Prod.fst_sub,Prod.snd_sub] at e
  unfold delta
  push_cast
  rw [h.coord _ a,h.coord _ b,h.coord _ c]
  linarith only [e]

def step (N : ℕ) (X Y Z : ℝ) :=
  ∃ a b c : ℤ, a.natAbs ≤ N ∧ b.natAbs ≤ N ∧ c.natAbs ≤ N ∧ c ≠ 0 ∧
    (c:ℝ)*Z = a*X+b*Y

lemma step.swap (e : step N X₀ Y₀ Z₀) : step N Y₀ X₀ Z₀ := by
  obtain ⟨a,b,c,u,v,w,z,h⟩ := e
  exact ⟨b,a,c,v,u,w,z,h.trans (add_comm _ _)⟩

lemma step_of_zero (q : a₁.natAbs ≤ N) (r : a₂.natAbs ≤ N)
    (s : a₃.natAbs ≤ N) (ne : a₃ ≠ 0)
    (e : (a₁:ℝ)*X₀+a₂*Y₀+a₃*Z₀ = 0) : step N X₀ Y₀ Z₀ := by
  refine ⟨a₁,a₂,-a₃,q,r,by simpa using s,neg_ne_zero.mpr ne,?_⟩
  rw [Int.cast_neg]
  linarith only [e]

lemma Columns.move (h : Columns A N f) (p : triples A T) (q : t ∈ T) (i : Fin 3) :
    step N (mark t i).2 (mark t (i+1)).2 (mark t (i+2)).2 := by
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := p _ q
  have eq := h.eqn p q
  have u := h.diff b c
  have v := h.diff c a
  have w := h.diff a b
  fin_cases i
  · exact step_of_zero u v w (h.nonzero a b ab) eq
  · exact step_of_zero (X₀:=t.2.1.2) (Y₀:=t.2.2.2) (Z₀:=t.1.2)
      v w u (h.nonzero b c bc) (by linarith only [eq])
  · exact step_of_zero (X₀:=t.2.2.2) (Y₀:=t.1.2) (Z₀:=t.2.1.2)
      w u v (h.nonzero c a ac.symm) (by linarith only [eq])

end GreenAxis
end

/- # Keeping small integer coefficients through seed operations -/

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
variable {f : P → ℕ} {a₁ a₂ a₃ : ℤ} {X₀ Y₀ Z₀ : ℝ}
variable {ω : Fin m → ℝ} {a₄ a₅ a₆ : ℤ}

def applyRow (c : Fin m → ℤ) (ω : Fin m → ℝ) :=
  ∑ i, (c i:ℝ)*ω i

def Form (ω : Fin m → ℝ) (H : ℕ) (X : ℝ) :=
  ∃ (d : ℤ) (c : Fin m → ℤ), d ≠ 0 ∧ d.natAbs ≤ H ∧
    (∀ i, (c i).natAbs ≤ H) ∧ (d:ℝ)*X=applyRow c ω

lemma applyRow_cons (c : Fin m → ℤ) (ω : Fin m → ℝ) (a b : ℤ) (X : ℝ) :
    applyRow (Fin.cons b (fun i => a*c i)) (Fin.cons X ω) =
      (b:ℝ)*X+a*applyRow c ω := by
  rw [applyRow,Fin.sum_univ_succ,applyRow,mul_sum]
  simp [mul_assoc]

lemma Form.mono (h : Form ω H X₀) (le : H ≤ n) : Form ω n X₀ := by
  obtain ⟨d,c,e,f,g,u⟩ := h
  exact ⟨d,c,e,f.trans le,fun i => (g i).trans le,u⟩

lemma Form.hold (h : Form ω H X₀) (Y : ℝ) : Form (Fin.cons Y ω) H X₀ := by
  obtain ⟨d,c,e,f,g,u⟩ := h
  refine ⟨d,Fin.cons 0 (fun i => 1*c i),e,f,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using g i
  rw [applyRow_cons]
  simp [u]

lemma Form.new (h : Form ω H X₀) (s : step N X₀ Y₀ Z₀) :
    Form (Fin.cons Y₀ ω) (N*H) Z₀ := by
  obtain ⟨d,c,e,f,g,u⟩ := h
  obtain ⟨a,b,t,ha,hb,ht,nz,v⟩ := s
  refine ⟨t*d,Fin.cons (b*d) (fun i => a*c i),mul_ne_zero nz e,?_,?_,?_⟩
  · rw [Int.natAbs_mul];exact Nat.mul_le_mul ht f
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,Int.natAbs_mul];exact Nat.mul_le_mul hb f
    | succ i =>
      rw [Fin.cons_succ,Int.natAbs_mul];exact Nat.mul_le_mul ha (g i)
  rw [applyRow_cons,← u]
  push_cast
  linear_combination d*v

lemma plus_cost (a : a₁.natAbs ≤ N) (b : a₂.natAbs ≤ N)
    (u : a₃.natAbs ≤ H) (v : a₄.natAbs ≤ H) (e : a₅.natAbs ≤ H) (f : a₆.natAbs ≤ H) :
    (a₁*a₃*a₅+a₂*a₄*a₆).natAbs ≤ 2*N*H^2 := by
  apply (Int.natAbs_add_le ..).trans
  simp only [Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul a u) e)
    (Nat.mul_le_mul (Nat.mul_le_mul b v) f)).trans (le_of_eq (by ring))

lemma Form.join (h : Form ω H X₀) (q : Form ω H Y₀) (s : step N X₀ Y₀ Z₀) :
    Form ω (2*N*H^2) Z₀ := by
  obtain ⟨d,c,e,f,g,u⟩ := h
  obtain ⟨l,r,j,w,k,y⟩ := q
  obtain ⟨a,b,t,ha,hb,ht,nz,v⟩ := s
  refine ⟨t*d*l,fun i => a*l*c i+b*d*r i,mul_ne_zero (mul_ne_zero nz e) j,?_,
    fun i => plus_cost ha hb w f (g i) (k i),?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul ht f) w).trans (by
      linarith only [Nat.zero_le (N*H^2)])
  have eq : applyRow (fun i => a*l*c i+b*d*r i) ω =
      (a:ℝ)*l*applyRow c ω + b*d*applyRow r ω := by
    unfold applyRow
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  rw [eq,← u,← y]
  push_cast
  linear_combination d*l*v

end GreenAxis
end

/- # A short linear representation of all ordinates on a dense subtable -/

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
variable {f : P → ℕ} {a₁ a₂ a₃ : ℤ} {X₀ Y₀ Z₀ : ℝ}
variable {ω : Fin m → ℝ} {a₄ a₅ a₆ : ℤ}

def generates (N j : ℕ) (S : Finset P) :=
  ∃ ω : Fin (j+1) → ℝ, ∀ x ∈ S, Form ω (N^j) x.2

lemma first_seed (x : P) (N : ℕ) : generates N 0 {x} := by
  refine ⟨fun _ => x.2,?_⟩
  intro y h
  obtain rfl := mem_singleton.mp h
  exact ⟨1,fun _ => 1,by decide,by simp,by simp,by simp [applyRow]⟩

lemma Columns.spread (h : Columns A N f) (p : Planar A k L) (np : 0 < N) :
    spreads A L (generates N) := by
  refine ⟨fun x _ => first_seed x N,?_⟩
  intro j S _ g i z _
  obtain ⟨ω,e⟩ := g
  refine ⟨Fin.cons z.2 ω,?_⟩
  intro x hx
  rw [pow_succ']
  rcases mem_union.mp hx with q|q
  · exact ((e x q).hold z.2).mono (Nat.le_mul_of_pos_left _ np)
  obtain ⟨_,t,ht,u,rfl,rfl⟩ := gains_mem q
  exact (e _ u).new (h.move (triples.of_table p Subset.rfl) ht i)

def capHeight (N j : ℕ) := 2*N*(N^j)^2

lemma capHeight_ge (np : 0 < N) (j : ℕ) : N^j ≤ capHeight N j := by
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma Columns.close (h : Columns A N f) (p : Planar A k L) (np : 0 < N)
    (q : ∀ x ∈ S, Form ω (N^j) x.2) (u : t ∈ twice S i L.T) :
    ∀ a : Fin 3, Form ω (capHeight N j) (mark t a).2 := by
  obtain ⟨m,z⟩ := mem_filter.mp u
  obtain ⟨ht,x⟩ := mem_filter.mp m
  have v := h.move (triples.of_table p Subset.rfl) ht (i+2)
  rw [show i+2+1=i by fin_cases i <;> decide,show i+2+2=i+1 by fin_cases i <;> decide] at v
  have g : Form ω (capHeight N j) (mark t (i+1)).2 := (q _ z).join (q _ x) v
  intro a
  rcases (show a=i ∨ a=i+1 ∨ a=i+2 by fin_cases i <;> fin_cases a <;> decide)
    with rfl|e|e
  · exact (q _ x).mono (capHeight_ge np _)
  · rw [e];exact g
  rw [e]
  exact (q _ z).mono (capHeight_ge np _)

theorem seeds (h : Columns A N f) (p : Planar A k L) (c : core A L.T C) (cp : 0 < C)
    (an : A.Nonempty) (np : 0 < N) :
    ∃ j ≤ rounds C A.card, ∃ (ω : Fin (j+1) → ℝ) (T : Finset Triple),
      T ⊆ L.T ∧ A.card^2 ≤ (6*C)^2*T.card ∧
      ∀ t ∈ T, ∀ a : Fin 3, Form ω (capHeight N j) (mark t a).2 := by
  obtain ⟨j,s,S,_,⟨ω,e⟩,i,b⟩ := grow p c cp an (h.spread p np)
  exact ⟨j,s,ω,twice S i L.T,fun _ q => (mem_filter.mp (mem_filter.mp q).1).1,
    b,fun _ q => h.close p np e q⟩

end GreenAxis
end
