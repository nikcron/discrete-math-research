import RankLattice

/-! # Four auxiliary labels and rigidity from one scalar identity

With the notation of section 8 of N. Thrubwell, Collinear triples, cubic
curves and visibility Ramsey, https://hexagonmath.org/pdf/2612.01655v1,
suppose that on every triple b, h, u interpolate as affine functions of
s, and so does 2sb+s²h. The auxiliary pair (s,u) distinguishes the marks.
On a triple where h changes, either endpoint is a rational function of
the other endpoint and the first label, in the four auxiliary coordinates.
No relation between the auxiliary labels and the original coordinates is
needed. The earlier finite-dimensional label theorem therefore applies.

GreenChords.four_capture is the finite result. GreenChords.clear_few
applies it to a window of a diagram surviving erasure. The remaining
lemmas use an abstract incidence system with a specified recurrence
property. GreenChords.scalar_quadratic and second_compat classify
the identities and their first prolongation without a second matrix
identity or any hypothesis on the atomic part of the slope measure.
-/

/- # Affine interpolation with a bounded rational parameter -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} [Fintype ι] {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}


lemma constant (X : P → ι → ℝ) (c : ℝ) (d : ℕ) :
    (fun _ : P => c) ∈ box X d := by
  have e : (fun _ : P => c) = c • (1 : P → ℝ) := by ext; simp
  rw [e]
  exact (box X d).smul_mem c (one_mem X d)

lemma one_ratio (p : u ∈ box X d) (q : v ∈ box X d)
    (w : ∀ i ∈ G, u (x i) ≠ 0) {f : I → ℝ}
    (e : ∀ i ∈ G, u (x i)*f i = v (x i)) :
    relation X x f G 1 d u := by
  refine ⟨p,w,fun _ => v,fun _ => q,?_⟩
  intro i hi
  simpa using e i hi

/-- At fixed first mark, the output lies on the line from o to the
input, with interpolation ratio a rational function of the input. -/
def rational_step (X Y : P → ι → ℝ) (x y : I → P) (G : Finset I) (d : ℕ) :=
  ∃ (o : ι → ℝ) (u v : P → ℝ), u ∈ box X d ∧ v ∈ box X d ∧
    ∀ i ∈ G, u (x i) ≠ 0 ∧ ∀ j, u (x i) * (Y (y i) j - o j) =
      v (x i) * (X (x i) j - o j)

theorem rational_step.algebraic (w : rational_step X Y x y G d) :
    GreenBox.algebraic X Y x y G 1 (d+1) := by
  obtain ⟨o,u,v,p,q,w⟩ := w
  intro j
  let c : P → ℝ := fun _ => o j
  let z : P → ℝ := fun i => X i j
  have a : c ∈ box X 1 := constant X (o j) _
  have g : z ∈ box X 1 := coord X j (by decide)
  have f : u*c + v*(z-c) ∈ box X (d+1) :=
    (box X (d+1)).add_mem (GreenBox.mul_mem p a) (GreenBox.mul_mem q ((box X 1).sub_mem g a))
  refine ⟨u,one_ratio (GreenBox.mono _ (Nat.le_succ _) p) f (fun i e => (w i e).1) ?_⟩
  intro i h
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,c,z]
  linarith only [(w i h).2 j]

lemma single (w : GreenBox.algebraic X Y x y G r d) : pieces X Y x y G 1 r d :=
  ⟨fun _ => G,fun _ h => mem_biUnion.mpr ⟨0,mem_univ _,h⟩,fun _ => w⟩

end GreenChords
end

/- # Cubic interpolation on lifted chords -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}


-- A new way to handle the quadratic identity in section 8 of
-- N. Thrubwell, Collinear triples, cubic curves and visibility Ramsey,
-- Hexagon 2612.01655v1. Only the scalar identity is needed here.

/-- The function u interpolates on a triple in the slope parameter s. -/
def linear_at (s u : P → ℝ) (a c e : P) :=
  (s c - s a)*(u e - u a) = (s e - s a)*(u c - u a)

lemma linear_at.flip (p : linear_at s u a c e) : linear_at s u a e c :=
  Eq.symm p

def quad (s b h : P → ℝ) (a : P) := 2*s a*b a+s a^2*h a

def num (s b h : P → ℝ) (a c : P) :=
  2*(b a-b c)+2*s a*h a-(s a+s c)*h c

def den (s h : P → ℝ) (a c : P) := (s c-s a)*(h c-h a)

theorem chord_identity (sc : s e ≠ s c) (sa : s e ≠ s a)
    (u : linear_at s b a c e) (v : linear_at s h a c e)
    (w : linear_at s (quad s b h) a c e) :
    (s e-s a)*(h c-h a) = num s b h a c := by
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr sa) (sub_ne_zero.mpr sc))
  unfold linear_at quad at w
  unfold linear_at at u v
  unfold num
  linear_combination w - 2*s e*u - (s e)^2*v

structure signal (X : P → ι → ℝ) (s b h : P → ℝ) (a c e : P) : Prop where
  sc : s c ≠ s a
  se : s e ≠ s a
  apart : s e ≠ s c
  second : linear_at s b a c e
  third : linear_at s h a c e
  value : linear_at s (quad s b h) a c e
  moves : h c ≠ h a
  label : ∀ j, linear_at s (fun p => X p j) a c e

lemma signal.flip (q : signal X s b h a c e) : signal X s b h a e c := by
  refine ⟨q.se,q.sc,q.apart.symm,q.second.flip,q.third.flip,q.value.flip,?_,
    fun i => (q.label i).flip⟩
  intro z
  have p := q.third
  unfold linear_at at p
  rw [z,sub_self,mul_zero] at p
  exact mul_ne_zero (sub_ne_zero.mpr q.se) (sub_ne_zero.mpr q.moves) p.symm

lemma signal.recover (q : signal X s b h a c e) :
    den s h a c ≠ 0 ∧ ∀ j, den s h a c * (X e j-X a j) =
      num s b h a c * (X c j-X a j) := by
  refine ⟨mul_ne_zero (sub_ne_zero.mpr q.sc) (sub_ne_zero.mpr q.moves),?_⟩
  intro j
  rw [← chord_identity q.apart q.se q.second q.third q.value]
  unfold den
  have u := q.label j
  unfold linear_at at u
  dsimp only at u
  linear_combination (h c-h a)*u

end GreenChords
end

/- # A moving coefficient forces entire triples on a cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} [Fintype ι] {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}


lemma den_poly (p : s ∈ box X d) (q : h ∈ box X d) (a : P) :
    den s h a ∈ box X (d+d) := by
  have v := GreenBox.mul_mem ((box X d).sub_mem p (constant X (s a) d))
    ((box X d).sub_mem q (constant X (h a) d))
  exact v

lemma num_poly (p : s ∈ box X d) (q : h ∈ box X d) (w : b ∈ box X d) (a : P) :
    num s b h a ∈ box X (d+d) := by
  have x := GreenBox.mul_mem (constant X 2 d) ((box X d).sub_mem (constant X (b a) d) w)
  have z := GreenBox.mul_mem ((box X d).add_mem (constant X (s a) d) p) q
  exact (box X (d+d)).sub_mem ((box X (d+d)).add_mem x
    (constant X (2*s a*h a) _)) z

lemma signal_step (p : s ∈ box X d) (q : h ∈ box X d) (w : b ∈ box X d)
    (u : ∀ i ∈ G, signal X s b h a (x i) (y i)) :
    rational_step X X x y G (d+d) :=
  ⟨X a,den s h a,num s b h a,den_poly p q a,num_poly p q w a,
    fun i hi => (u i hi).recover⟩

lemma both_ways (i : Set.InjOn X (↑A : Set P))
    (p : s ∈ box X d) (q : h ∈ box X d) (w : b ∈ box X d)
    (u : ∀ t ∈ T, signal X s b h t.1 t.2.1 t.2.2) :
    both A T X X 1 1 (d+d+1) := by
  refine ⟨i,i,?_⟩
  intro a
  have r : ∀ t ∈ leftStar T a, signal X s b h a (middle t) (last t) := by
    intro t ht
    obtain ⟨v,e⟩ := mem_filter.mp ht
    subst a
    exact u _ v
  exact ⟨single (signal_step p q w r).algebraic,
    single (signal_step p q w (x:=last) (y:=middle) (a:=a)
      (G:=leftStar T a) (fun t e => (r t e).flip)).algebraic⟩

/-- On each triple, the label vector, b, h and 2sb+s²h all interpolate
in s. If h varies along the triples, the rational two-way relation has
bounded degree and yields a cubic in the original geometry. -/
theorem signal_capture (k C n d : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Triple}
      {ι : Type} [Fintype ι] {X : P → ι → ℝ} {s b h : P → ℝ},
      Fintype.card ι=n → N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
      A.card^2 ≤ C*T.card → Set.InjOn X (↑A : Set P) →
      s ∈ box X d → h ∈ box X d → b ∈ box X d →
      (∀ t ∈ T, signal X s b h t.1 t.2.1 t.2.2) → richCopy T A.card K := by
  obtain ⟨K,N,z,a⟩ := finite_capture k C 1 1 (d+d+1) n hk hc (by decide) (by decide)
  refine ⟨K,N,z,?_⟩
  intro A T ι f X s b h ar m cap t den i p q w u
  exact a ar m cap t den (both_ways i p q w u)

end GreenChords
end

/- # Four scalar labels suffice for the chord test -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} [Fintype ι] {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}


def vector (s b h u : P → ℝ) (a : P) : Fin 4 → ℝ := ![s a,b a,h a,u a]

def drawing (A : Finset P) (T : Finset Triple) (s b h u : P → ℝ) :=
  Set.InjOn (fun a => (s a,u a)) (↑A : Set P) ∧
  ∀ t ∈ T, s t.2.1 ≠ s t.1 ∧ s t.2.2 ≠ s t.1 ∧ s t.2.2 ≠ s t.2.1 ∧
    linear_at s b t.1 t.2.1 t.2.2 ∧ linear_at s h t.1 t.2.1 t.2.2 ∧
    linear_at s u t.1 t.2.1 t.2.2 ∧ linear_at s (quad s b h) t.1 t.2.1 t.2.2 ∧
    h t.2.1 ≠ h t.1

lemma drawing.inj (w : drawing A T s b h u) :
    Set.InjOn (vector s b h u) (↑A : Set P) :=
  fun _ a _ c e => w.1 a c (Prod.ext (congrFun e 0) (congrFun e 3))

lemma drawing.good (w : drawing A T s b h u) (z : t ∈ T) :
    signal (vector s b h u) s b h t.1 t.2.1 t.2.2 := by
  obtain ⟨x,y,p,c,d,r,v,g⟩ := w.2 _ z
  refine ⟨x,y,p,c,d,v,g,?_⟩
  intro i
  fin_cases i
  · exact mul_comm _ _
  · exact c
  · exact d
  exact r

/-- Think of s,u as the slope and intercept of an auxiliary line.
The other two labels interpolate in s, and so does their combination
2sb+s²h. The auxiliary drawing and the original points may be unrelated. -/
theorem four_capture (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Triple} {s b h u : P → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
      A.card^2 ≤ C*T.card → drawing A T s b h u → richCopy T A.card K := by
  obtain ⟨K,N,z,a⟩ := signal_capture k C 4 1 hk hc
  refine ⟨K,N,z,?_⟩
  intro A T s b h u m cap t d w
  exact a (ι:=Fin 4) (X:=vector s b h u) (s:=s) (b:=b) (h:=h) (by simp) m cap t d w.inj
    (coord _ 0 (by decide)) (coord _ 2 (by decide)) (coord _ 1 (by decide))
    (fun _ q => w.good q)

end GreenChords
end

/- # Quadratic interpolation in a sparse local window -/

-- A shortcut for the differential identities in N. Thrubwell,
-- Collinear triples, cubic curves and visibility Ramsey, Hexagon
-- 2612.01655v1, sections 8 and 9. Uses only one scalar equation.
noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} [Fintype ι] {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}
open GreenGrowth (marksOf support_self marks_le)
open GreenWindows (patch on_support)
open GreenLattice (clear clear_no_hits radius)
variable {L : Latin} {f : Triple → ℤ × ℤ} {z : ℤ × ℤ}


/-- The drawing is required only on the chosen subsystem, so these four
labels can be transported from any other realization of the same records. -/
def success (T : Finset Triple) (m C : ℕ) :=
  ∃ U ⊆ T, m^2 ≤ C*U.card ∧ (marksOf U).card ≤ C*m ∧
    ∃ s b h u, drawing (marksOf U) U s b h u

theorem clear_no_drawing (k C r : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ M : ℕ, ∀ {A : Finset P} {T : Finset Triple} {L : Latin} {f : Triple → ℤ × ℤ}
      {m : ℕ}, M ≤ m → Green69.AtMostOnLine k A → triples A T → T ⊆ L.T →
      clear T f r → ∀ z, ¬ success (patch T f z m) m C := by
  obtain ⟨K,N,z,a⟩ := four_capture k (C^2*C) hk (by positivity)
  refine ⟨C*N+radius (C*K) r,?_⟩
  rintro A T L f m big cap d sub p x ⟨U,w,den,u,s,b,h,g,v⟩
  have t : U ⊆ T := w.trans (filter_subset ..)
  have size := den.trans (Nat.mul_le_mul_left _
    (GreenSweep.sup_count (t.trans sub) (support_self U)))
  have width : m ≤ C*(marksOf U).card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact size.trans (Nat.mul_le_mul_right _ (by nlinarith))
  have nw : N ≤ (marksOf U).card :=
    Nat.le_of_mul_le_mul_left ((show C*N ≤ m by omega).trans width) hc
  have du : (marksOf U).card^2 ≤ C^2*C*U.card := calc
    _ ≤ (C*m)^2 := Nat.pow_le_pow_left u _
    _ ≤ _ := by rw [mul_pow,mul_assoc];exact Nat.mul_le_mul_left _ den
  have cu : Green69.AtMostOnLine k (marksOf U) :=
    fun X y => cap X (y.trans (marks_le (d.sub t).support))
  obtain ⟨F,ir,q⟩ := a nw cu (on_support (d.sub t)) du v
  apply clear_no_hits sub p (show 0 < C*K by positivity) (show radius (C*K) r ≤ m by omega) x
  refine ⟨F,ir,size.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ w))))

/-- The same cutoff works for every drawing and every center. -/
theorem clear_few (k C r : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ M : ℕ, ∀ {A : Finset P} {T U : Finset Triple} {L : Latin} {f : Triple → ℤ × ℤ}
      {m : ℕ} {z : ℤ × ℤ} {s b h g : P → ℝ}, M ≤ m →
      Green69.AtMostOnLine k A → triples A T → T ⊆ L.T → clear T f r →
      U ⊆ patch T f z m → (marksOf U).card ≤ C*m → drawing (marksOf U) U s b h g →
      C*U.card < m^2 := by
  obtain ⟨M,w⟩ := clear_no_drawing k C r hk hc
  refine ⟨M,?_⟩
  intro A T U L f m z s b h g big cap d sub p y bnd v
  by_contra! e
  exact w big cap d sub p z ⟨U,y,e,bnd,s,b,h,g,v⟩

end GreenChords
end

/- # Transferring the algebraic obstruction to an infinite system -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} [Fintype ι] {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}
open GreenGrowth (marksOf)
open GreenWindows (patch)
open GreenLattice (clear)
variable {R : I → I → I → Prop} {S H B J Y₀ : I → ℝ} {i j l : I}


def solution (R : I → I → I → Prop) (S H : I → ℝ) :=
  ∀ i j l, R i j l → (S j-S i)*(H l-H i)=(S l-S i)*(H j-H i)

def distinct (R : I → I → I → Prop) (S : I → ℝ) :=
  ∀ i j l, R i j l → S j ≠ S i ∧ S l ≠ S i ∧ S l ≠ S j

def connected (R : I → I → I → Prop) :=
  ∀ H : I → ℝ, (∀ i j l, R i j l → H j=H i ∧ H l=H i) → ∃ c, ∀ i, H i=c

/-- A subsystem of the abstract lines with changing H can be seen as
a dense subsystem in arbitrarily large windows of the original diagrams.
Only the incidence names are identified by the map p. -/
def recurs (R : I → I → I → Prop) (H : I → ℝ) :=
  ∃ k C r : ℕ, 0 < k ∧ 0 < C ∧ ∀ M : ℕ,
    ∃ (m : ℕ) (A : Finset P) (T U : Finset Triple) (L : Latin)
      (f : Triple → ℤ × ℤ) (z : ℤ × ℤ) (p : P → I),
      M ≤ m ∧ Green69.AtMostOnLine k A ∧ triples A T ∧ T ⊆ L.T ∧ clear T f r ∧
      U ⊆ patch T f z m ∧ (marksOf U).card ≤ C*m ∧ m^2 ≤ C*U.card ∧
      Set.InjOn p (↑(marksOf U) : Set P) ∧
      ∀ t ∈ U, R (p t.1) (p t.2.1) (p t.2.2) ∧ H (p t.2.1) ≠ H (p t.1)

theorem no_recurrence (a : distinct R S) (y : solution R S Y₀)
    (inj : Function.Injective fun i => (S i,Y₀ i))
    (b : solution R S B) (h : solution R S H)
    (q : solution R S (fun i => 2*S i*B i+S i^2*H i)) :
    ¬ recurs R H := by
  rintro ⟨k,C,r,hk,hc,w⟩
  obtain ⟨M,g⟩ := clear_few k C r hk hc
  obtain ⟨m,A,T,U,L,f,z,p,big,cap,d,e,c,s,width,den,j,u⟩ := w M
  apply den.not_gt
  apply g (s:=S ∘ p) (b:=B ∘ p) (h:=H ∘ p) (g:=Y₀ ∘ p) big cap d e c s width
  refine ⟨fun _ h _ t v => j h t (inj v),?_⟩
  intro t ht
  obtain ⟨i,m⟩ := u t ht
  obtain ⟨g,l,v⟩ := a _ _ _ i
  exact ⟨g,l,v,b _ _ _ i,h _ _ _ i,y _ _ _ i,q _ _ _ i,m⟩

lemma solution.equal (a : distinct R S) (h : solution R S H) (e : R i j l)
    (v : H j=H i) : H l=H i := by
  have t := h i j l e
  rw [v,sub_self,mul_zero] at t
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr (a i j l e).1))

lemma solution.negate (h : solution R S H) : solution R S (fun i => -H i) := by
  intro i j l e
  dsimp only
  linear_combination -(h _ _ _ e)

end GreenChords
end

/- # Classification of all quadratic identities from one scalar equation -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} [Fintype ι] {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}
open GreenGrowth (marksOf)
open GreenWindows (patch)
open GreenLattice (clear)
variable {R : I → I → I → Prop} {S H B J Y₀ : I → ℝ} {i j l : I}


/-- If H is constant and Q=2SB+S²H also interpolates, then
2B+SH agrees along a triple. -/
lemma half_step (a : distinct R S) (b : solution R S B)
    {c : ℝ} (q : solution R S (fun i => 2*S i*B i+S i^2*c)) (t : R i j l) :
    2*B j+S j*c=2*B i+S i*c := by
  obtain ⟨_,x,y⟩ := a _ _ _ t
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr x) (sub_ne_zero.mpr y))
  have w := q i j l t
  dsimp only at w
  linear_combination w - 2*S l*(b _ _ _ t)

lemma solution.affine (b : solution R S B) (u v : ℝ) :
    solution R S (fun i => u*B i+v*S i) := by
  intro i j l t
  dsimp only
  linear_combination u*(b _ _ _ t)

lemma half_constant (a : distinct R S) (conn : connected R) (b : solution R S B)
    {c : ℝ} (q : solution R S (fun i => 2*S i*B i+S i^2*c)) :
    ∃ d : ℝ, ∀ i, 2*B i+S i*c=d := by
  apply conn
  intro i j l t
  have v := half_step a b q t
  have f : solution R S (fun i => 2*B i+S i*c) := by
    simpa only [mul_comm c] using b.affine 2 c
  exact ⟨v,f.equal a t v⟩

lemma scalar_linear (a : distinct R S) (conn : connected R)
    (b : solution R S B) (j : solution R S J)
    (eq : ∀ i, J i+S i*B i=0) :
    ∃ d : ℝ, ∀ i, B i=d ∧ J i= -d*S i := by
  have q : solution R S (fun i => 2*S i*B i+S i^2*0) := by
    have e : (fun i => 2*S i*B i+S i^2*0) = fun i => (-2)*J i+0*S i := by
      ext i
      linear_combination 2*(eq i)
    rw [e]
    exact j.affine _ _
  obtain ⟨d,v⟩ := half_constant a conn b q
  refine ⟨d/2,fun i => ?_⟩
  have c : B i=d/2 := by linarith only [v i]
  exact ⟨c,by linear_combination eq i - S i*c⟩

/-- Only J + 2SB + S²H = 0 is needed. There is no auxiliary matrix
field, characteristic polynomial, or assumption on atoms of the slopes. -/
theorem scalar_quadratic (a : distinct R S) (conn : connected R)
    (y : solution R S Y₀) (inj : Function.Injective fun i => (S i,Y₀ i))
    (j : solution R S J) (b : solution R S B) (h : solution R S H)
    (eq : ∀ i, J i+2*S i*B i+S i^2*H i=0)
    (w : ∀ i j l, R i j l → H j ≠ H i → recurs R H) :
    ∃ c d : ℝ, ∀ i, H i=c ∧ 2*B i+S i*c=d ∧ J i= -d*S i := by
  have q : solution R S (fun i => 2*S i*B i+S i^2*H i) := by
    have u : (fun i => 2*S i*B i+S i^2*H i) = fun i => -J i := by
      ext i
      linarith only [eq i]
    rw [u]
    exact j.negate
  have x := no_recurrence a y inj b h q
  have same (i j l) (t : R i j l) : H j=H i ∧ H l=H i := by
    have e : H j=H i := Classical.byContradiction fun p => x (w i j l t p)
    exact ⟨e,h.equal a t e⟩
  obtain ⟨c,u⟩ := conn H same
  have q' : solution R S (fun i => 2*S i*B i+S i^2*c) := by
    rw [show (fun i => 2*S i*B i+S i^2*c)=(fun i => 2*S i*B i+S i^2*H i)
      from funext (fun i => by rw [u i])]
    exact q
  obtain ⟨d,v⟩ := half_constant a conn b q'
  refine ⟨c,d,fun i => ⟨u i,v i,?_⟩⟩
  linear_combination eq i - S i*(v i) - S i^2*(u i)

end GreenChords
end

/- # Mixed derivative compatibility is of finite order -/

noncomputable section
open scoped Classical
open Finset

namespace GreenChords

open OrchardRoots OrchardRoots.Web
open OrchardRoots.Motion (P Curve)
open GreenBox GreenEval GreenRect GreenChanges GreenRecords
variable {ι I : Type} [Fintype ι] {X Y : P → ι → ℝ} {a c e : P}
    {x y : I → P} {G : Finset I} {A : Finset P} {T U : Finset Triple}
    {k C K D n r m d : ℕ} {u v s b h : P → ℝ} {t : Triple}
open GreenGrowth (marksOf)
open GreenWindows (patch)
open GreenLattice (clear)
variable {R : I → I → I → Prop} {S H B J Y₀ : I → ℝ} {i j l : I}


lemma constant_times {a b : ℝ} (p : S j ≠ S i) (h : ∀ i, S i*a=b) :
    a=0 ∧ b=0 := by
  have v : (S j-S i)*a=0 := by linear_combination h j - h i
  have u := (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr p)
  exact ⟨u,by simpa [u] using (h i).symm⟩

/-- Two differentiated first-order equations force all second derivatives
to vanish. -/
theorem first_compat (a : distinct R S) (conn : connected R) (t : R i j l)
    (u : solution R S J) (v : solution R S B) (w : solution R S H)
    (p : ∀ i, J i + S i*B i=0) (q : ∀ i, B i + S i*H i=0) :
    ∀ i, J i=0 ∧ B i=0 ∧ H i=0 := by
  obtain ⟨b,hb⟩ := scalar_linear a conn v u p
  obtain ⟨c,hc⟩ := scalar_linear a conn w v q
  have g : ∀ i, S i*c= -b := fun i => by linarith only [(hb i).1,(hc i).2]
  obtain ⟨r,z⟩ := constant_times (a i j l t).1 g
  have h := neg_eq_zero.mp z
  intro x
  exact ⟨by simp [(hb x).2,h],(hb x).1.trans h,(hc x).1.trans r⟩

/-- The two differentiated scalar equations for the four mixed third
derivatives of a field. In the proof, the same middle functions are used
in both equations. -/
theorem second_compat {D₀ : I → ℝ} (a : distinct R S) (conn : connected R)
    (t : R i j l) (y : solution R S Y₀) (inj : Function.Injective fun i => (S i,Y₀ i))
    (u : solution R S J) (v : solution R S B) (w : solution R S H) (z : solution R S D₀)
    (p : ∀ i, J i+2*S i*B i+S i^2*H i=0) (q : ∀ i, B i+2*S i*H i+S i^2*D₀ i=0)
    (r : ∀ i j l, R i j l → H j ≠ H i → recurs R H)
    (d : ∀ i j l, R i j l → D₀ j ≠ D₀ i → recurs R D₀) :
    ∀ i, J i=0 ∧ B i=0 ∧ H i=0 ∧ D₀ i=0 := by
  obtain ⟨c,b,g⟩ := scalar_quadratic a conn y inj u v w p r
  obtain ⟨e,f,h⟩ := scalar_quadratic a conn y inj v w z q d
  have g₁ : ∀ i, S i*e=f-2*c :=
    fun i => by linarith only [(g i).1,(h i).2.1]
  have g₂ : ∀ i, S i*(c-2*f)=b :=
    fun i => by linarith only [(g i).2.1,(h i).2.2]
  obtain ⟨z₁,z₂⟩ := constant_times (a i j l t).1 g₁
  obtain ⟨z₃,z₄⟩ := constant_times (a i j l t).1 g₂
  have z₅ : c=0 := by linarith
  have z₆ : f=0 := by linarith
  intro x
  exact ⟨by simp [(g x).2.2,z₄],by simp [(h x).2.2,z₆],(g x).1.trans z₅,(h x).1.trans z₁⟩

end GreenChords
end
