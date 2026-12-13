import BranchCount

/-! # Degree-bounded elimination for a polynomial test on real algebraic sheets

A polynomial p in t with bivariate coefficients defines the sheets.
The test h may have much higher degree. Away from the zeros of the
leading coefficient of p, the vanishing status of h on these sheets
is locally constant off a plane polynomial with degree linear in
the degree of h. The plane polynomial may also be chosen to avoid a
prescribed irreducible factor when working over that curve.

See lock for the result, eliminate for the monic characteristic
polynomial construction and strip for removing trivial powers.
-/

/- # Coefficient degrees in a polynomial with a plane parameter -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology

abbrev Form := Polynomial Curve

def cost (p : Form) (d : ℕ) := ∀ j, (p.coeff j).totalDegree ≤ d
def bounded (p : Form) (d : ℕ) := p.natDegree ≤ d ∧ cost p d

variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

lemma cost.mono (a : cost p d) (le : d ≤ r) : cost p r :=
  fun i => (a i).trans le

lemma cost.add (a : cost p d) (b : cost h d) : cost (p+h) d := by
  intro i
  rw [Polynomial.coeff_add]
  exact (MvPolynomial.totalDegree_add ..).trans (max_le (a i) (b i))

lemma cost.sub (a : cost p d) (b : cost h d) : cost (p-h) d := by
  intro i
  rw [Polynomial.coeff_sub]
  exact (MvPolynomial.totalDegree_sub ..).trans (max_le (a i) (b i))

lemma cost.mul (a : cost p d) (b : cost h r) : cost (p*h) (d+r) := by
  intro i
  rw [Polynomial.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  exact fun j _ => (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (a j.1) (b j.2))

lemma cost.sum {I : Type} {T : Finset I} {f : I → Form} (a : ∀ i ∈ T, cost (f i) d) :
    cost (∑ i ∈ T, f i) d := by
  intro n
  rw [Polynomial.finsetSum_coeff]
  exact MvPolynomial.totalDegree_finsetSum_le (fun i h => a i h _)

lemma cost.C (a : F.totalDegree ≤ d) : cost (Polynomial.C F) d := by
  intro i
  rw [Polynomial.coeff_C]
  split
  · exact a
  simp

lemma cost.X (d : ℕ) : cost Polynomial.X d := by
  intro i
  rw [Polynomial.coeff_X]
  split <;> simp

lemma cost.zero (d : ℕ) : cost 0 d := by intro i;simp
lemma cost.one (d : ℕ) : cost 1 d := by simpa using cost.C (F:=1) (d:=d) (by simp)

lemma cost.prod {I : Type} {T : Finset I} {f : I → Form} (a : ∀ i ∈ T, cost (f i) d) :
    cost (∏ i ∈ T, f i) (T.card*d) := by
  induction T using Finset.induction_on with
  | empty => simpa using cost.one 0
  | @insert i T hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact (a i (mem_insert_self ..)).mul (ih fun j h => a _ (mem_insert_of_mem h))

lemma bounded.mono (a : bounded p d) (le : d ≤ r) : bounded p r :=
  ⟨a.1.trans le,a.2.mono le⟩

lemma bounded.mul (a : bounded p d) (b : bounded h r) : bounded (p*h) (d+r) :=
  ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add a.1 b.1),a.2.mul b.2⟩

end GreenForms
end

/- # Evaluating a polynomial over the real plane -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

def evalPt (x : P) : Curve →+* ℝ := (MvPolynomial.eval) (atPt x)
def subst (e : P × ℝ) : Form →+* ℝ := Polynomial.eval₂RingHom (evalPt e.1) e.2
def applyAt (p : Form) (e : P × ℝ) := subst e p

lemma evalPt_val (x : P) (F : Curve) : evalPt x F=value F x := rfl
lemma subst_C (e : P × ℝ) (F : Curve) : subst e (Polynomial.C F) = value F e.1 :=
  Polynomial.eval₂_C ..
lemma subst_X (e : P × ℝ) : subst e Polynomial.X=e.2 := Polynomial.eval₂_X ..

lemma map_eval (p : Form) (e : P × ℝ) :
    (p.map (evalPt e.1)).eval e.2 = applyAt p e := Polynomial.eval_map ..

lemma apply_sum (p : Form) (e : P × ℝ) (le : p.natDegree ≤ n) :
    applyAt p e = ∑ i ∈ range (n+1), value (p.coeff i) e.1 * e.2^i :=
  Polynomial.eval₂_eq_sum_range' (evalPt e.1) (Nat.lt_succ_of_le le) _

lemma continuous_apply (p : Form) : Continuous (applyAt p) := by
  have q : applyAt p = fun e =>
      ∑ i ∈ range (p.natDegree+1), value (p.coeff i) e.1 * e.2^i :=
    funext fun _ => apply_sum p _ le_rfl
  rw [q]
  apply continuous_finsetSum
  exact fun i _ => ((GreenGrid.value_cont _).comp continuous_fst).mul (continuous_snd.pow _)

lemma partial_apply (p : Form) (e : P × ℝ) :
    HasDerivAt (fun t => applyAt p (e.1,t)) (applyAt p.derivative e) e.2 := by
  have q := (p.map (evalPt e.1)).hasDerivAt e.2
  rw [Polynomial.derivative_map,map_eval] at q
  have b : (fun t => applyAt p (e.1,t)) = fun t => (p.map (evalPt e.1)).eval t :=
    funext fun t => (map_eval p (e.1,t)).symm
  rw [b]
  exact q

lemma specialized_nonzero (h : value p.leadingCoeff x ≠ 0) : p.map (evalPt x) ≠ 0 := by
  intro e
  apply h
  have q := congrArg (fun t : Polynomial ℝ => t.coeff p.natDegree) e
  simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,evalPt_val,Polynomial.leadingCoeff] using q

lemma vertical_count (h : value p.leadingCoeff x ≠ 0)
    {T : Finset ℝ} (f : ∀ t ∈ T, applyAt p (x,t)=0) : T.card ≤ p.natDegree := by
  let q := p.map (evalPt x)
  have s : T ⊆ q.roots.toFinset := by
    intro t ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (specialized_nonzero h)).mpr
      (show q.eval t=0 from (map_eval p (x,t)).trans (f _ ht)))
  exact (card_le_card s).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))

end GreenForms
end

/- # Degree control for substitutions and differentiation -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

lemma bounded.const (a : F.totalDegree ≤ d) : bounded (Polynomial.C F) d :=
  ⟨by simp,cost.C a⟩
lemma bounded.zero (d : ℕ) : bounded 0 d := ⟨by simp,cost.zero _⟩
lemma bounded.one (d : ℕ) : bounded 1 d := ⟨by simp,cost.one _⟩
lemma bounded.X : bounded Polynomial.X 1 := ⟨by simp,cost.X _⟩

lemma bounded.add (a : bounded p d) (b : bounded h d) : bounded (p+h) d :=
  ⟨Polynomial.natDegree_add_le _ _ |>.trans (max_le a.1 b.1),a.2.add b.2⟩
lemma bounded.sub (a : bounded p d) (b : bounded h d) : bounded (p-h) d :=
  ⟨Polynomial.natDegree_sub_le _ _ |>.trans (max_le a.1 b.1),a.2.sub b.2⟩

lemma bounded.pow (a : bounded p d) (i : ℕ) : bounded (p^i) (i*d) := by
  induction i with
  | zero => rw [pow_zero];exact bounded.one _
  | succ i ih => rw [pow_succ,add_mul,one_mul];exact ih.mul a

lemma bounded.sum {I : Type} {T : Finset I} {f : I → Form} (a : ∀ i ∈ T, bounded (f i) d) :
    bounded (∑ i ∈ T, f i) d :=
  ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i h => (a i h).1),
    cost.sum (fun i h => (a i h).2)⟩

lemma bounded.derivative (a : bounded p d) : bounded p.derivative d := by
  refine ⟨(Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans a.1),?_⟩
  intro i
  rw [Polynomial.coeff_derivative]
  apply (MvPolynomial.totalDegree_mul ..).trans
  have e : (i:Curve)+1=MvPolynomial.C ((i:ℝ)+1) := by simp
  rw [e,MvPolynomial.totalDegree_C,add_zero]
  exact a.2 _

lemma cost.intCast (l : ℤ) : cost (l:Form) 0 := by
  rw [← map_intCast (Polynomial.C : Curve →+* Form)]
  apply cost.C
  rw [← map_intCast (MvPolynomial.C : ℝ →+* Curve),MvPolynomial.totalDegree_C]

lemma cost.neg (a : cost p d) : cost (-p) d := by simpa using (cost.zero d).sub a

lemma cost.leading (a : cost p d) : p.leadingCoeff.totalDegree ≤ d :=
  a p.natDegree

end GreenForms
end

/- # Parameter degree of a matrix characteristic polynomial -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open Matrix
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {U V : Matrix I I Curve}

def entries (U : Matrix I I Curve) (r : ℕ) := ∀ i j, (U i j).totalDegree ≤ r

omit [DecidableEq I] in
lemma entries.mul (a : entries U r) (b : entries V n) : entries (U*V) (r+n) := by
  intro i j
  rw [Matrix.mul_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  exact fun z _ => (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (a i z) (b z j))

lemma entries.pow (a : entries U r) (i : ℕ) : entries (U^i) (i*r) := by
  induction i with
  | zero =>
    intro i j
    rw [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ i ih => rw [pow_succ,add_mul,one_mul];exact ih.mul a

omit [Fintype I] [DecidableEq I] in
lemma entries.smul (a : entries U r) (b : F.totalDegree ≤ n) : entries (F • U) (n+r) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul]
  exact (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add b (a i j))

lemma entries.charpoly (a : entries U r) : cost U.charpoly (Fintype.card I*r) := by
  have b (i j) : cost (charmatrix U i j) r := by
    rw [charmatrix_apply,diagonal_apply]
    apply cost.sub _ (cost.C (a i j))
    split
    · exact cost.X _
    exact cost.zero _
  rw [Matrix.charpoly,Matrix.det_apply']
  apply cost.sum
  intro σ _
  have g : cost (∏ i : I, charmatrix U (σ i) i) (Fintype.card I*r) := by
    simpa only [card_univ] using cost.prod
      (T:=univ) (f:=fun i => charmatrix U (σ i) i) (fun i _ => b _ _)
  simpa only [zero_add] using (cost.intCast (Equiv.Perm.sign σ)).mul g

lemma root_charpoly (U : Matrix I I Curve) (x : P) {v : I → ℝ} (nv : v ≠ 0)
    (eig : (U.map (evalPt x)) *ᵥ v=t • v) :
    applyAt U.charpoly (x,t)=0 := by
  rw [← map_eval,← Matrix.charpoly_map,Matrix.eval_charpoly]
  apply (Matrix.exists_mulVec_eq_zero_iff ..).mp
  refine ⟨v,nv,?_⟩
  rw [Matrix.sub_mulVec,eig]
  simp

end GreenForms
end

/- # A scaled companion matrix for a varying polynomial -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open Matrix
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

def shift (p : Form) : Matrix (Fin p.natDegree) (Fin p.natDegree) Curve :=
  Matrix.of fun i j =>
    if i.val+1 < p.natDegree then (if j.val=i.val+1 then p.leadingCoeff else 0)
    else -p.coeff j.val

lemma shift_entries (a : bounded p d) : entries (shift p) d := by
  intro i j
  rw [shift,Matrix.of_apply]
  split
  · split
    · exact a.2.leading
    simp
  simpa using a.2 j.val

def vector (p : Form) (t : ℝ) (i : Fin p.natDegree) := t^i.val

lemma vector_ne (h : 0 < p.natDegree) (t : ℝ) : vector p t ≠ 0 := by
  intro e
  have := congrFun e ⟨0,h⟩
  simp [vector] at this

lemma last_row (h : applyAt p (x,t)=0) :
    ∑ i : Fin p.natDegree, (-(value (p.coeff i.val) x))*t^i.val =
      value p.leadingCoeff x*t^p.natDegree := by
  rw [apply_sum p _ le_rfl,sum_range_succ,← Fin.sum_univ_eq_sum_range] at h
  simp only [neg_mul,sum_neg_distrib]
  unfold Polynomial.leadingCoeff
  linarith only [h]

lemma shift_eigen (h : applyAt p (x,t)=0) :
    (shift p).map (evalPt x) *ᵥ vector p t = (value p.leadingCoeff x*t) • vector p t := by
  funext i
  rw [mulVec_apply_eq_sum,Pi.smul_apply,smul_eq_mul]
  simp only [Matrix.map_apply,shift,Matrix.of_apply,vector]
  by_cases a : i.val+1 < p.natDegree
  · let j : Fin p.natDegree := ⟨i.val+1,a⟩
    rw [sum_eq_single j]
    · simp [j,a,pow_succ,evalPt_val]
      ring
    · intro l _ ne
      have u : l.val ≠ i.val+1 := fun e => ne (Fin.ext e)
      simp [a,u]
    simp
  have z : i.val+1=p.natDegree := by omega
  simp only [if_neg a,map_neg,evalPt_val]
  have q : t^p.natDegree=t^(i.val+1) := congrArg (fun n : ℕ => t^n) z.symm
  rw [last_row h,q,pow_succ]
  ring

end GreenForms
end

/- # Evaluating a test at a root without division -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open Matrix
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {U V : Matrix I I Curve}

lemma action_smul (x : P) (c : Curve) (U : Matrix I I Curve) :
    (evalPt x).mapMatrix (c • U) = value c x • (evalPt x).mapMatrix U := by
  ext i j
  change evalPt x (c * U i j) = evalPt x c * evalPt x (U i j)
  exact map_mul ..

lemma action_pow (M : Matrix I I ℝ) (v : I → ℝ) (h : M *ᵥ v = s • v) (i : ℕ) :
    (M^i) *ᵥ v = (s^i) • v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,h,smul_smul,pow_succ s]

def scaled (p h : Form) :=
  ∑ i ∈ range (h.natDegree+1), (p.leadingCoeff^(h.natDegree-i) * h.coeff i) • (shift p)^i

lemma scaled_entries (a : bounded p d) (b : bounded h n) :
    entries (scaled p h) (d*n+n) := by
  intro u v
  rw [scaled,Matrix.sum_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have c := (MvPolynomial.totalDegree_pow p.leadingCoeff (h.natDegree-i)).trans
    (Nat.mul_le_mul_left _ a.2.leading)
  have f := (MvPolynomial.totalDegree_mul (p.leadingCoeff^(h.natDegree-i)) (h.coeff i)).trans
    (Nat.add_le_add c (b.2 i))
  have g := ((shift_entries a).pow i).smul f
  apply (g u v).trans
  have e := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))
  linarith only [Nat.mul_le_mul_left d b.1,congrArg (d*·) e]

lemma scaled_eigen (a : applyAt p (x,t)=0) (h : Form) :
    (scaled p h).map (evalPt x) *ᵥ vector p t =
      (value p.leadingCoeff x^h.natDegree * applyAt h (x,t)) • vector p t := by
  have c := action_pow ((evalPt x).mapMatrix (shift p)) (vector p t) (shift_eigen a)
  change (evalPt x).mapMatrix (scaled p h) *ᵥ vector p t = _
  rw [scaled,map_sum,Matrix.sum_mulVec,apply_sum h _ le_rfl,mul_sum,Finset.sum_smul]
  apply sum_congr rfl
  intro i hi
  rw [action_smul,Matrix.smul_mulVec,map_pow,c,smul_smul]
  congr 1
  have e : value (p.leadingCoeff^(h.natDegree-i)*h.coeff i) x =
      value p.leadingCoeff x^(h.natDegree-i)*value (h.coeff i) x := by simp [value]
  have z : value p.leadingCoeff x^(h.natDegree-i) * value p.leadingCoeff x^i =
      value p.leadingCoeff x^h.natDegree := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [e,mul_pow,← z]
  ring

end GreenForms
end

/- # Removing powers of the test value modulo a plane curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
open Matrix
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

lemma strip (n : ℕ) (nz : ¬G ∣ p.coeff n) (cp : cost p d) :
    ∃ h : Form, ¬G ∣ h.coeff 0 ∧ cost h d ∧
      ∀ e : P × ℝ, value G e.1=0 → applyAt p e=0 → e.2 ≠ 0 → applyAt h e=0 := by
  induction n generalizing p with
  | zero => exact ⟨p,nz,cp,fun _ _ h _ => h⟩
  | succ n ih =>
    by_cases v : G ∣ p.coeff 0
    · have a : ¬G ∣ p.divX.coeff n := by rwa [Polynomial.coeff_divX]
      have b : cost p.divX d := fun j => by rw [Polynomial.coeff_divX];exact cp _
      obtain ⟨h,z,c,g⟩ := ih a b
      refine ⟨h,z,c,?_⟩
      intro e eg q t
      apply g e eg _ t
      have f := congrArg (subst e) (Polynomial.divX_mul_X_add p)
      rw [map_add,map_mul,subst_X,subst_C,vanishes_mono v eg,add_zero] at f
      exact (mul_eq_zero.mp (f.trans q)).resolve_right t
    exact ⟨p,v,cp,fun _ _ h _ => h⟩

def toll (d : ℕ) := d*(d+1)

theorem eliminate (f : G=0 ∨ Irreducible G) (a : bounded p d) (pos : 0 < p.natDegree)
    (b : bounded h n) :
    ∃ g : Form, ¬G ∣ g.coeff 0 ∧ cost g (toll d*n) ∧
      ∀ e : P × ℝ, value G e.1=0 → applyAt p e=0 → value p.leadingCoeff e.1 ≠ 0 →
        applyAt h e ≠ 0 → applyAt g (e.1,value p.leadingCoeff e.1 ^ h.natDegree*applyAt h e)=0 := by
  let R := scaled p h
  have v : cost R.charpoly (toll d*n) := by
    apply (scaled_entries a b).charpoly.mono
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ a.1).trans (le_of_eq (by unfold toll;ring))
  have z : ¬G ∣ R.charpoly.coeff R.charpoly.natDegree := by
    change ¬G ∣ R.charpoly.leadingCoeff
    rw [R.charpoly_monic.leadingCoeff]
    rcases f with rfl|ir
    · simp
    exact ir.not_dvd_one
  obtain ⟨g,nz,c,r⟩ := strip _ z v
  refine ⟨g,nz,c,?_⟩
  rintro ⟨x,t⟩ eq u l q
  exact r _ eq (root_charpoly R x (vector_ne pos t) (scaled_eigen u h))
    (mul_ne_zero (pow_ne_zero _ l) q)

end GreenForms
end

/- # A plane polynomial detects changes of the zero status on a sheet -/

noncomputable section
open scoped Classical
open Finset

namespace GreenForms

open GreenBlocks GreenRecords GreenDivide
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open Filter Topology
variable {A M S : Finset P} {k d r m q n j l u w N : ℕ} {a b x y z : P}
    {F G H : Curve} {p h g : Form} {t v s : ℝ} {e : P × ℝ}

def locks (p h : Form) (G F : Curve) :=
  ∀ e : P × ℝ, value G e.1=0 → value F e.1 ≠ 0 → value p.leadingCoeff e.1 ≠ 0 →
    ∀ᶠ u in 𝓝 e, value G u.1=0 → applyAt p u=0 → (applyAt h u=0 ↔ applyAt h e=0)

lemma apply_zero (g : Form) (x : P) : applyAt g (x,0)=value (g.coeff 0) x := by
  rw [← map_eval,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map]
  rfl

theorem lock (f : G=0 ∨ Irreducible G) (a : bounded p d) (pos : 0 < p.natDegree)
    (b : bounded h n) :
    ∃ F : Curve, ¬G ∣ F ∧ F.totalDegree ≤ toll d*n ∧ locks p h G F := by
  obtain ⟨g,nz,c,r⟩ := eliminate f a pos b
  refine ⟨_,nz,c 0,?_⟩
  intro e _ cnz lnz
  by_cases z : applyAt h e=0
  · let arg (u : P × ℝ) :=
      (u.1,value p.leadingCoeff u.1 ^ h.natDegree * applyAt h u)
    have ca : Continuous arg :=
      continuous_fst.prodMk (((GreenGrid.value_cont _).comp continuous_fst).pow _ |>.mul
        (continuous_apply h))
    have non : applyAt g (arg e) ≠ 0 := by
      unfold arg
      rw [z,mul_zero,apply_zero]
      exact cnz
    have m : ∀ᶠ u in 𝓝 e, value p.leadingCoeff u.1 ≠ 0 :=
      ((GreenGrid.value_cont _).comp continuous_fst).continuousAt.eventually_ne lnz
    have q : ∀ᶠ u in 𝓝 e, applyAt g (arg u) ≠ 0 :=
      ((continuous_apply g).comp ca).continuousAt.eventually_ne non
    filter_upwards [m,q] with u hu qu v t
    exact ⟨fun _ => z,fun _ => Classical.byContradiction fun h0 => qu (r u v t hu h0)⟩
  filter_upwards [(continuous_apply h).continuousAt.eventually_ne z] with u hu _ _
  exact iff_of_false hu z


end GreenForms
end
