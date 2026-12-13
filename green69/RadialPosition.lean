import FrameCriterion

/-! # An elementary radial normalization for a finite set of vectors

Suppose every subset of an indexed list of real vectors has
cardinality at most m times its rank. A change of inner product and
individual rescaling produce unit vectors with every row of squared
correlations summing to at most 4m. Their kernel is linear in the
original vectors up to fixed column scaling.

See GreenBalance.normalized and frame. The proof uses only a
rank-one determinant update, an independent set with large total
weight and elementary inequalities. The exponents of the weights
are nonnegative integers.
-/

/- # Rank-one determinant updates for a weighted list of vectors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

def weight (h : I → ℕ) (i : I) := (2:ℝ)^h i

def cov (X : I → ι → ℝ) (A : Finset I) (h : I → ℕ) :=
  (1 : Matrix ι ι ℝ) + ∑ i ∈ A, weight h i • vecMulVec (X i) (X i)

lemma wt_pos (h : I → ℕ) (i : I) : 0 < weight h i := by unfold weight;positivity

lemma cov_pd (X : I → ι → ℝ) (A : Finset I) (h : I → ℕ) : (cov X A h).PosDef := by
  apply PosDef.one.add_posSemidef
  apply posSemidef_sum
  intro i _
  have g : (vecMulVec (X i) (X i)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (X i)
  exact g.smul (wt_pos h i).le

omit [DecidableEq ι] in
lemma dual_nonneg (p : M.PosDef) (u : ι → ℝ) : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
  simpa using p.posSemidef.dotProduct_mulVec_nonneg u

omit [DecidableEq ι] in
lemma dual_sym (p : M.PosDef) (u v : ι → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  have t : Mᵀ=M := by simpa using (show Mᴴ=M from p.isHermitian)
  exact (congrArg (fun N => u ⬝ᵥ (N *ᵥ v)) t.symm).trans (dotProduct_transpose_mulVec ..)

lemma dual_cancel (p : M.PosDef) (u : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ u) = u := by
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det_pos.ne'),one_mulVec]

lemma update (p : M.PosDef) (u : ι → ℝ) (w : ℝ) :
    (M+w • vecMulVec u u).det=M.det*(1+w*(u ⬝ᵥ (M⁻¹ *ᵥ u))) := by
  rw [← smul_vecMulVec,vecMulVec_eq Unit,det_add_replicateCol_mul_replicateRow
    (isUnit_iff_ne_zero.mpr p.det_pos.ne'), det_unique (n:=Unit),Matrix.add_apply,one_apply_eq,Matrix.mul_assoc]
  have e : M⁻¹ * replicateCol Unit (w • u)=replicateCol Unit (M⁻¹ *ᵥ (w • u)) := by
    ext i j
    rfl
  rw [e,replicateRow_mul_replicateCol_apply,mulVec_smul,dotProduct_smul,smul_eq_mul]

omit [Fintype ι] in
lemma cov_insert (X : I → ι → ℝ) (h : I → ℕ) (g : a ∉ A) :
    cov X (insert a A) h=cov X A h+weight h a • vecMulVec (X a) (X a) := by
  rw [cov,cov,sum_insert g,add_left_comm,add_comm]

end GreenBalance
end

/- # A separator gives a uniform lower bound for a rank-one update -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

lemma to_dot (f : (ι → ℝ) →ₗ[ℝ] ℝ) : ∃ v, ∀ x : ι → ℝ, x ⬝ᵥ v = f x := by
  refine ⟨fun i => f (fun j => if i=j then 1 else 0),?_⟩
  intro x
  exact (LinearMap.pi_apply_eq_sum_univ f x).symm

lemma sep (t : X a ∉ Submodule.span ℝ (X '' (↑A : Set I))) :
    ∃ v, X a ⬝ᵥ v ≠ 0 ∧ ∀ i ∈ A, X i ⬝ᵥ v=0 := by
  obtain ⟨f,n,k⟩ := Submodule.exists_le_ker_of_notMem t
  obtain ⟨v,e⟩ := to_dot f
  refine ⟨v,by rwa [e],?_⟩
  intro i hi
  rw [e]
  exact k (Submodule.subset_span (Set.mem_image_of_mem X hi))

omit [DecidableEq ι] in
lemma positive (p : M.PosDef) (u : ι → ℝ) (nz : u ≠ 0) : 0 < u ⬝ᵥ (M *ᵥ u) := by
  simpa using p.dotProduct_mulVec_pos nz

omit [DecidableEq ι] in
lemma cauchy (p : M.PosDef) (u v : ι → ℝ) :
    (u ⬝ᵥ (M *ᵥ v))^2 ≤ (u ⬝ᵥ (M *ᵥ u))*(v ⬝ᵥ (M *ᵥ v)) := by
  by_cases z : v=0
  · simp [z]
  have e := dual_nonneg p ((v ⬝ᵥ (M *ᵥ v)) • u - (u ⬝ᵥ (M *ᵥ v)) • v)
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,dual_sym p v u] at e
  apply le_of_mul_le_mul_left _ (positive p _ z)
  linarith only [e]

lemma fixed (h : I → ℕ) (z : ∀ i ∈ A, X i ⬝ᵥ v=0) :
    cov X A h *ᵥ v = v := by
  rw [cov,add_mulVec,one_mulVec,sum_mulVec]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro i g
  rw [smul_mulVec,vecMulVec_mulVec,z i g]
  simp

lemma base_lower (t : X a ∉ Submodule.span ℝ (X '' (↑A : Set I))) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : I → ℕ, d ≤ X a ⬝ᵥ ((cov X A h)⁻¹ *ᵥ X a) := by
  obtain ⟨v,n,f⟩ := sep t
  have vn : v ≠ 0 := by intro e;apply n;simp [e]
  have l : 0 < v ⬝ᵥ v := by simpa using positive PosDef.one v vn
  refine ⟨(X a ⬝ᵥ v)^2 / (v ⬝ᵥ v),div_pos (sq_pos_of_ne_zero n) l,?_⟩
  intro h
  apply (div_le_iff₀ l).mpr
  have p := cov_pd X A h
  have b : (cov X A h)⁻¹ *ᵥ v=v := by
    conv_lhs => rhs; rw [← fixed h f]
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.det_pos.ne'),one_mulVec]
  simpa only [b] using cauchy p.inv (X a) v

end GreenBalance
end

/- # Volume contributed by any independent subset -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

def level (A : Finset I) (h : I → ℕ) := ∑ i ∈ A, h i

lemma det_mono (X : I → ι → ℝ) (h : I → ℕ) (s : B ⊆ A) :
    (cov X B h).det ≤ (cov X A h).det := by
  suffices q : ∀ T, (cov X B h).det ≤ (cov X (T ∪ B) h).det by
    simpa [union_eq_left.mpr s] using q A
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T _ ih =>
    rw [insert_union]
    by_cases g : a ∈ T ∪ B
    · rwa [insert_eq_of_mem g]
    rw [cov_insert X h g,update (cov_pd ..)]
    apply ih.trans
    have e := dual_nonneg (cov_pd X (T ∪ B) h).inv (X a)
    exact le_mul_of_one_le_right (cov_pd ..).det_pos.le (le_add_of_nonneg_right
      (mul_nonneg (wt_pos h a).le e))

lemma independent_price (w : LinearIndepOn ℝ X (↑B : Set I)) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : I → ℕ, c*2^(level B h) ≤ (cov X B h).det := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by intro h;simp [level,cov]⟩
  | @insert a T g ih =>
    rw [coe_insert,linearIndepOn_insert (show a ∉ (↑T : Set I) from g)] at w
    obtain ⟨c,p,b⟩ := ih w.1
    obtain ⟨d,q,l⟩ := base_lower w.2
    refine ⟨c*d,mul_pos p q,?_⟩
    intro h
    rw [cov_insert X h g,update (cov_pd ..)]
    have e : level (insert a T) h = h a + level T h := sum_insert g
    rw [e,pow_add,show (2:ℝ)^h a=weight h a from rfl]
    calc
      _ = c*2^(level T h)*(weight h a*d) := by ring
      _ ≤ _ := mul_le_mul (b h) ((mul_le_mul_of_nonneg_left (l h) (wt_pos h a).le).trans
        (le_add_of_nonneg_left zero_le_one)) (mul_pos (wt_pos ..) q).le (cov_pd ..).det_pos.le

lemma uniform_price (X : I → ι → ℝ) (A : Finset I) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ⊆ A, LinearIndepOn ℝ X (↑B : Set I) →
      ∀ h : I → ℕ, c*2^(level B h) ≤ (cov X A h).det := by
  let W := A.powerset.filter fun (S : Finset I) => LinearIndepOn ℝ X (↑S : Set I)
  have f (B) (g : B ∈ W) := independent_price (B:=B) (X:=X) (mem_filter.mp g).2
  choose! c p t using f
  have v : W.Nonempty := ⟨∅,by simp [W]⟩
  obtain ⟨U,u,z⟩ := W.exists_min_image c v
  refine ⟨c U,p U u,?_⟩
  intro B s b h
  have w : B ∈ W := mem_filter.mpr ⟨mem_powerset.mpr s,b⟩
  exact (mul_le_mul_of_nonneg_right (z B w) (by positivity)).trans
    ((t B w h).trans (det_mono X h s))

end GreenBalance
end

/- # Extending a prescribed independent set to a basis -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
open Submodule Module
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

def vRank (X : I → ι → ℝ) (A : Finset I) := finrank ℝ (span ℝ (X '' (↑A : Set I)))

def spread (X : I → ι → ℝ) (A : Finset I) (m : ℕ) :=
  ∀ B ⊆ A, B.card ≤ m*vRank X B

omit [Fintype ι] [DecidableEq ι] in
lemma vRank_eq (t : LinearIndepOn ℝ X (↑S : Set I)) : vRank X S=S.card := by
  let f (i : ↥S) := X i
  have e : Set.range f = X '' (↑S : Set I) := by
    ext x
    exact ⟨fun ⟨i,u⟩ => ⟨i,i.property,u⟩,fun ⟨i,a,u⟩ => ⟨⟨i,a⟩,u⟩⟩
  unfold vRank
  rw [← e,finrank_span_eq_card (show LinearIndependent ℝ f from t),Fintype.card_coe]

omit [DecidableEq ι] in
lemma extend_family (s : B ⊆ A) (b : LinearIndepOn ℝ X (↑B : Set I)) :
    ∃ T : Finset I, B ⊆ T ∧ T ⊆ A ∧ LinearIndepOn ℝ X (↑T : Set I) ∧ vRank X A ≤ T.card := by
  let W := A.powerset.filter fun (T : Finset I) => B ⊆ T ∧ LinearIndepOn ℝ X (↑T : Set I)
  have w : B ∈ W := mem_filter.mpr ⟨mem_powerset.mpr s,Subset.rfl,b⟩
  obtain ⟨T,u,z⟩ := W.exists_max_image Finset.card ⟨B,w⟩
  obtain ⟨v,q,t⟩ := mem_filter.mp u
  have l := mem_powerset.mp v
  refine ⟨T,q,l,t,?_⟩
  rw [← vRank_eq t]
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  by_contra g
  have ne : a ∉ T := fun h => g (subset_span (Set.mem_image_of_mem X h))
  have p : insert a T ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha l),q.trans (subset_insert ..),?_⟩
    rw [coe_insert]
    exact (linearIndepOn_insert (show a ∉ (↑T : Set I) from ne)).mpr ⟨t,g⟩
  have h := z _ p
  rw [card_insert_of_notMem ne] at h
  omega

end GreenBalance
end

/- # An independent subset with a large total exponent -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
open Submodule Module
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

lemma level_drop (A : Finset I) (h : I → ℕ) (g : ∀ i ∈ A, 0 < h i) :
    level A h = A.card+level A (fun i => h i-1) := by
  have v := sum_congr (s₁:=A) rfl (fun i w => show h i=1+(h i-1) by have := g i w;omega)
  simpa only [level,sum_add_distrib,sum_const,smul_eq_mul,mul_one] using v

omit [DecidableEq ι] in
lemma independent_weight (s : spread X A m) (b : ∀ i ∈ A, h i ≤ r) :
    ∃ B ⊆ A, LinearIndepOn ℝ X (↑B : Set I) ∧ level A h ≤ m*level B h := by
  induction r generalizing A h with
  | zero =>
    have t : level A h = 0 := sum_eq_zero fun i u => Nat.eq_zero_of_le_zero (b i u)
    exact ⟨∅,empty_subset _,by simp,by simp [t]⟩
  | succ r ih =>
    let P := A.filter fun i => 0 < h i
    have ps : P ⊆ A := filter_subset ..
    have ph (i) (z : i ∈ P) : 0 < h i := (mem_filter.mp z).2
    let l (i) := h i-1
    have bs : spread X P m := fun T sub => s T (sub.trans ps)
    obtain ⟨B,hb,c,t⟩ := ih (h:=l) bs
      (fun i g => Nat.sub_le_iff_le_add.mpr (b i (ps g)))
    obtain ⟨V,u,w,e,y⟩ := extend_family hb c
    refine ⟨V,w.trans ps,e,?_⟩
    have q : level P h=level A h := by
      exact sum_subset ps (fun i a n => by
        by_contra x;exact n (mem_filter.mpr ⟨a,Nat.pos_of_ne_zero x⟩))
    rw [← q,level_drop P h ph,level_drop V h (fun i a => ph i (w a)),mul_add]
    exact Nat.add_le_add ((s P ps).trans (Nat.mul_le_mul_left _ y))
      (t.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg u (by intros;omega))))

lemma price (s : spread X A m) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : I → ℕ,
      c*2^(level A h) ≤ (cov X A h).det^m := by
  obtain ⟨c,p,t⟩ := uniform_price X A
  refine ⟨c^m,pow_pos p m,?_⟩
  intro h
  obtain ⟨B,u,l,y⟩ := independent_weight s (h:=h) (r:=level A h)
    (fun i a => single_le_sum (f:=h) (fun _ _ => Nat.zero_le _) a)
  apply le_trans _ (pow_le_pow_left₀ (mul_nonneg p.le (by positivity)) (t B u l h) m)
  rw [mul_pow,← pow_mul,mul_comm (level B h)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) y) (by positivity)

end GreenBalance
end

/- # A multiplicative gain when a diagonal entry is too small -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

def limit (m : ℕ) := 1/(4*(m:ℝ))
def step (m : ℕ) := 1+limit m

lemma step_pos (m : ℕ) : 0 < step m := by unfold step limit;positivity

lemma step_pow (hp : 0 < m) : (step m)^m < 2 := by
  let t := limit m
  have p : (1:ℝ) ≤ m := by exact_mod_cast hp
  have l : t ≤ 1/4 := by
    unfold t limit
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e : (m:ℝ)*t=1/4 := by
    unfold t limit
    have q : (m:ℝ) ≠ 0 := by positivity
    field_simp
  have b : (3:ℝ)/4 ≤ (1-t)^m := by
    have w := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith) m
    rw [← sub_eq_add_neg,mul_neg,e] at w
    linarith
  have a : (step m)^m*(1-t)^m ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg (step_pos m).le (by linarith))
    change (1+t)*(1-t) ≤ 1
    linarith only [sq_nonneg t]
  linarith only [a,mul_le_mul_of_nonneg_left b (pow_pos (step_pos m) m).le]

def raise (h : I → ℕ) (a i : I) := if i=a then h i+1 else h i

lemma increase (h : I → ℕ) (g : a ∈ A) :
    level A (raise h a) = level A h+1 := by
  have e (i) : raise h a i=h i+if i=a then 1 else 0 := by simp [raise];split <;> simp
  simp [level,e,sum_add_distrib,g]

omit [Fintype ι] in
lemma increased_matrix (X : I → ι → ℝ) (h : I → ℕ) (g : a ∈ A) :
    cov X A (raise h a) = cov X A h+weight h a • vecMulVec (X a) (X a) := by
  have e (i) : weight (raise h a) i • vecMulVec (X i) (X i) =
      weight h i • vecMulVec (X i) (X i) +
        if i=a then weight h a • vecMulVec (X a) (X a) else 0 := by
    by_cases q : i=a
    · subst i
      simp only [raise,weight,if_true,pow_succ,mul_two,add_smul]
    simp [weight,raise,q]
  simp only [cov,e,sum_add_distrib,sum_ite_eq',g,if_true,add_assoc]

end GreenBalance
end

/- # Positive uniform leverage from the rank bound on all subsets -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

def dot (M : Matrix ι ι ℝ) (u v : ι → ℝ) := u ⬝ᵥ (M *ᵥ v)

def enough (X : I → ι → ℝ) (A : Finset I) (m : ℕ) (h : I → ℕ) :=
  ∀ i ∈ A, limit m ≤ weight h i * dot (cov X A h)⁻¹ (X i) (X i)

theorem leverage (p : 0 < m) (s : spread X A m) : ∃ h : I → ℕ, enough X A m h := by
  by_contra v
  let B := (cov X A (fun _ => 0)).det
  have bp : 0 < B := (cov_pd ..).det_pos
  have g : ∀ r : ℕ, ∃ h : I → ℕ, level A h=r ∧ (cov X A h).det ≤ B*(step m)^r := by
    intro r
    induction r with
    | zero =>
      let h : I → ℕ := fun _ => 0
      refine ⟨h,by simp [h,level],?_⟩
      simp [B,h]
    | succ r ih =>
      obtain ⟨h,e,b⟩ := ih
      have n : ¬enough X A m h := fun l => v ⟨h,l⟩
      unfold enough at n
      push Not at n
      obtain ⟨i,a,w⟩ := n
      refine ⟨raise h i,by rw [increase h a,e],?_⟩
      rw [increased_matrix X h a,update (cov_pd ..),pow_succ,← mul_assoc]
      exact mul_le_mul b (add_le_add_right w.le _) (add_nonneg zero_le_one
        (mul_nonneg (wt_pos h i).le (dual_nonneg (cov_pd ..).inv _))) (mul_pos bp (pow_pos (step_pos m) _)).le
  obtain ⟨c,hc,z⟩ := price s
  obtain ⟨r,lt⟩ := exists_pow_lt_of_lt_one (div_pos hc (pow_pos bp m))
    (show (step m)^m/2 < 1 by linarith only [step_pow p])
  obtain ⟨h,e,b⟩ := g r
  have l := (z h).trans (pow_le_pow_left₀ (cov_pd ..).det_pos.le b m)
  rw [e,mul_pow,← pow_mul,mul_comm r, pow_mul] at l
  rw [div_pow] at lt
  have q := (div_lt_div_iff₀ (by positivity) (pow_pos bp m)).mp lt
  linarith only [q,l]

end GreenBalance
end

/- # The scaled vectors have bounded squared correlations -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

omit [DecidableEq ι] in
lemma outer_apply (u v : ι → ℝ) :
    (vecMulVec u u) *ᵥ v = (u ⬝ᵥ v) • u := by
  ext i
  simp only [mulVec,vecMulVec_apply,dotProduct,Pi.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intros
  ring

lemma covariance (X : I → ι → ℝ) (A : Finset I) (h : I → ℕ) (u : ι → ℝ) :
    u ⬝ᵥ (cov X A h *ᵥ u) =
      u ⬝ᵥ u + ∑ i ∈ A, weight h i * (X i ⬝ᵥ u)^2 := by
  rw [cov,add_mulVec,one_mulVec,dotProduct_add,sum_mulVec,dotProduct_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [smul_mulVec,outer_apply,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm u (X i),sq]

lemma mass_le (X : I → ι → ℝ) (A : Finset I) (h : I → ℕ) (u : ι → ℝ) :
    ∑ i ∈ A, weight h i * dot (cov X A h)⁻¹ (X i) u ^ 2 ≤ dot (cov X A h)⁻¹ u u := by
  have b := covariance X A h ((cov X A h)⁻¹ *ᵥ u)
  rw [dual_cancel (cov_pd ..),dotProduct_comm _ u] at b
  exact le_of_le_of_eq (le_add_of_nonneg_left (sum_nonneg fun _ _ => mul_self_nonneg _)) b.symm

def coefficient (M : Matrix ι ι ℝ) (u : ι → ℝ) := (Real.sqrt (dot M u u))⁻¹
def unit (M : Matrix ι ι ℝ) (u : ι → ℝ) := coefficient M u • u

omit [DecidableEq ι] in
lemma unit_dot (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    dot M (unit M u) v=coefficient M u * dot M u v := by
  rw [unit,dot,smul_dotProduct,smul_eq_mul];rfl

omit [DecidableEq ι] in
lemma unit_one (t : 0 < dot M u u) : dot M (unit M u) (unit M u)=1 := by
  rw [unit_dot,unit,coefficient]
  unfold dot at *
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
    Real.sq_sqrt t.le,inv_mul_cancel₀ t.ne']

lemma diag_pos (p : 0 < m) (g : enough X A m h) (s : a ∈ A) :
    0 < dot (cov X A h)⁻¹ (X a) (X a) := by
  have e := lt_of_lt_of_le (show 0 < limit m by unfold limit;positivity) (g a s)
  exact pos_of_mul_pos_right e (wt_pos ..).le

lemma bound_coeff (p : 0 < m) (g : enough X A m h) (s : a ∈ A) :
    coefficient (cov X A h)⁻¹ (X a)^2 ≤ (4*(m:ℝ))*weight h a := by
  have e := diag_pos p g s
  rw [coefficient,inv_pow,Real.sq_sqrt e.le,inv_le_iff_one_le_mul₀ e]
  have v := (div_le_iff₀ (by positivity : 0 < 4*(m:ℝ))).mp (g a s)
  linarith only [v]

end GreenBalance
end

/- # Two unit vectors strongly correlated with a third -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

lemma triangle_number {x y z : ℝ} (a : 3 ≤ 4*x^2) (b : 3 ≤ 4*y^2)
    (p : (x+y)^2 ≤ 1+z+(z+1)) (q : (x-y)^2 ≤ 1-z-(z-1)) :
    1 ≤ 4*z^2 := by
  have e : 9 ≤ 16*(x*y)^2 := by
    linarith only [mul_le_mul a b (by norm_num) (by positivity)]
  rcases le_total (x*y) 0 with l|l
  · have u : x*y ≤ -3/4 := by nlinarith only [e,l]
    have v : z ≤ -1/2 := by linarith only [u,q,a,b]
    nlinarith
  have u : 3/4 ≤ x*y := by nlinarith only [e,l]
  have v : 1/2 ≤ z := by linarith only [u,p,a,b]
  nlinarith

omit [DecidableEq ι] in
lemma unit_triangle (p : M.PosDef) (x : dot M u u=1) (y : dot M v v=1)
    (z : dot M w w=1) (a : 3 ≤ 4*dot M u v^2) (b : 3 ≤ 4*dot M u w^2) :
    1 ≤ 4*dot M v w^2 := by
  apply triangle_number a b
  · have q := cauchy p u (v+w)
    unfold dot at *
    simpa only [mulVec_add,dotProduct_add,add_dotProduct,dual_sym p w v,x,y,z,one_mul] using q
  have q := cauchy p u (v-w)
  unfold dot at *
  simpa only [mulVec_sub,dotProduct_sub,sub_dotProduct,dual_sym p w v,x,y,z,one_mul] using q

lemma summed_bound (p : 0 < m) (g : enough X A m h) (s : a ∈ A) :
    let N := (cov X A h)⁻¹
    ∑ i ∈ A, dot N (unit N (X a)) (unit N (X i)) ^ 2 ≤ 4*(m:ℝ) := by
  intro N
  let u := unit N (X a)
  have f : N.PosDef := (cov_pd ..).inv
  have e : dot N u u=1 := unit_one (diag_pos p g s)
  calc
    _ ≤ ∑ i ∈ A, 4*(m:ℝ)*(weight h i*dot N (X i) u^2) := by
      apply sum_le_sum
      intro i w
      rw [show dot N u (unit N (X i))=dot N (unit N (X i)) u from dual_sym f ..,
        unit_dot,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound_coeff p g w) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      have h := mass_le X A h u
      rw [show dot (cov X A _)⁻¹ u u=1 from e] at h
      exact mul_le_of_le_one_right (by positivity) h

end GreenBalance
end

/- # Normalized kernels with a controlled row space -/

noncomputable section
open scoped Classical
open Finset

namespace GreenBalance

open Matrix
open scoped Matrix
open OrchardRoots GreenFrames
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S : Finset I} {m r d : ℕ} {u v w : ι → ℝ} {M : Matrix ι ι ℝ}
    {X : I → ι → ℝ} {h : I → ℕ} {a b c : I}

/-- Only the dimension condition on subsets is needed. The scaling is
common to the rows and all remaining dependence is linear. -/
theorem normalized (p : 0 < m) (s : spread X A m) :
    ∃ (M : Matrix ι ι ℝ) (r : I → ℝ), M.PosDef ∧
      (∀ a ∈ A, 0 < r a) ∧
      (∀ a ∈ A, dot M (r a • X a) (r a • X a)=1) ∧
      ∀ a ∈ A, ∑ b ∈ A, dot M (r a • X a) (r b • X b)^2 ≤ 4*(m:ℝ) := by
  obtain ⟨h,g⟩ := leverage p s
  refine ⟨(cov X A h)⁻¹,fun a => coefficient (cov X A h)⁻¹ (X a),(cov_pd ..).inv,?_,?_,?_⟩
  · intro a ha
    exact inv_pos.mpr (Real.sqrt_pos.mpr (diag_pos p g ha))
  · exact fun a ha => unit_one (diag_pos p g ha)
  exact fun a ha => summed_bound p g ha

open OrchardRoots.Motion OrchardRoots.Web

theorem frame {A : Finset P} {X : P → ι → ℝ} (p : 0 < m) (s : spread X A m) :
    ∃ (f : P → P → ℝ) (r : P → ℝ), IsFrame A m f ∧ (∀ a ∈ A, 0 < r a) ∧
      ∀ a : P, ∃ w : ι → ℝ, ∀ b : P, f a b=r b * (X b ⬝ᵥ w) := by
  obtain ⟨M,r,q,z,e,b⟩ := normalized p s
  let f (i j : P) := dot M (r i • X i) (r j • X j)
  refine ⟨f,r,⟨e,?_,?_,b,?_⟩,z,?_⟩
  · exact fun _ _ _ _ => dual_sym q ..
  · intro i hi j hj
    change dot M _ _ ^2 ≤ 1
    have v := cauchy q (r i • X i) (r j • X j)
    simpa only [← show ∀ u v, dot M u v=u ⬝ᵥ (M *ᵥ v) from fun _ _ => rfl,
      e i hi,e j hj,mul_one] using v
  · exact fun i hi j hj k hk => unit_triangle q (e i hi) (e j hj) (e k hk)
  intro i
  refine ⟨M *ᵥ (r i • X i),?_⟩
  intro j
  unfold f dot
  rw [dual_sym q,smul_dotProduct,smul_eq_mul]


end GreenBalance
end
