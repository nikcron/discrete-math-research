import SeedOrdinates

/-! # Small integer models preserving all bounded linear tests

Pick a nonsingular integer matrix in the coefficient box with as
many rows annihilating the real vector as possible. A test vanishes
if and only if its replacement determinants at all remaining rows
vanish. Those determinants are signed digits bounded by a known
number. Record them in a single integer using powers of a larger
base and Cramer's rule.

Theorem GreenAxis.specialize applies to an arbitrary finite real
vector. Theorem GreenAxis.preserve replaces all ordinates given by
small rational linear forms by rational numbers of bounded height,
preserving every small linear test on at most five of them. This is
the second step of the one-projection case of Green 69.
-/

/- # Cramer coordinates with small signed digits -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open Matrix
variable {m H n D : ℕ} {c b : Fin m → ℤ} {ω : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}

/-- Signed digits smaller in absolute value than the base cannot
give a nontrivial representation of zero. -/
lemma digits_zero (dp : 0 < D) (size : ∀ i, (c i).natAbs < D)
    (e : ∑ i, c i*(D:ℤ)^i.val = 0) : ∀ i, c i=0 := by
  induction m with
  | zero => intro i;exact Fin.elim0 i
  | succ m ih =>
    let b (i : Fin m) := c i.succ
    have q : c 0 + (∑ i, b i*(D:ℤ)^i.val)*(D:ℤ)=0 := by
      rw [sum_mul]
      simpa only [Fin.sum_univ_succ (n:=m),Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,
        ← mul_assoc,b] using e
    have h : (D:ℤ) ∣ c 0 := by
      exact ⟨-(∑ i, b i*(D:ℤ)^i.val),by linarith only [q]⟩
    have x := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using size 0)
    rw [x,zero_add] at q
    intro i
    cases i using Fin.cases with
    | zero => exact x
    | succ i =>
      exact ih (c:=b) (fun j => size j.succ)
        ((mul_eq_zero.mp q).resolve_right (by positivity)) i

def limit (m H : ℕ) := m.factorial*H^m

def short (H : ℕ) (c : Fin m → ℤ) := ∀ j, (c j).natAbs ≤ H

def box (H : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) := ∀ i, short H (M i)

lemma box.det (h : box H M) : M.det.natAbs ≤ limit m H := by
  have b (i j) : |M i j| ≤ (H:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h i j
  simpa only [Fintype.card_fin,limit] using GreenGrid.det_size b

lemma box.row (h : box H M) (g : short H c) (i : Fin m) :
    box H (M.updateRow i c) := by
  intro j
  by_cases e : j=i
  · rw [e,updateRow_self]
    exact g
  rw [updateRow_ne e]
  exact h j

lemma box.entry (h : box H M) (g : short H c) (i : Fin m) :
    (M.transpose.cramer c i).natAbs ≤ limit m H := by
  rw [cramer_transpose_apply]
  exact (h.row g i).det

lemma box.cramer (h : box H M) (f : short D b) : short (limit m (H+D)) (M.cramer b) := by
  intro j
  rw [cramer_apply]
  apply box.det
  intro i l
  by_cases e : l=j
  · rw [e,updateCol_self]
    exact (f i).trans (Nat.le_add_left _ _)
  rw [updateCol_ne e]
  exact (h i l).trans (Nat.le_add_right ..)

end GreenAxis
end

/- # Choosing independent short rows with as many vanishing tests as possible -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open Matrix
variable {m H n D : ℕ} {c b : Fin m → ℤ} {ω : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}

def killed (ω : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℤ) :=
  univ.filter fun i => applyRow (M i) ω = 0

def best (ω : Fin m → ℝ) (H : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) :=
  box H M ∧ M.det ≠ 0 ∧ ∀ A, box H A → A.det ≠ 0 →
    (killed ω A).card ≤ (killed ω M).card

lemma exists_best (ω : Fin m → ℝ) (hp : 0 < H) : ∃ M, best ω H M := by
  let ok (r : ℕ) := ∃ A : Matrix (Fin m) (Fin m) ℤ,
    box H A ∧ A.det ≠ 0 ∧ (killed ω A).card = r
  have one : ok (killed ω 1).card := by
    refine ⟨1,?_,by simp,rfl⟩
    intro i j
    rw [Matrix.one_apply]
    split <;> simp [show 1 ≤ H from hp]
  have bd (A) : (killed ω A).card ≤ m := by
    simpa using card_le_univ (killed ω A)
  obtain ⟨A,h,nz,e⟩ := Nat.findGreatest_spec (P:=ok) (bd 1) one
  refine ⟨A,h,nz,?_⟩
  intro M u v
  rw [e]
  exact Nat.le_findGreatest (P:=ok) (bd M) ⟨M,u,v,rfl⟩

lemma best.annihilates (be : best ω H M) (g : short H c) (a : applyRow c ω=0)
    (hi : i ∉ killed ω M) : M.transpose.cramer c i = 0 := by
  rw [cramer_transpose_apply]
  by_contra nz
  have z := be.2.2 _ (be.1.row g i) nz
  apply z.not_gt
  apply card_lt_card
  refine ⟨?_,fun sub => hi (sub (show i ∈ killed ω (M.updateRow i c) from
    mem_filter.mpr ⟨mem_univ _,by rw [updateRow_self];exact a⟩))⟩
  intro j hj
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  exact mem_filter.mpr ⟨mem_univ _,by rw [updateRow_ne ne];exact (mem_filter.mp hj).2⟩

lemma linear_id (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → ℤ) (j : Fin m) :
    ∑ i, M.transpose.cramer c i * M i j = M.det * c j := by
  have a := congrFun (Matrix.mulVec_cramer M.transpose c) j
  simp only [Matrix.mulVec,dotProduct,transpose_apply,Pi.smul_apply,smul_eq_mul,det_transpose] at a
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans a

lemma combine_real (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → ℤ) (ω : Fin m → ℝ) :
    ∑ i, (M.transpose.cramer c i:ℝ)*applyRow (M i) ω =
      (M.det:ℝ)*applyRow c ω := by
  unfold applyRow
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  exact congrArg (· * ω j) (by exact_mod_cast linear_id M c j :
    ∑ i, (M.transpose.cramer c i:ℝ)*M i j = (M.det:ℝ)*c j)

lemma best.criterion (be : best ω H M) (g : short H c) :
    applyRow c ω = 0 ↔ ∀ i ∉ killed ω M, M.transpose.cramer c i = 0 := by
  refine ⟨fun h _ e => be.annihilates g h e,?_⟩
  intro h
  have z : (M.det:ℝ)*applyRow c ω = 0 := by
    rw [← combine_real]
    apply sum_eq_zero
    intro i _
    by_cases v : i ∈ killed ω M
    · rw [(mem_filter.mp v).2,mul_zero]
    rw [h _ v,Int.cast_zero,zero_mul]
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast be.2.1)

end GreenAxis
end

/- # Preserve every short integer linear test simultaneously -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open Matrix
variable {m H n D : ℕ} {c b : Fin m → ℤ} {ω : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}

def intRow (c z : Fin m → ℤ) := ∑ j, c j*z j

lemma cramer_row (M : Matrix (Fin m) (Fin m) ℤ) (nz : M.det ≠ 0) (c b : Fin m → ℤ) :
    intRow c (M.cramer b) = intRow (M.transpose.cramer c) b := by
  apply mul_left_cancel₀ nz
  have eq (i : Fin m) : intRow (M i) (M.cramer b) = M.det * b i :=
    congrFun (mulVec_cramer M b) i
  calc
    _ = ∑ i, M.transpose.cramer c i * intRow (M i) (M.cramer b) := by
      unfold intRow
      simp_rw [mul_sum,← mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,linear_id]
    _ = _ := by
      simp_rw [eq]
      rw [intRow,mul_sum]
      exact sum_congr rfl fun _ _ => by ring

def symbols (H : ℕ) (Z : Finset (Fin m)) (i : Fin m) : ℤ :=
  if i ∈ Z then 0 else ((limit m H:ℤ)+1)^i.val

lemma symbols_short (H : ℕ) (Z : Finset (Fin m)) :
    short ((limit m H+1)^m) (symbols H Z) := by
  intro i
  unfold symbols
  split
  · simp
  rw [Int.natAbs_pow]
  simpa only [← Nat.cast_add_one,Int.natAbs_natCast] using
    (Nat.pow_le_pow_right (Nat.succ_pos (limit m H)) i.isLt.le)

lemma symbols_vanish {Z : Finset (Fin m)} (h : short (limit m H) c) :
    intRow c (symbols H Z) = 0 ↔ ∀ i ∉ Z, c i = 0 := by
  constructor
  · intro z
    let f (i : Fin m) := if i ∈ Z then 0 else c i
    have s (i) : (f i).natAbs < limit m H+1 := by
      unfold f
      split
      · simp
      exact Nat.lt_succ_of_le (h i)
    have e : ∑ i, f i*((limit m H+1:ℕ):ℤ)^i.val = 0 := by
      apply Eq.trans _ z
      apply sum_congr rfl
      intro i _
      by_cases q : i ∈ Z <;> simp [f,symbols,q]
    intro i hi
    simpa [f,hi] using digits_zero (Nat.succ_pos _) s e i
  intro q
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ Z
  · simp [symbols,hi]
  rw [q _ hi,zero_mul]

def maxCoord (m H : ℕ) := limit m (H+(limit m H+1)^m)

/-- A finite real vector can be specialized to integers with an explicit
magnitude bound while preserving the exact kernel on the coefficient box. -/
theorem specialize (ω : Fin m → ℝ) (hp : 0 < H) :
    ∃ z : Fin m → ℤ, short (maxCoord m H) z ∧
      ∀ c, short H c → (applyRow c ω=0 ↔ intRow c z=0) := by
  obtain ⟨M,h⟩ := exists_best ω hp
  let Z := killed ω M
  refine ⟨M.cramer (symbols H Z),h.1.cramer (symbols_short _ _),?_⟩
  intro c hc
  rw [cramer_row _ h.2.1,symbols_vanish (fun i => h.1.entry hc i)]
  exact h.criterion hc

end GreenAxis
end

/- # Integer certificate rows for bounded families of rational linear forms -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open Matrix
variable {m H n D : ℕ} {c b : Fin m → ℤ} {ω : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}

lemma sum_height {I : Type} (S : Finset I) (f : I → ℤ)
    (h : ∀ i ∈ S, (f i).natAbs ≤ H) :
    (∑ i ∈ S, f i).natAbs ≤ S.card*H := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (T.card*H)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h _ (mem_insert_self ..))
      (ih fun _ q => h _ (mem_insert_of_mem q)))

lemma intRow_size (h : short H c) (k : short D b) :
    (intRow c b).natAbs ≤ m*(H*D) := by
  have v := sum_height univ (fun j => c j*b j) (H:=H*D)
    (fun j _ => (Int.natAbs_mul ..).le.trans (Nat.mul_le_mul (h j) (k j)))
  simpa only [intRow,card_univ,Fintype.card_fin] using v

def stack (e : Fin n → ℤ) (M : Fin n → Fin m → ℤ) (j : Fin m) :=
  ∑ i, e i*M i j

lemma stack_size {e : Fin n → ℤ} {V : Fin n → Fin m → ℤ}
    (h : short H e) (b : ∀ i, short D (V i)) :
    short (n*(H*D)) (stack e V) := by
  intro j
  exact intRow_size h (show short D (fun i => V i j) from fun i => b i j)

lemma stack_apply (e : Fin n → ℤ) (V : Fin n → Fin m → ℤ) (ω : Fin m → ℝ) :
    applyRow (stack e V) ω = applyRow e (fun i => applyRow (V i) ω) := by
  simp only [applyRow,stack,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,← mul_assoc]
  rw [sum_comm]

lemma stack_int (e : Fin n → ℤ) (V : Fin n → Fin m → ℤ) (b : Fin m → ℤ) :
    intRow (stack e V) b = intRow e (fun i => intRow (V i) b) := by
  simp only [intRow,stack,sum_mul,mul_sum,← mul_assoc]
  rw [sum_comm]

lemma intRow_cast (c b : Fin m → ℤ) :
    (intRow c b:ℝ) = applyRow c (fun j => (b j:ℝ)) := by
  simp [intRow,applyRow]

def rest (d : Fin n → ℤ) (i : Fin n) := ∏ j ∈ univ.erase i, d j

lemma rest_size {d : Fin n → ℤ} (h : short H d) (hp : 0 < H) (i : Fin n) :
    (rest d i).natAbs ≤ H^n := by
  have a : |rest d i| ≤ (H:ℤ)^n := calc
    _ = ∏ j ∈ univ.erase i, |d j| := by rw [rest,abs_prod]
    _ ≤ ∏ _j ∈ univ.erase i, (H:ℤ) := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro j _
      rw [← Int.natCast_natAbs]
      exact_mod_cast h j
    _ = (H:ℤ)^(univ.erase i).card := prod_const ..
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ H from hp))
      (by simpa using card_le_univ (univ.erase i))
  rw [← Int.natCast_natAbs] at a
  exact_mod_cast a

def cleared (e d : Fin n → ℤ) (i : Fin n) := e i*rest d i

lemma clear_apply {Y : Fin n → ℝ} (e d : Fin n → ℤ) :
    applyRow (cleared e d) (fun i => (d i:ℝ)*Y i) =
      ((∏ j, d j:ℤ):ℝ)*applyRow e Y := by
  rw [applyRow,applyRow,mul_sum]
  apply sum_congr rfl
  intro i _
  have f : d i*rest d i=∏ j, d j := mul_prod_erase _ _ (mem_univ i)
  rw [← f,cleared]
  push_cast
  ring

end GreenAxis
end

/- # Integer tests on at most five ordinates survive specialization -/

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
variable {d u₀ : P → ℤ} {v₀ : P → ℝ} {M : Fin n → Fin m → ℤ}

def testSize (H D : ℕ) := 5*((D*H^5)*H)

lemma row_limit {e d : Fin n → ℤ} (hc : short D e) (hd : short H d)
    (h : ∀ i, short H (M i)) (hp : 0 < H) (lm : n ≤ 5) :
    short (testSize H D) (stack (cleared e d) M) := by
  have t : short (D*H^5) (cleared e d) := by
    intro i
    rw [cleared,Int.natAbs_mul]
    exact Nat.mul_le_mul (hc i) ((rest_size hd hp i).trans (Nat.pow_le_pow_right hp lm))
  intro i
  exact (stack_size t h i).trans (Nat.mul_le_mul_right _ lm)

lemma clear_test {X : Fin n → ℝ} {d : Fin n → ℤ} (dn : ∀ i, d i ≠ 0)
    (h : ∀ i, (d i:ℝ)*X i=applyRow (M i) ω) (e : Fin n → ℤ) :
    applyRow e X=0 ↔ applyRow (stack (cleared e d) M) ω=0 := by
  have z : ((∏ j, d j:ℤ):ℝ) ≠ 0 := by
    exact_mod_cast prod_ne_zero_iff.mpr (fun i (_ : i ∈ (univ : Finset (Fin n))) => dn i)
  rw [stack_apply,← funext h,clear_apply,mul_eq_zero,or_iff_right z]

def faithful (S : Finset P) (D : ℕ) (u : P → ℝ) :=
  ∀ n ≤ 5, ∀ x : Fin n → P, (∀ i, x i ∈ S) → ∀ e : Fin n → ℤ, short D e →
    (applyRow e (fun i => (x i).2)=0 ↔ applyRow e (fun i => u (x i))=0)

def bitBox (m H D : ℕ) := m*(H*maxCoord m (testSize H D)) + H

def smallModel (S : Finset P) (R : ℕ) (G : P → ℝ) :=
  ∀ x ∈ S, ∃ d b : ℤ, d ≠ 0 ∧ d.natAbs ≤ R ∧ b.natAbs ≤ R ∧ (d:ℝ)*G x=b

theorem preserve (h : ∀ x ∈ S, Form ω H x.2) (hp : 0 < H) (dp : 0 < D) :
    ∃ G, smallModel S (bitBox m H D) G ∧ faithful S D G := by
  choose! d M dn hd hc eq using h
  obtain ⟨v,b,keep⟩ := specialize ω (by unfold testSize;positivity : 0 < testSize H D)
  let G (x : P) := (intRow (M x) v:ℝ)/(d x:ℝ)
  have f (x) (hx : x ∈ S) : (d x:ℝ)*G x=intRow (M x) v := by
    exact mul_div_cancel₀ _ (by exact_mod_cast dn x hx)
  refine ⟨G,?_,?_⟩
  · intro x hx
    refine ⟨d x,intRow (M x) v,dn x hx,(hd x hx).trans (Nat.le_add_left _ _),?_,f x hx⟩
    exact (intRow_size (hc x hx) b).trans (Nat.le_add_right ..)
  intro n lm x hx e he
  let R (i : Fin n) := M (x i)
  let t (i : Fin n) := d (x i)
  have a : ∀ i, t i ≠ 0 := fun i => dn _ (hx i)
  have z : ∀ i, (t i:ℝ)*(x i).2=applyRow (R i) ω := fun i => eq _ (hx i)
  have y : ∀ i, (t i:ℝ)*G (x i)=applyRow (R i) (fun j => (v j:ℝ)) :=
    fun i => (f _ (hx i)).trans (intRow_cast _ _)
  have r := row_limit (M:=R) (d:=t) he (fun i => hd _ (hx i)) (fun i => hc _ (hx i)) hp lm
  rw [clear_test (X:=fun i => (x i).2) a z,clear_test (X:=fun i => G (x i)) a y,keep _ r,
    ← intRow_cast]
  exact (Int.cast_eq_zero (α:=ℝ)).symm

end GreenAxis
end
