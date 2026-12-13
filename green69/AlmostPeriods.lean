import GridRatios

/-! # Sparse additive energy with a quasipolynomial threshold

Our proof uses Croot–Sisask sampling for the convolution of two indicators,
then a collision of simultaneous dyadic dilates and a packing argument.
The only geometric input at the last step is the cap on every line.
See periods, small_difference and energy_drop. The sampling method goes
back to Croot and Sisask, arXiv:1003.2978. The two initial exponential
moment inequalities are credited below. For the deduction from energy
we use the popular differences argument from GreenRatios.
-/

/- # Centered exponential moments for a finite independent sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7.H2.lean#L1736-L1777 (via LTS Wiki)
/-- Exponential moment of one centred, bounded sample. -/
theorem ap_exp_sum_le {ι : Type*} (A : Finset ι) (Y : ι → ℝ) (q lam : ℝ)
    (hsum : ∑ b ∈ A, Y b = 0) (hY : ∀ b ∈ A, |Y b| ≤ 1)
    (hsq : ∑ b ∈ A, Y b ^ 2 ≤ q * A.card) (hlam : |lam| ≤ 1) :
    ∑ b ∈ A, Real.exp (lam * Y b) ≤ A.card * Real.exp (lam ^ 2 * q) := by
  have h1 : ∀ b ∈ A, Real.exp (lam * Y b) ≤ 1 + lam * Y b + lam ^ 2 * Y b ^ 2 := by
    intro b hb
    have habs : |lam * Y b| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hlam (abs_nonneg _) (hY b hb)
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have e : (lam * Y b) ^ 2 = lam ^ 2 * Y b ^ 2 := by ring
    linarith
  calc ∑ b ∈ A, Real.exp (lam * Y b)
      ≤ ∑ b ∈ A, (1 + lam * Y b + lam ^ 2 * Y b ^ 2) := Finset.sum_le_sum h1
    _ = A.card + lam * ∑ b ∈ A, Y b + lam ^ 2 * ∑ b ∈ A, Y b ^ 2 := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A.card + lam ^ 2 * (q * A.card) := by
        rw [hsum]
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
        linarith
    _ = A.card * (1 + lam ^ 2 * q) := by ring
    _ ≤ A.card * Real.exp (lam ^ 2 * q) := by
        gcongr
        linarith [Real.add_one_le_exp (lam ^ 2 * q)]

/-- Exponential moment of the sum of `m` independent samples. -/
theorem ap_exp_tuple_le {ι : Type*} (A : Finset ι) (Y : ι → ℝ) (q lam : ℝ) (m : ℕ)
    (hsum : ∑ b ∈ A, Y b = 0) (hY : ∀ b ∈ A, |Y b| ≤ 1)
    (hsq : ∑ b ∈ A, Y b ^ 2 ≤ q * A.card) (hlam : |lam| ≤ 1) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A), Real.exp (lam * ∑ i, Y (a i)) ≤
      (A.card : ℝ) ^ m * Real.exp (m * (lam ^ 2 * q)) := by
  have h1 : ∀ a : Fin m → ι, Real.exp (lam * ∑ i, Y (a i)) = ∏ i, Real.exp (lam * Y (a i)) := by
    intro a; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [← Finset.prod_univ_sum (fun _ : Fin m => A) (fun _ b => Real.exp (lam * Y b))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∑ b ∈ A, Real.exp (lam * Y b)) ^ m
      ≤ (A.card * Real.exp (lam ^ 2 * q)) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (ap_exp_sum_le A Y q lam hsum hY hsq hlam) m
    _ = (A.card : ℝ) ^ m * Real.exp (m * (lam ^ 2 * q)) := by
        rw [mul_pow, ← Real.exp_nat_mul]


end GreenPeriods
end

/- # Finite tail probabilities for a bounded centered variable -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
variable {ι : Type} {S : Finset ι} {m r k K : ℕ} {a : ℝ} {Y : ι → ℝ}

def sample (S : Finset ι) (m : ℕ) := Fintype.piFinset (fun _ : Fin m => S)
def sumOf (Y : ι → ℝ) (u : Fin m → ι) := ∑ i, Y (u i)

def fails (S : Finset ι) (m : ℕ) (Y : ι → ℝ) (a : ℝ) :=
  (sample S m).filter fun u => 2*a*m < |sumOf Y u|

lemma sample_card (S : Finset ι) (m : ℕ) : (sample S m).card=S.card^m := by
  simp [sample]

lemma exp_samples (zero : ∑ i ∈ S, Y i=0) (unit : ∀ i ∈ S, |Y i| ≤ 1) (sm : |a| ≤ 1)
    (m : ℕ) :
    ∑ u ∈ sample S m, exp (a*sumOf Y u) ≤ (S.card:ℝ)^m * exp (m*a^2) := by
  have sq : ∑ i ∈ S, Y i^2 ≤ 1*S.card := by
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := sum_le_sum (fun i hi =>
        by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (unit i hi))
      _ = _ := by simp
  simpa only [sumOf,sample,mul_one] using ap_exp_tuple_le S Y 1 a m zero unit sq sm

lemma tail_exp (zero : ∑ i ∈ S, Y i=0) (unit : ∀ i ∈ S, |Y i| ≤ 1)
    (pos : 0 ≤ a) (sm : a ≤ 1) (m : ℕ) :
    ((fails S m Y a).card:ℝ)*exp (m*a^2) ≤ 2*(S.card:ℝ)^m := by
  have p := exp_samples zero unit (show |a| ≤ 1 by rwa [abs_of_nonneg pos]) m
  have q := exp_samples zero unit (show |-a| ≤ 1 by rwa [abs_neg,abs_of_nonneg pos]) m
  rw [neg_sq] at q
  let f (u : Fin m → ι) := exp (a*sumOf Y u)+exp (-a*sumOf Y u)
  have bd (u) (h : u ∈ fails S m Y a) : exp (m*a^2)*exp (m*a^2) ≤ f u := by
    have e := (mem_filter.mp h).2
    rw [← exp_add]
    rcases le_total 0 (sumOf Y u) with a'|a'
    · apply le_add_of_le_of_nonneg _ (exp_pos _).le
      rw [abs_of_nonneg a'] at e
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left e.le pos]
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [abs_of_nonpos a'] at e
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left e.le pos]
  have z := (sum_le_sum bd).trans (sum_le_sum_of_subset_of_nonneg
    (show fails S m Y a ⊆ sample S m from filter_subset ..)
      (fun i _ _ => show 0 ≤ f i by unfold f;positivity))
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at z
  apply le_of_mul_le_mul_right _ (exp_pos (m*a^2))
  apply z.trans
  unfold f
  rw [sum_add_distrib]
  linarith only [p,q]

end GreenPeriods
end

/- # A cubic sample size gives the required number of exceptions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
variable {ι : Type} {S : Finset ι} {m r k K : ℕ} {a : ℝ} {Y : ι → ℝ}

def len (r : ℕ) := 512*r^3
def eps (r : ℕ) : ℝ := 1/(8*r)

lemma len_pos (h : 0 < r) : 0 < len r := by unfold len; positivity

lemma eps_bounds (h : 0 < r) : 0 ≤ eps r ∧ eps r ≤ 1 := by
  unfold eps
  have g : (1:ℝ) ≤ r := by exact_mod_cast h
  exact ⟨by positivity, (div_le_one (by positivity : 0 < (8:ℝ)*r)).mpr (by linarith)⟩

lemma exp_len (h : 0 < r) : exp (len r * eps r^2) = exp (8*r:ℝ) := by
  congr 1
  unfold len eps
  push_cast
  field_simp
  ring

lemma eight (h : 0 < r) (le : K ≤ 2^r) :
    16*r*K^3 ≤ 2^(8*r) := by
  have a : 16 ≤ 2^(4*r) := by
    exact (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have b : r ≤ 2^r := (Nat.lt_two_pow_self (n:=r)).le
  apply (Nat.mul_le_mul (Nat.mul_le_mul a b) (Nat.pow_le_pow_left le 3)).trans
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma sample_fail (zero : ∑ i ∈ S, Y i=0) (unit : ∀ i ∈ S, |Y i| ≤ 1)
    (h : 0 < r) (le : K ≤ 2^r) :
    8*r*K^3*(fails S (len r) Y (eps r)).card ≤ (sample S (len r)).card := by
  obtain ⟨a,b⟩ := eps_bounds h
  have e := tail_exp zero unit a b (len r)
  rw [exp_len h] at e
  have ex : (2:ℝ)^(8*r) ≤ exp (8*r:ℝ) := by
    have q : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) q (8*r)
    rw [← Real.exp_nat_mul] at z
    push_cast at z
    simpa using z
  have p := mul_le_mul_of_nonneg_left
    ((show (16:ℝ)*r*K^3 ≤ 2^(8*r) by exact_mod_cast eight h le).trans ex)
    (Nat.cast_nonneg (α:=ℝ) (fails S (len r) Y (eps r)).card)
  rw [sample_card]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact_mod_cast (show (2:ℝ)*(8*r*K^3*(fails S (len r) Y (eps r)).card) ≤
    2*(S.card:ℝ)^len r by linarith only [e,p])

end GreenPeriods
end

/- # An average supported on three summands -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

def bit (B : Finset P) (x b : P) : ℝ := if x+b ∈ B+B then 1 else 0
def density (B : Finset P) (x : P) := (∑ b ∈ B, bit B x b)/B.card
def err (B : Finset P) (x b : P) := bit B x b - density B x

lemma bit_bounds (B : Finset P) (x b : P) : 0 ≤ bit B x b ∧ bit B x b ≤ 1 := by
  unfold bit
  split <;> norm_num

lemma err_bounds (hB : B.Nonempty) (x b : P) : |err B x b| ≤ 1 := by
  have p : 0 < (B.card:ℝ) := by exact_mod_cast hB.card_pos
  have d : 0 ≤ density B x :=
    div_nonneg (sum_nonneg (fun i _ => (bit_bounds B x i).1)) p.le
  have e : density B x ≤ 1 := by
    apply (div_le_one p).mpr
    simpa using sum_le_sum (s:=B) (fun i _ => (bit_bounds B x i).2)
  obtain ⟨a,c⟩ := bit_bounds B x b
  unfold err
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma centered (hB : B.Nonempty) (x : P) : ∑ b ∈ B, err B x b=0 := by
  have p : 0 < (B.card:ℝ) := by exact_mod_cast hB.card_pos
  simp only [err,density,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ p.ne',
    sub_self]

lemma dense (hx : x ∈ B) : density B x=1 := by
  have p : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨x,hx⟩)
  have f (i : P) (h : i ∈ B) : bit B x i = 1 := if_pos (add_mem_add hx h)
  unfold density
  rw [sum_congr rfl f,sum_const,nsmul_eq_mul,mul_one,div_self p.ne']

lemma bit_zero (hx : x ∉ 2 • B - B) {b : P} (hb : b ∈ B) : bit B x b=0 := by
  apply if_neg
  intro g
  apply hx
  rw [two_nsmul]
  exact mem_sub.mpr ⟨_,g,b,hb,add_sub_cancel_right ..⟩

lemma density_zero (hx : x ∉ 2 • B - B) : density B x=0 := by
  rw [density,sum_eq_zero (fun _ => bit_zero hx),zero_div]

end GreenPeriods
end

/- # At least half of all samples have few exceptions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

def bad (B : Finset P) (r : ℕ) (u : Fin (len r) → P) :=
  (2 • B - B).filter fun x => u ∈ fails B (len r) (err B x) (eps r)

def good (B : Finset P) (r : ℕ) :=
  (sample B (len r)).filter fun u => 4*r*(bad B r u).card ≤ B.card

lemma total_bad (B : Finset P) (r : ℕ) :
    ∑ u ∈ sample B (len r), (bad B r u).card =
      ∑ x ∈ 2 • B - B, (fails B (len r) (err B x) (eps r)).card := by
  simp only [bad,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [fails,card_filter]
  apply sum_congr rfl
  intro u hu
  simp [hu]

lemma few_bad (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card)
    (hr : 0 < r) (le : K ≤ 2^r) :
    8*r*(∑ u ∈ sample B (len r), (bad B r u).card) ≤
      B.card * (sample B (len r)).card := by
  rw [total_bad]
  have pos : 0 < K := by
    have := (card_pos.mpr (show (B-B).Nonempty from hB.sub hB)).trans_le sm
    exact Nat.pos_of_mul_pos_right this
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 3)
  calc
    _ = ∑ x ∈ 2 • B - B, 8*r*K^3*(fails B (len r) (err B x) (eps r)).card := by
      rw [← mul_sum]
      ring
    _ ≤ ∑ _x ∈ 2 • B - B, (sample B (len r)).card := by
      exact sum_le_sum (fun x _ =>
        sample_fail (centered hB x) (fun b _ => err_bounds hB x b) hr le)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,← mul_assoc]
      exact Nat.mul_le_mul_right _ (bounded_three hB sm)

lemma many_good (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card)
    (hr : 0 < r) (le : K ≤ 2^r) :
    B.card ^ len r ≤ 2*(good B r).card := by
  let D := (sample B (len r)).filter fun u => ¬4*r*(bad B r u).card ≤ B.card
  have a : (good B r).card + D.card = (sample B (len r)).card :=
    card_filter_add_card_filter_not ..
  have b : B.card * (2*D.card) ≤ B.card * (sample B (len r)).card := by
    calc
      _ = ∑ _u ∈ D, 2*B.card := by rw [sum_const,smul_eq_mul];ring
      _ ≤ ∑ u ∈ D, 8*r*(bad B r u).card := by
        apply sum_le_sum
        intro u hu
        have h : B.card < 4*r*(bad B r u).card := lt_of_not_ge (mem_filter.mp hu).2
        linarith only [h]
      _ ≤ ∑ u ∈ sample B (len r), 8*r*(bad B r u).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)
      _ ≤ _ := by rw [← mul_sum];exact few_bad hB sm hr le
  have q := Nat.le_of_mul_le_mul_left b hB.card_pos
  rw [← sample_card]
  omega

end GreenPeriods
end

/- # Translating many good samples to a common base -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

def shift (t : Fin m → P) (b : P) := fun i => t i+b

def shifts (B : Finset P) (r : ℕ) (t : Fin (len r) → P) :=
  B.filter fun b => shift t b ∈ good B r

lemma good_pairs (B : Finset P) (r : ℕ) :
    (good B r).card * B.card ≤ ∑ t ∈ sample (B-B) (len r), (shifts B r t).card := by
  let f (z : (Fin (len r) → P) × P) := (fun i => z.1 i-z.2,z.2)
  have recov (z) : shift (f z).1 (f z).2 = z.1 := by funext i; simp [f,shift]
  rw [← card_product,← GreenBlocks.bundle_size]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hu,hb⟩ := mem_product.mp hz
    apply GreenBlocks.mem_bundle.mpr
    refine ⟨Fintype.mem_piFinset.mpr fun i => ?_,mem_filter.mpr ⟨hb,?_⟩⟩
    · exact sub_mem_sub (Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i) hb
    · rwa [recov]
  · intro z _ w _ h
    refine Prod.ext ?_ ?_
    swap
    · have a := congrArg Prod.snd h
      exact a
    rw [← recov z,← recov w,h]

lemma common_sample (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card)
    (hr : 0 < r) (le : K ≤ 2^r) :
    ∃ (X : Finset P) (t : Fin (len r) → P), X ⊆ B ∧
      B.card ≤ 2*K^len r*X.card ∧ ∀ x ∈ X, shift t x ∈ good B r := by
  have pos : (sample (B-B) (len r)).Nonempty :=
    card_pos.mp (by rw [sample_card];exact pow_pos (hB.sub hB).card_pos _)
  obtain ⟨t,_,h⟩ := exists_max_image _ (fun t => (shifts B r t).card) pos
  refine ⟨shifts B r t,t,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hB.card_pos (len r))
  calc
    _ ≤ 2*((good B r).card * B.card) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (many_good hB sm hr le)
    _ ≤ 2*∑ s ∈ sample (B-B) (len r), (shifts B r s).card :=
      Nat.mul_le_mul_left _ (good_pairs ..)
    _ ≤ 2*∑ _s ∈ sample (B-B) (len r), (shifts B r t).card :=
      Nat.mul_le_mul_left _ (sum_le_sum h)
    _ = 2*((B-B).card^len r*(shifts B r t).card) := by
      rw [sum_const,smul_eq_mul,sample_card]
    _ ≤ 2*((K*B.card)^len r*(shifts B r t).card) := by gcongr
    _ = _ := by rw [mul_pow];ring

end GreenPeriods
end

/- # A translation almost preserves the density on most inputs -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

lemma approximation {u : Fin (len r) → P} (hu : u ∈ good B r)
    (hx : x ∉ bad B r u) :
    |sumOf (bit B x) u - len r * density B x| ≤ 2*eps r*len r := by
  have us : u ∈ sample B (len r) := (mem_filter.mp hu).1
  by_cases h : x ∈ 2 • B - B
  · have le : |sumOf (err B x) u| ≤ 2*eps r*len r := by
      by_contra! p
      exact hx (mem_filter.mpr ⟨h,mem_filter.mpr ⟨us,p⟩⟩)
    simpa only [sumOf,err,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fin] using le
  have f : sumOf (bit B x) u=0 :=
    sum_eq_zero fun i _ => bit_zero h (Fintype.mem_piFinset.mp us i)
  rw [density_zero h,f,mul_zero,sub_zero,abs_zero]
  unfold eps
  positivity

lemma translated (B : Finset P) (x b c : P) (t : Fin m → P) :
    sumOf (bit B x) (shift t b) = sumOf (bit B (x+(b-c))) (shift t c) := by
  apply sum_congr rfl
  intro i _
  have e : x + shift t b i = x + (b-c) + shift t c i := by unfold shift;abel
  unfold bit
  rw [e]

def almost (B : Finset P) (r m : ℕ) (v : P) :=
  ∃ E : Finset P, 2*r*E.card ≤ m*B.card ∧
    ∀ x ∉ E, |density B x - density B (x+v)| ≤ m*(4*eps r)

def pull (E : Finset P) (v : P) := E.image fun y => y-v

lemma outside {E : Finset P} {v : P} (hx : x ∉ pull E v) : x+v ∉ E :=
  fun h => hx (mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩)

lemma almost_one (hr : 0 < r) {t : Fin (len r) → P} {b c : P}
    (hb : shift t b ∈ good B r) (hc : shift t c ∈ good B r) : almost B r 1 (b-c) := by
  let L := bad B r (shift t b)
  let R := bad B r (shift t c)
  refine ⟨L ∪ pull R (b-c),?_,?_⟩
  · have a : 4*r*L.card ≤ B.card := (mem_filter.mp hb).2
    have d : 4*r*R.card ≤ B.card := (mem_filter.mp hc).2
    have s := (card_union_le L (pull R (b-c))).trans
      (Nat.add_le_add_left (show (pull R (b-c)).card ≤ R.card from card_image_le) _)
    apply (Nat.mul_le_mul_left (2*r) s).trans
    linarith only [a,d]
  intro y hy
  rw [mem_union,not_or] at hy
  have p := approximation hb hy.1
  have q := approximation hc (outside hy.2)
  rw [translated B y b c] at p
  have pos : 0 < (len r:ℝ) := by exact_mod_cast len_pos hr
  rw [Nat.cast_one,one_mul]
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos,← abs_mul,mul_sub]
  rw [abs_of_pos pos]
  rw [abs_le] at p q ⊢
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

end GreenPeriods
end

/- # Iterating the density estimates forces containment in a fourfold difference -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

lemma almost_add {v w : P} (hv : almost B r m v) (hw : almost B r k w) :
    almost B r (m+k) (v+w) := by
  obtain ⟨E,s,a⟩ := hv
  obtain ⟨F,u,b⟩ := hw
  refine ⟨E ∪ pull F v,?_,?_⟩
  · have c := (card_union_le E (pull F v)).trans
      (Nat.add_le_add_left (show (pull F v).card ≤ F.card from card_image_le) _)
    apply (Nat.mul_le_mul_left (2*r) c).trans
    rw [mul_add,add_mul]
    exact Nat.add_le_add s u
  intro x hx
  rw [mem_union,not_or] at hx
  rw [← add_assoc,Nat.cast_add,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (a x hx.1) (b _ (outside hx.2)))

lemma almost_many {v : P} (one : ∀ w ∈ X-X, almost B r 1 w) (h : v ∈ m • (X-X)) :
    almost B r m v := by
  induction m generalizing v with
  | zero =>
    have e : v=0 := by simpa using h
    exact ⟨∅,by simp,by simp [e]⟩
  | succ m ih =>
    rw [succ_nsmul] at h
    obtain ⟨w,hw,u,hu,rfl⟩ := mem_add.mp h
    exact almost_add (ih hw) (one _ hu)

lemma almost_inside {v : P} (hB : B.Nonempty) (hr : 0 < r)
    (h : almost B r r v) : v ∈ 2 • B - 2 • B := by
  obtain ⟨E,s,a⟩ := h
  have sm : 2*E.card ≤ B.card :=
    Nat.le_of_mul_le_mul_left (by convert s using 1;ring) hr
  have ins : ¬B ⊆ E := fun g => by have := card_le_card g;have := hB.card_pos;omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp ins
  have f := a x hx'
  rw [dense hx] at f
  have p : (r:ℝ)*(4*eps r)=1/2 := by unfold eps;field_simp;ring
  have e : x+v ∈ 2 • B - B := by
    by_contra g
    rw [density_zero g,p] at f
    norm_num at f
  obtain ⟨y,hy,z,hz,t⟩ := mem_sub.mp e
  have u : z+x ∈ 2 • B := by rw [two_nsmul]; exact add_mem_add hz hx
  refine mem_sub.mpr ⟨_,hy,_,u,?_⟩
  rw [← sub_sub,t,add_sub_cancel_left]

/-- A direct sample-and-translate form of Croot–Sisask almost-periodicity,
with the constants chosen for a later binary expansion. -/
theorem periods (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card)
    (hr : 0 < r) (le : K ≤ 2^r) :
    ∃ X ⊆ B, B.card ≤ 2*K^len r*X.card ∧ r • (X-X) ⊆ 2 • B - 2 • B := by
  obtain ⟨X,t,s,size,h⟩ := common_sample hB sm hr le
  refine ⟨X,s,size,fun v hv => almost_inside hB hr (almost_many ?_ hv)⟩
  intro w hw
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_sub.mp hw
  exact almost_one hr (h _ hb) (h _ hc)

end GreenPeriods
end

/- # Difference bounds with dyadic dilates by Ruzsa’s triangle inequality -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

def dilate (B : Finset P) (j : ℕ) := B.image fun b => (2^j:ℕ) • b

lemma dil_card (B : Finset P) (j : ℕ) : (dilate B j).card=B.card :=
  card_image_of_injective _ (nsmul_right_injective (by positivity))

lemma dil_one (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card) :
    (B - dilate B 1).card ≤ K^3*B.card := by
  apply le_trans _ (bounded_three hB sm)
  apply card_le_card_of_injOn (fun x : P => -x) _ neg_injective.injOn
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  dsimp only
  rw [neg_sub,pow_one]
  exact sub_mem_sub (nsmul_mem_nsmul ha) hy

lemma dil_step (B : Finset P) (j : ℕ) :
    (dilate B (j+1) - dilate B 1).card ≤ (dilate B j - B).card := by
  apply le_trans _ (card_image_le (s:=dilate B j - B) (f:=fun a => (2:ℕ) • a))
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨_,sub_mem_sub (show (2^j:ℕ) • a ∈ dilate B j from
    mem_image_of_mem _ ha) hb,?_⟩
  rw [smul_sub,smul_smul,pow_succ',pow_one]

lemma dil_bound (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card) (j : ℕ) :
    (dilate B j - B).card ≤ K^(3*j+1)*B.card := by
  induction j with
  | zero => simpa [dilate] using sm
  | succ j ih =>
    have t := ruzsa_triangle_inequality_sub_sub_sub (dilate B (j+1)) (dilate B 1) B
    rw [dil_card] at t
    apply Nat.le_of_mul_le_mul_right _ hB.card_pos
    apply t.trans
    apply (Nat.mul_le_mul ((dil_step B j).trans ih) (dil_one hB sm)).trans
    rw [show 3*(j+1)+1=3*j+1+3 by omega,pow_add]
    exact le_of_eq (by ring)

end GreenPeriods
end

/- # Pigeonhole dyadic multiples simultaneously into the almost-period set -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

lemma dyadic (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card) (hK : 1 ≤ K)
    (sub : X ⊆ B) (size : B.card ≤ 2*K^len r*X.card)
    (big : (K^(3*r)*(2*K^len r))^r < B.card) :
    ∃ v : P, v ≠ 0 ∧ ∀ i : Fin r, (2^i.val:ℕ) • v ∈ X-X := by
  let L := B ×ˢ sample X r
  let R := Fintype.piFinset (fun i : Fin r => dilate B i.val - X)
  have bound (i : Fin r) : (dilate B i.val - X).card ≤ K^(3*r)*(2*K^len r)*X.card := by
    calc
      _ ≤ (dilate B i.val - B).card := card_le_card (sub_subset_sub Subset.rfl sub)
      _ ≤ K^(3*i.val+1)*B.card := dil_bound hB sm _
      _ ≤ K^(3*r)*(2*K^len r*X.card) := Nat.mul_le_mul (Nat.pow_le_pow_right hK
        (by have := i.isLt;omega)) size
      _ = _ := by ring
  have pos : 0 < X.card := Nat.pos_of_mul_pos_left (hB.card_pos.trans_le size)
  have few : R.card < L.card := by
    unfold L R
    rw [card_product,sample_card,Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : Fin r, K^(3*r)*(2*K^len r)*X.card :=
        prod_le_prod (by intros;omega) (fun i _ => bound i)
      _ = (K^(3*r)*(2*K^len r))^r*X.card^r := by
        rw [prod_const,card_univ,Fintype.card_fin,mul_pow]
      _ < _ := Nat.mul_lt_mul_of_pos_right big (pow_pos pos _)
  let f (z : P × (Fin r → P)) (i : Fin r) := (2^i.val:ℕ) • z.1 - z.2 i
  have maps : Set.MapsTo f (↑L) (↑R) := by
    intro z hz
    obtain ⟨hb,ha⟩ := mem_product.mp hz
    exact Fintype.mem_piFinset.mpr fun i => sub_mem_sub
      (show (2^i.val:ℕ) • z.1 ∈ dilate B i.val from mem_image_of_mem _ hb)
      (Fintype.mem_piFinset.mp ha i)
  obtain ⟨z,hz,w,hw,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to few maps
  have e (i : Fin r) : (2^i.val:ℕ) • (z.1-w.1)=z.2 i-w.2 i := by
    rw [smul_sub]
    have q : (2^i.val:ℕ) • z.1-z.2 i=(2^i.val:ℕ) • w.1-w.2 i := congrFun eq i
    rw [sub_eq_sub_iff_add_eq_add] at q ⊢
    rw [q,add_comm]
  have nz : z.1-w.1 ≠ 0 := by
    intro h
    apply ne
    refine Prod.ext (sub_eq_zero.mp h) (funext fun i => ?_)
    exact sub_eq_zero.mp (by rw [← e,h,smul_zero])
  refine ⟨_,nz,fun i => ?_⟩
  rw [e]
  exact sub_mem_sub (Fintype.mem_piFinset.mp (mem_product.mp hz).2 i)
    (Fintype.mem_piFinset.mp (mem_product.mp hw).2 i)

end GreenPeriods
end

/- # Binary expansion and packing on parallel lines -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise NNRat
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

lemma binary_steps {v : P} (z : (0:P) ∈ S)
    (h : ∀ i : Fin r, (2^i.val:ℕ) • v ∈ S) (m : ℕ) (hm : m < 2^r) :
    m • v ∈ r • S := by
  induction r generalizing m with
  | zero =>
    rw [pow_zero] at hm
    simp [show m=0 by omega]
  | succ r ih =>
    have a (i : Fin r) : (2^i.val:ℕ) • v ∈ S := h ⟨i.val,by omega⟩
    rw [succ_nsmul]
    by_cases c : m < 2^r
    · simpa only [add_zero] using add_mem_add (ih a m c) z
    rw [pow_succ] at hm
    have d := add_mem_add (ih a (m-2^r) (by omega)) (h ⟨r, Nat.lt_succ_self _⟩)
    rw [← add_smul, Nat.sub_add_cancel (le_of_not_gt c)] at d
    exact d

lemma long_tube {B : Finset P} {k m : ℕ} (cap : Green69.AtMostOnLine k B)
    {v : P} (hv : v ≠ 0) (hm : ∀ i : Fin m, i.val • v ∈ 2 • B-2 • B) :
    B.card*m ≤ (3 • B-2 • B).card*k := by
  let X := B ×ˢ (univ : Finset (Fin m))
  let f (z : P × Fin m) := z.1 + z.2.val • v
  have maps : Set.MapsTo f (↑X) (↑(3 • B-2 • B)) := by
    intro z hz
    obtain ⟨a,ha,b,hb,e⟩ := mem_sub.mp (hm z.2)
    unfold f
    rw [← e,← add_sub_assoc,show 3 • B = B + 2 • B by rw [add_comm,← succ_nsmul]]
    exact sub_mem_sub (add_mem_add (mem_product.mp hz).1 ha) hb
  have size : X.card=B.card*m := by simp [X]
  rw [← size,card_eq_sum_card_fiberwise maps]
  apply sum_le_card_nsmul
  intro y _
  let Y := X.filter fun z => f z=y
  have step (z : P × Fin m) (hz : z ∈ Y) : z.1+z.2.val • v = y := (mem_filter.mp hz).2
  have inj : Set.InjOn Prod.fst (↑Y : Set (P × Fin m)) := by
    intro z hz w hw h
    change z.1=w.1 at h
    have e := (step z hz).trans (step w hw).symm
    rw [h] at e
    have a : (z.2.val:ℝ) • v=(w.2.val:ℝ) • v := by
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
      exact add_left_cancel e
    exact Prod.ext h (Fin.ext (by exact_mod_cast smul_left_injective ℝ hv a))
  change Y.card ≤ k
  rw [← card_image_of_injOn inj]
  refine line_bound cap ?_ y v ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine ⟨-(z.2.val:ℝ),?_⟩
    rw [neg_smul,Nat.cast_smul_eq_nsmul,← step z hz]
    abel

lemma bounded_five (hB : B.Nonempty) (sm : (B-B).card ≤ K*B.card) :
    (3 • B - 2 • B).card ≤ K^5*B.card := by
  have h : ((B-B).card:ℚ≥0) / B.card ≤ K := by
    apply (div_le_iff₀ (by exact_mod_cast hB.card_pos : 0 < (B.card:ℚ≥0))).mpr
    exact_mod_cast sm
  have e := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 3 2
  have := e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 5) (by positivity))
  exact_mod_cast this

theorem small_difference (cap : Green69.AtMostOnLine k B) (hK : 1 ≤ K)
    (sm : (B-B).card ≤ K*B.card) (hr : 0 < r) (le : K ≤ 2^r) (lt : k*K^5 < 2^r) :
    B.card ≤ (K^(3*r)*(2*K^len r))^r := by
  by_contra! h
  have pos : 0 < B.card := by omega
  have hB := card_pos.mp pos
  obtain ⟨X,s,size,inc⟩ := periods hB sm hr le
  obtain ⟨v,hv,d⟩ := dyadic hB sm hK s size h
  have non : 0 < X.card := Nat.pos_of_mul_pos_left (pos.trans_le size)
  obtain ⟨x,hx⟩ := card_pos.mp non
  have z : (0:P) ∈ X-X := by simpa using sub_mem_sub hx hx
  have b (i : Fin (2^r)) : i.val • v ∈ 2 • B - 2 • B := inc (binary_steps z d _ i.isLt)
  have f := (long_tube cap hv b).trans (Nat.mul_le_mul_right k (bounded_five hB sm))
  linarith only [f,Nat.mul_lt_mul_of_pos_left lt pos]

end GreenPeriods
end

/- # A quasipolynomial threshold for sparse energy -/

noncomputable section
open scoped Classical
open Finset

namespace GreenPeriods

open Real
open GreenRatios
open scoped Pointwise
variable {A B X S : Finset P} {k r m K : ℕ} {x y z : P}

lemma fifth_power (hr : 0 < r) {j : ℕ} (hj : j ≤ r) :
    ((2 ^ j)^(3*r)*(2*(2 ^ j)^len r))^r ≤ (2:ℕ)^(516*r^5) := by
  rw [← pow_mul,← pow_mul,← pow_succ',← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold len
  have a : r^3 ≤ r^5 := Nat.pow_le_pow_right hr (by decide)
  have b : r ≤ r^5 := by simpa using Nat.pow_le_pow_right hr (show 1 ≤ 5 by decide)
  calc
    _ ≤ (r*(3*r)+(r*(512*r^3)+1))*r := by gcongr
    _ ≤ _ := by linarith only [a,b]

def steps (k j : ℕ) := Nat.clog 2 k+5*(26+10*j)+1

lemma diff_factor (j : ℕ) : 65536*(2*2^j)^10 = (2:ℕ)^(26+10*j) := by
  rw [← pow_succ',← pow_mul,show 65536=(2:ℕ)^16 by decide,← pow_add]
  congr 1
  omega

lemma above (k j : ℕ) : k*((2:ℕ)^(26+10*j))^5 < 2^steps k j := by
  have a := Nat.mul_le_mul_right ((2^(26+10*j))^5) (Nat.le_pow_clog (by decide : 1 < 2) k)
  apply lt_of_le_of_lt a
  rw [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold steps;omega)

/-- For fixed k this gives energy ≤ n³ exp(−c_k (log n)^(1/5)).
The parameter r may exceed the required number of binary digits. -/
theorem energy_drop {j : ℕ} (cap : Green69.AtMostOnLine k S)
    (hr : steps k j ≤ r) (large : 2^(520*r^5) < S.card) :
    2^j*energy S < S.card^3 := by
  by_contra! h
  have hn : 0 < S.card := Nat.zero_lt_of_lt large
  obtain ⟨B,hB,b,sm⟩ := subset_difference hn h
  have kB : Green69.AtMostOnLine k B := fun T sub => cap T (sub.trans hB)
  rw [diff_factor] at sm
  have e : 26+10*j ≤ r := by unfold steps at hr;omega
  have p : 0 < r := by omega
  have lt := (above k j).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have le := small_difference kB (Nat.one_le_pow _ _ (by decide)) sm p
    (Nat.pow_le_pow_right (by decide) e) lt
  apply large.not_ge
  apply b.trans
  apply (Nat.mul_le_mul_left _ (le.trans (fifth_power p e))).trans
  rw [show 8=(2:ℕ)^3 by decide,← pow_add,← pow_add]
  have z : r ≤ r^5 := by simpa using Nat.pow_le_pow_right p (show 1 ≤ 5 by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)


end GreenPeriods
end
