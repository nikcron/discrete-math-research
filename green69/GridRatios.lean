import GridPrimes
import Sparsity

/-! # Small prime divisors and the grid triple bound

Use after GridPrimes and the full earlier ratio argument Sparsity.
An elementary Rankin bound controls the large smooth contents of
displacements. The remaining large contents have a common prime
exceeding the cutoff, covered by the determinant estimate.
All other triples use a ratio from a short global list.

The finite results are grid_records and low_power. They apply to any
selected family of collinear triples subject to the given line cap.
-/

/- # Summation by parts over powers of one prime -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {u : I → ℝ}
    {a b C : ℝ} {d p W : ℕ} {P : Finset ℕ}

def mult (S : Finset I) (g : I → ℕ) (d : ℕ) := S.filter fun i => d ∣ g i

lemma sum_levels (S : Finset I) (u : I → ℝ) (v : I → ℕ) (a : ℝ)
    (M : ℕ) (h : ∀ i ∈ S, v i ≤ M) :
    ∑ i ∈ S, u i * a^(v i) =
      (∑ i ∈ S, u i)+(a-1)*∑ j ∈ range M, a^j*∑ i ∈ S.filter (fun i => j < v i), u i := by
  have one (i) (hi : i ∈ S) :
      u i*a^(v i)=u i+(a-1)*∑ j ∈ range M, if j < v i then a^j*u i else 0 := by
    have e : (range M).filter (fun j => j < v i)=range (v i) := by
      ext j
      simp only [mem_filter,mem_range,and_iff_right_iff_imp]
      exact fun q => q.trans_le (h _ hi)
    rw [← sum_filter,e,← sum_mul]
    linear_combination -u i * geom_sum_mul a (v i)
  rw [sum_congr rfl one,sum_add_distrib,← mul_sum,Finset.sum_comm]
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]

lemma mult_power {j : ℕ} (hp : Nat.Prime p) (cop : ¬ p ∣ d)
    (nz : ∀ i ∈ S, g i ≠ 0) :
    (mult S g d).filter (fun i => j < (g i).factorization p)=mult S g (d*p^(j+1)) := by
  have a : Nat.Coprime d (p^(j+1)) := (hp.coprime_iff_not_dvd.mpr cop).symm.pow_right _
  ext i
  simp only [mult,mem_filter,and_assoc]
  refine and_congr_right (fun m => ?_)
  rw [show j < (g i).factorization p ↔ p^(j+1) ∣ g i from
    (hp.pow_dvd_iff_le_factorization (nz i m)).symm]
  exact ⟨fun h => a.mul_dvd_of_dvd_of_dvd h.1 h.2,fun h => ⟨dvd_of_mul_right_dvd h,
    dvd_of_mul_left_dvd h⟩⟩

lemma geom_cut (M : ℕ) (a p : ℝ) (ap : 0 ≤ a) (lt : a < p) :
    ∑ j ∈ range M, (a/p)^j ≤ p/(p-a) := by
  have pp := ap.trans_lt lt
  apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
  have v := geom_sum_mul (a/p) M
  have z : 0 ≤ (a/p)^M := by positivity
  have u : (p-a) = -p*(a/p-1) := by field_simp;ring
  rw [u,mul_left_comm, v]
  nlinarith only [mul_nonneg pp.le z]

end GreenSmooth
end

/- # A product estimate for divisor statistics on an arbitrary sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {u : I → ℝ}
    {a b C : ℝ} {d p W : ℕ} {P : Finset ℕ}

def fee (a : ℝ) (p : ℕ) := 1+(a-1)/((p:ℝ)-a)

lemma one_prime (nz : ∀ i ∈ S, g i ≠ 0) (hp : Nat.Prime p) (cop : ¬ p ∣ d)
    (dp : 0 < d) (cp : 0 ≤ C) (lo : 1 ≤ a) (lt : a < (p:ℝ))
    (h : ∀ j : ℕ, ∑ i ∈ mult S g (d*p^j), u i ≤ C/(d*p^j)) :
    ∑ i ∈ mult S g d, u i * a^((g i).factorization p) ≤ C*fee a p/d := by
  let M := (mult S g d).sup (fun i => (g i).factorization p)
  have bd (i) (hi : i ∈ mult S g d) : (g i).factorization p ≤ M :=
    Finset.le_sup (f:=fun i => (g i).factorization p) hi
  have ap : 0 ≤ a := by linarith
  have pp : (0:ℝ) < p := by linarith
  have dpos : (0:ℝ)<d := by positivity
  have z : ∑ i ∈ mult S g d, u i ≤ C/d := by simpa using h 0
  rw [sum_levels (mult S g d) u (fun i => (g i).factorization p) a M bd]
  have term (j : ℕ) (_ : j ∈ range M) :
      a^j * ∑ i ∈ (mult S g d).filter (fun i => j < (g i).factorization p), u i ≤
        C/(d*p)*(a/p)^j := by
    rw [mult_power hp cop nz]
    apply (mul_le_mul_of_nonneg_left (h (j+1)) (pow_nonneg ap j)).trans
    apply le_of_eq
    rw [div_pow,pow_succ]
    field_simp
  have t := sum_le_sum term
  rw [← mul_sum] at t
  have v := t.trans (mul_le_mul_of_nonneg_left (geom_cut M a p ap lt) (by positivity))
  apply (add_le_add z (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr lo))).trans
  apply le_of_eq
  unfold fee
  have np := (sub_pos.mpr lt).ne'
  field_simp

def weight (P : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) := ∏ p ∈ P, f p ^ n.factorization p

def price (P : Finset ℕ) (f : ℕ → ℝ) := ∏ p ∈ P, fee (f p) p

lemma price_nonneg {f : ℕ → ℝ} (h : ∀ p ∈ P, 1 ≤ f p ∧ f p < (p:ℝ)) :
    0 ≤ price P f := by
  apply prod_nonneg
  intro p hp
  obtain ⟨a,b⟩ := h p hp
  exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b.le))

end GreenSmooth
end

/- # Uniform divisor domination under products of prime weights -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {u : I → ℝ}
    {a b C : ℝ} {d p W : ℕ} {P : Finset ℕ}

def control (S : Finset I) (g : I → ℕ) (C : ℝ) :=
  ∀ d : ℕ, 0 < d → ((mult S g d).card:ℝ) ≤ C/d

lemma domination (nz : ∀ i ∈ S, g i ≠ 0) (cp : 0 ≤ C) (bound : control S g C)
    (f : ℕ → ℝ) (hp : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ p ∈ P, 1 ≤ f p ∧ f p < (p:ℝ)) (dp : 0 < d)
    (cop : ∀ p ∈ P, ¬p ∣ d) :
    ∑ i ∈ mult S g d, weight P f (g i) ≤ C*price P f/d := by
  induction P using Finset.induction_on generalizing d with
  | empty => simpa [weight,price] using bound d dp
  | @insert p P hP ih =>
    have u := hp p (mem_insert_self ..)
    have v := h p (mem_insert_self ..)
    have a (q) (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have b (q) (hq : q ∈ P) := h q (mem_insert_of_mem hq)
    have t (j : ℕ) : ∑ i ∈ mult S g (d*p^j), weight P f (g i) ≤ C*price P f/(d*p^j) := by
      have c (q) (hq : q ∈ P) : ¬ q ∣ d*p^j := by
        intro e
        have l := (a _ hq).dvd_mul.mp e
        have w := (a _ hq).dvd_of_dvd_pow (l.resolve_left (cop _ (mem_insert_of_mem hq)))
        exact hP (((Nat.prime_dvd_prime_iff_eq (a _ hq) u).mp w) ▸ hq)
      simpa only [Nat.cast_mul,Nat.cast_pow] using ih a b (Nat.mul_pos dp (pow_pos u.pos j)) c
    have z := one_prime nz u (cop p (mem_insert_self ..)) dp
      (mul_nonneg cp (price_nonneg b)) v.1 v.2 t
    have e (i) : weight (insert p P) f (g i)=weight P f (g i)*f p^((g i).factorization p) := by
      rw [weight,prod_insert hP,mul_comm,weight]
    simp_rw [e]
    unfold price at *
    rw [prod_insert hP,mul_comm (fee ..),← mul_assoc]
    exact z

lemma product_estimate (nz : ∀ i ∈ S, g i ≠ 0) (cp : 0 ≤ C) (bound : control S g C)
    (f : ℕ → ℝ) (hp : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ p ∈ P, 1 ≤ f p ∧ f p < (p:ℝ)) :
    ∑ i ∈ S, weight P f (g i) ≤ C*price P f := by
  simpa [mult] using domination nz cp bound f hp h (by decide : 0 < 1)
    (fun p e => (hp p e).not_dvd_one)

end GreenSmooth
end

/- # The prime sum needed for a small positive moment -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {u : I → ℝ}
    {a b C : ℝ} {d p W : ℕ} {P : Finset ℕ}

lemma factors_log {n : ℕ} (h : n ≠ 0) :
    ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p = log n := by
  have eq : ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p = (n:ℝ) := by
    exact_mod_cast (show ∏ p ∈ n.primeFactors, p^n.factorization p=n from
      Nat.prod_factorization_pow_eq_self h)
  have nz (p) (hp : p ∈ n.primeFactors) : (p:ℝ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← eq,Real.log_prod nz]
  exact sum_congr rfl fun _ _ => (Real.log_pow ..).symm

lemma power_log (n : ℕ) (nz : n ≠ 0) (P : Finset ℕ) (s : n.primeFactors ⊆ P) :
    ∑ p ∈ P, (n.factorization p:ℝ)*log p = log n := by
  apply Eq.trans _ (factors_log nz)
  apply (sum_subset s _).symm
  intro p _ h
  have z : n.factorization p = 0 := by
    by_contra v
    exact h (Finsupp.mem_support_iff.mpr v)
  simp [z]

lemma factor_lower (hp : Nat.Prime p) (h : p ≤ W) :
    (W:ℝ)/p ≤ 2*(W.factorial.factorization p:ℝ) := by
  have a : W/p ≤ W.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
    have e : 1 ∈ Ico 1 (Nat.log p W+1+1) := mem_Ico.mpr ⟨le_rfl,by omega⟩
    simpa using single_le_sum (f:=fun i => W/p^i) (fun _ _ => Nat.zero_le _) e
  have b : 0 < W/p := Nat.div_pos h hp.pos
  have m : W ≤ 2*(W/p)*p := by
    have q := Nat.mod_add_div W p
    have r := Nat.mod_lt W hp.pos
    nlinarith
  apply (div_le_iff₀ (show (0:ℝ)<p by exact_mod_cast hp.pos)).mpr
  exact_mod_cast (m.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 a)))

def primes (W : ℕ) := W.factorial.primeFactors

lemma log_estimate (wp : 0 < W) : ∑ p ∈ primes W, log p/(p:ℝ) ≤ 2*log W := by
  have b (p) (hp : p ∈ primes W) :
      (W:ℝ)*(log p/(p:ℝ)) ≤ 2*((W.factorial.factorization p:ℝ)*log p) := by
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have t : p ≤ W := (Nat.Prime.dvd_factorial pp).mp dv
    have a : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast pp.one_lt.le)
    rw [show (W:ℝ)*(log p/p)=(W/p)*log p by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor_lower pp t) a
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<W by exact_mod_cast wp)
  have q := sum_le_sum b
  rw [← mul_sum,← mul_sum,primes,factors_log (Nat.factorial_ne_zero _)] at q
  apply q.trans
  have m := Real.log_le_log (by exact_mod_cast Nat.factorial_pos W)
    (show (W.factorial:ℝ) ≤ (W:ℝ)^W by exact_mod_cast Nat.factorial_le_pow W)
  rw [Real.log_pow] at m
  linarith only [m]

end GreenSmooth
end

/- # Bounding the product of prime factors in the moment estimate -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {u : I → ℝ}
    {a b C : ℝ} {d p W : ℕ} {P : Finset ℕ}

def bonus (a : ℝ) (p : ℕ) := Real.exp (a*log p)

lemma exp_small {x : ℝ} (l : 0 ≤ x) (h : x ≤ 1/4) :
    1 ≤ exp x ∧ exp x ≤ 3/2 ∧ exp x-1 ≤ (3/2)*x := by
  have one := Real.one_le_exp l
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
  have b : exp x ≤ 3/2 := by nlinarith only [e,mul_le_mul_of_nonneg_right h (exp_pos x).le]
  exact ⟨one,b,by nlinarith only [e,mul_le_mul_of_nonneg_right b l]⟩

lemma local_exp (ha : 0 ≤ a) (aw : a*log W ≤ 1/4) (pp : p ∈ primes W) :
    1 ≤ bonus a p ∧ bonus a p < (p:ℝ) ∧
      fee (bonus a p) p ≤ exp (6*a*(log p/(p:ℝ))) := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pp
  have pw := (Nat.Prime.dvd_factorial pr).mp dv
  have pl : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
  have pos : (0:ℝ)<p := by linarith
  have q := Real.log_nonneg (show (1:ℝ) ≤ p by linarith)
  have ap : a*log p ≤ 1/4 := (mul_le_mul_of_nonneg_left
    (Real.log_le_log pos (by exact_mod_cast pw : (p:ℝ) ≤ W)) ha).trans aw
  obtain ⟨one,b,v⟩ := exp_small (mul_nonneg ha q) ap
  have t : bonus a p ≤ 3/2 := b
  have u : bonus a p < (p:ℝ) := by linarith
  refine ⟨one,u,?_⟩
  apply le_trans _ (Real.add_one_le_exp _)
  rw [fee,add_comm]
  apply add_le_add_left
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (sub_pos.mpr u) pos).mpr
  have aux : bonus a p-1 ≤ 3/2*(a*log p) := v
  have m : (p:ℝ) ≤ 4*((p:ℝ)-bonus a p) := by linarith
  linarith only [mul_le_mul_of_nonneg_right aux pos.le,
    mul_le_mul_of_nonneg_left m (mul_nonneg ha q)]

lemma price_bound (wp : 0 < W) (ha : 0 ≤ a) (aw : a*log W ≤ 1/4) :
    price (primes W) (bonus a) ≤ exp 3 := by
  have pos (p) (hp : p ∈ primes W) : 0 ≤ fee (bonus a p) p := by
    obtain ⟨t,u,_⟩ := local_exp ha aw hp
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr u.le))
  apply (prod_le_prod pos (fun _ q => (local_exp ha aw q).2.2)).trans
  rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
  linarith only [aw,mul_le_mul_of_nonneg_left (log_estimate wp) ha]

end GreenSmooth
end

/- # A uniform Rankin bound under divisor domination -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {u : I → ℝ}
    {a b C : ℝ} {d p W : ℕ} {P : Finset ℕ}

def smooth (W n : ℕ) := n.primeFactors ⊆ primes W

lemma price_of_value {n : ℕ} (h : smooth W n) (nz : n ≠ 0) :
    weight (primes W) (bonus a) n = exp (a*log n) := by
  have v (p : ℕ) : bonus a p ^ (n.factorization p)=
      exp (a*((n.factorization p:ℝ)*log p)) := by
    rw [bonus,← exp_nat_mul]
    ring_nf
  unfold weight
  simp_rw [v]
  rw [← exp_sum,← mul_sum,power_log n nz _ h]

theorem smooth_moment (nz : ∀ i ∈ S, g i ≠ 0) (cp : 0 ≤ C) (bound : control S g C)
    (wp : 0 < W) (ha : 0 ≤ a) (aw : a*log W ≤ 1/4) :
    ∑ i ∈ S, weight (primes W) (bonus a) (g i) ≤ C*exp 3 := by
  have h (p) (hp : p ∈ primes W) : 1 ≤ bonus a p ∧ bonus a p < (p:ℝ) :=
    ⟨(local_exp ha aw hp).1,(local_exp ha aw hp).2.1⟩
  apply (product_estimate nz cp bound _ (fun _ q => Nat.prime_of_mem_primeFactors q) h).trans
  exact mul_le_mul_of_nonneg_left (price_bound wp ha aw) cp

theorem smooth_tail (nz : ∀ i ∈ S, g i ≠ 0) (cp : 0 ≤ C) (bound : control S g C)
    (wp : 0 < W) (ha : 0 ≤ a) (aw : a*log W ≤ 1/4)
    (sub : T ⊆ S) (big : ∀ i ∈ T, smooth W (g i) ∧ b ≤ log (g i)) :
    (T.card:ℝ) ≤ C*exp (3-a*b) := by
  rw [exp_sub,← mul_div_assoc]
  apply (le_div_iff₀ (exp_pos _)).mpr
  apply le_trans _ (smooth_moment nz cp bound wp ha aw)
  have bd (i) (hi : i ∈ T) : exp (a*b) ≤ weight (primes W) (bonus a) (g i) := by
    obtain ⟨u,v⟩ := big i hi
    rw [price_of_value u (nz _ (sub hi)),Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left v ha
  have q := sum_le_sum bd
  rw [sum_const,nsmul_eq_mul] at q
  exact q.trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
    prod_nonneg fun _ _ => pow_nonneg (exp_pos _).le _)


end GreenSmooth
end

/- # The content of a displacement and divisibility in the grid -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
open GreenBlocks GreenGrid OrchardRoots
variable {S : Finset Cell} {N W d k r : ℕ} {a b : ℝ} {u v : Cell}
    {p : ↥S × ↥S}

def distance (x y : ℕ) := ((y:ℤ)-x).natAbs

def content (x y : Cell) := Nat.gcd (distance x.1 y.1) (distance x.2 y.2)

lemma dvd_content : d ∣ content u v ↔ residues d u v := by
  rw [content,Nat.dvd_gcd_iff]
  simp only [distance,residues,Nat.modEq_iff_dvd,Int.natCast_dvd]

lemma content_nonzero (e : u ≠ v) : content u v ≠ 0 := by
  intro z
  have g : 0 ∣ content u v := z ▸ dvd_refl _
  have f := dvd_content.mp g
  apply e
  apply Prod.ext
  · simpa only [Nat.ModEq,Nat.mod_zero] using f.1
  simpa only [Nat.ModEq,Nat.mod_zero] using f.2

lemma mod_limit {x y : ℕ} (a : x<N) (c : y<N) (h : N ≤ d) (eq : x ≡ y [MOD d]) : x=y := by
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (a.trans_le h),Nat.mod_eq_of_lt (c.trans_le h)] at eq

lemma content_lt (u' : u ∈ range N ×ˢ range N) (v' : v ∈ range N ×ˢ range N)
    (e : u ≠ v) : content u v < N := by
  by_contra! h
  obtain ⟨x,y⟩ := mem_product.mp u'
  obtain ⟨p,q⟩ := mem_product.mp v'
  have r := dvd_content.mp (dvd_refl (content u v))
  exact e (Prod.ext (mod_limit (mem_range.mp x) (mem_range.mp p) h r.1)
    (mod_limit (mem_range.mp y) (mem_range.mp q) h r.2))

def pairs (S : Finset Cell) := windows ↥S

def size (p : ↥S × ↥S) := content p.1.val p.2.val

lemma pairs_mem (h : p ∈ pairs S) : p.1.val ≠ p.2.val :=
  fun e => (mem_offDiag.mp h).2.2 (Subtype.ext e)

lemma pairs_nz (h : p ∈ pairs S) : size p ≠ 0 :=
  content_nonzero (pairs_mem h)

lemma pair_residue_count (s : S ⊆ range N ×ˢ range N)
    (cap : Capped (S.image pt) k) (d : ℕ) :
    (mult (pairs S) size d).card ≤ S.card*((N/d+1)*k) := by
  rw [← Fintype.card_coe S,← card_univ]
  apply part_le (f:=Prod.snd) (fun _ _ => mem_univ _)
  intro y _
  apply le_trans _ (residue_size (p:=d) s cap y)
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    obtain ⟨v,e⟩ := mem_filter.mp ht
    rw [← e]
    exact mem_filter.mpr ⟨mem_univ _,dvd_content.mp (mem_filter.mp v).2⟩
  exact fun _ h _ g eq => Prod.ext eq ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)

end GreenSmooth
end

/- # Large common divisors in a capped square grid -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
open GreenBlocks GreenGrid OrchardRoots
variable {S : Finset Cell} {N W d k r : ℕ} {a b : ℝ} {u v : Cell}
    {p : ↥S × ↥S}

def scaleCost (k N n : ℕ) := 2*k*N*n

lemma grid_domination (s : S ⊆ range N ×ˢ range N) (cap : Capped (S.image pt) k) :
    control (pairs S) size (scaleCost k N S.card) := by
  intro d dp
  apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℝ)<d)).mpr
  suffices v : (mult (pairs S) size d).card*d ≤ scaleCost k N S.card by exact_mod_cast v
  by_cases h : d ≤ N
  · have m : (N/d+1)*d ≤ 2*N := by
      rw [add_mul,one_mul,two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) h
    apply (Nat.mul_le_mul_right d (pair_residue_count s cap d)).trans
    unfold scaleCost
    calc
      _ = S.card*k*((N/d+1)*d) := by ring
      _ ≤ S.card*k*(2*N) := Nat.mul_le_mul_left _ m
      _ = _ := by ring
  have v : mult (pairs S) size d=∅ := by
    ext p
    simp only [notMem_empty,iff_false]
    intro hp
    obtain ⟨z,w⟩ := mem_filter.mp hp
    have e : d ≤ size p := Nat.le_of_dvd (Nat.pos_of_ne_zero (pairs_nz z)) w
    exact h (e.trans (content_lt (s p.1.property) (s p.2.property) (pairs_mem z)).le)
  simp [v]

def bigPairs (S : Finset Cell) (b : ℝ) :=
  (pairs S).filter fun p => b ≤ log (size p)

lemma smooth_residual (h : p ∈ pairs S) (u : p ∉ primePairs S W) : smooth W (size p) := by
  intro q hq
  obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp hq
  have m : q ≤ W := by
    by_contra! e
    exact u (mem_filter.mpr ⟨mem_univ _,pairs_mem h,q,qp,e,dvd_content.mp dv⟩)
  exact Nat.mem_primeFactors.mpr ⟨qp,qp.dvd_factorial.mpr m,Nat.factorial_ne_zero _⟩

theorem grid_tail (s : S ⊆ range N ×ˢ range N) (cap : Capped (S.image pt) k)
    (wp : 0 < W) (ha : 0 ≤ a) (aw : a*log W ≤ 1/4) (b : ℝ) :
    ((bigPairs S b).card:ℝ) ≤ (primePairs S W).card +
      (scaleCost k N S.card:ℝ)*exp (3-a*b) := by
  let T := bigPairs S b \ primePairs S W
  have cond (p) (hp : p ∈ T) : smooth W (size p) ∧ b ≤ log (size p) := by
    obtain ⟨z,v⟩ := mem_sdiff.mp hp
    obtain ⟨x,y⟩ := mem_filter.mp z
    exact ⟨smooth_residual x v,y⟩
  have sub : T ⊆ pairs S := sdiff_subset.trans (filter_subset ..)
  have tail := smooth_tail (fun _ q => pairs_nz q) (Nat.cast_nonneg _) (grid_domination s cap)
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

end GreenSmooth
end

/- # Local rational ratios from two small contents -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
open GreenBlocks GreenGrid OrchardRoots
variable {x y z : Cell} {t : ℝ} {a b d k N Q r W : ℕ} {S : Finset Cell}

lemma coefficient (t : ℝ) (x y u v : ℤ)
    (a : (u:ℝ)=t*x) (b : (v:ℝ)=t*y) :
    ∃ c : ℤ, (c:ℝ)=t*Int.gcd x y ∧ c.natAbs ∣ Int.gcd u v := by
  let c := u*Int.gcdA x y + v*Int.gcdB x y
  have e : (c:ℝ)=t*Int.gcd x y := by
    have m := congrArg (fun z : ℤ => (z:ℝ)) (Int.gcd_eq_gcd_ab x y)
    push_cast at m
    unfold c
    push_cast
    rw [m,a,b]
    ring
  have d (r s : ℤ) (p : (s:ℝ)=t*r) (q : (Int.gcd x y : ℤ) ∣ r) : c ∣ s := by
    obtain ⟨w,rfl⟩ := q
    refine ⟨w,?_⟩
    apply Int.cast_injective (α:=ℝ)
    rw [p,Int.cast_mul c w,e]
    push_cast
    ring
  exact ⟨c,e,Int.dvd_gcd (Int.natAbs_dvd.mpr (d _ _ a (Int.gcd_dvd_left x y)))
    (Int.natAbs_dvd.mpr (d _ _ b (Int.gcd_dvd_right x y)))⟩

lemma ratio_content (e : pt z = t • (pt y-pt x) + pt x) :
    ∃ c : ℤ, (c:ℝ)=t*content x y ∧ c.natAbs ∣ content x z := by
  have d := sub_eq_iff_eq_add.mpr e
  have u := congrArg Prod.fst d
  have v := congrArg Prod.snd d
  exact coefficient t ((y.1:ℤ)-x.1) ((y.2:ℤ)-x.2) ((z.1:ℤ)-x.1) ((z.2:ℤ)-x.2)
    (by push_cast;exact u) (by push_cast;exact v)

def menu (Q : ℕ) :=
  (((Finset.Icc (-(Q:ℤ)) (Q:ℤ)) ×ˢ range (Q+1)).image
    (fun p : ℤ × ℕ => (p.1:ℝ)/p.2)).filter (fun t => t ≠ 0 ∧ t ≠ 1)

lemma count_menu (Q : ℕ) : (menu Q).card ≤ (2*Q+1)*(Q+1) := by
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  rw [card_product,card_range,Int.card_Icc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma in_menu (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (e : pt z=t • (pt y-pt x)+pt x) (u : content x y ≤ Q) (v : content x z ≤ Q) :
    t ∈ menu Q := by
  have p := content_nonzero xy
  have q := content_nonzero xz
  obtain ⟨c,hc,g⟩ := ratio_content e
  have w := (Nat.le_of_dvd (Nat.pos_of_ne_zero q) g).trans v
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(c,content x y),mem_product.mpr ⟨mem_Icc.mpr
    ⟨by dsimp;omega,by dsimp;omega⟩,mem_range.mpr (Nat.lt_succ_of_le u)⟩,?_⟩,?_,?_⟩
  · exact (div_eq_iff (by exact_mod_cast p : (content x y:ℝ) ≠ 0)).mpr hc
  · intro l
    exact xz (pt_inj (by simpa [l] using e.symm))
  intro l
  exact yz (pt_inj (by simpa [l] using e.symm))

end GreenSmooth
end

/- # Short ratio lists and exceptional lines on the grid -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open OrchardRoots.Energy (lineOf Line)
variable {x y z : Cell} {t : ℝ} {a b d k N Q r W : ℕ} {S : Finset Cell}
    {T U : Finset Triple} {A : Finset P} {p : Triple}

def viaMenu (Q : ℕ) (p : Triple) := ∃ t ∈ menu Q, p.2.2=t • (p.2.1-p.1)+p.1

def menuRecords (A : Finset P) (Q : ℕ) :=
  A.biUnion fun x => (menu Q).biUnion fun t =>
    ((A.erase x).filter (fun y => t • (y-x)+x ∈ A)).image fun y => (x,y,t • (y-x)+x)

lemma menuRecords_count (A : Finset P) (Q : ℕ) :
    (menuRecords A Q).card ≤ GreenRatios.incidence A (fun _ => menu Q) := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro x _
  apply card_biUnion_le.trans
  apply sum_le_sum
  exact fun _ _ => card_image_le

lemma small_records (g : triples A T) :
    (T.filter (viaMenu Q)).card ≤ GreenRatios.incidence A (fun _ => menu Q) := by
  apply le_trans _ (menuRecords_count ..)
  apply card_le_card
  intro p hp
  obtain ⟨h,t,m,e⟩ := mem_filter.mp hp
  obtain ⟨x,y,z,ne,_⟩ := g _ h
  exact mem_biUnion.mpr ⟨p.1,x,mem_biUnion.mpr ⟨t,m,mem_image.mpr
    ⟨p.2.1,mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,y⟩,e ▸ z⟩,
      Prod.ext rfl (Prod.ext rfl e.symm)⟩⟩⟩

def carrier (p : ↥S × ↥S) : Line := line[ℝ,pt p.1.val,pt p.2.val]

lemma pair_large (a : x ∈ S) (b : y ∈ S) (ne : x ≠ y) (lt : Q < content x y) :
    line[ℝ,pt x,pt y] ∈ (bigPairs S (log (Q+1:ℝ))).image carrier := by
  let p : ↥S × ↥S := (⟨x,a⟩,⟨y,b⟩)
  have w : p ∈ pairs S := mem_offDiag.mpr
    ⟨mem_univ _,mem_univ _,fun e => ne (congrArg Subtype.val e)⟩
  have v : Q+1 ≤ size p := lt
  exact mem_image.mpr ⟨p,mem_filter.mpr
    ⟨w,Real.log_le_log (by positivity) (by exact_mod_cast v)⟩,rfl⟩

lemma grid_witness (q : p.2.2 ∈ line[ℝ,p.1,p.2.1]) :
    ∃ t : ℝ, p.2.2=t • (p.2.1-p.1)+p.1 := by
  rw [← vsub_vadd p.2.2 p.1,vadd_left_mem_affineSpan_pair] at q
  obtain ⟨t,h⟩ := q
  exact ⟨t,by rw [show t • (p.2.1-p.1)=p.2.2-p.1 from h,sub_add_cancel]⟩

lemma large_carrier (g : triples (S.image pt) T) (hp : p ∈ T) (e : ¬viaMenu Q p) :
    lineOf p ∈ (bigPairs S (log (Q+1:ℝ))).image carrier := by
  obtain ⟨a,b,c,h,j,l,q⟩ := g _ hp
  obtain ⟨x,hx,xp⟩ := mem_image.mp a
  obtain ⟨y,hy,yp⟩ := mem_image.mp b
  obtain ⟨z,hz,zp⟩ := mem_image.mp c
  have ij : x ≠ y := by rintro rfl;exact h (xp.symm.trans yp)
  have il : x ≠ z := by rintro rfl;exact j (xp.symm.trans zp)
  have jl : y ≠ z := by rintro rfl;exact l (yp.symm.trans zp)
  by_cases u : Q < content x y
  · have m := pair_large hx hy ij u
    rw [xp,yp] at m
    exact m
  by_cases v : Q < content x z
  · have m := pair_large hx hz il v
    rw [xp,zp,affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) q j] at m
    exact m
  obtain ⟨t,w⟩ := grid_witness q
  exact (e ⟨t,in_menu ij il jl (by rw [xp,yp,zp]; exact w) (le_of_not_gt u) (le_of_not_gt v),w⟩).elim

end GreenSmooth
end

/- # A finite estimate for all selected triples on a capped lattice -/

noncomputable section
open scoped Classical
open Finset

namespace GreenSmooth

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open OrchardRoots.Energy (lineOf Line)
variable {x y z : Cell} {t : ℝ} {a b d k N Q r W : ℕ} {S : Finset Cell}
    {T U : Finset Triple} {A : Finset P} {p : Triple}

def low (S : Finset Cell) (Q : ℕ) := GreenRatios.incidence (S.image pt) (fun _ => menu Q)

lemma low_power (hk : 1 ≤ k) (cap : Green69.AtMostOnLine k (S.image pt)) (Q : ℕ) :
    low S Q ^ 8 ≤ 25*k^2*(S.card*((2*Q+1)*(Q+1)))^6*S.card^7*GreenRatios.energy (S.image pt) := by
  have g : GreenRatios.genuine (S.image pt) (fun _ => menu Q) :=
    fun _ _ _ h => (mem_filter.mp h).2
  have e := GreenRatios.local_lists hk cap g
  rw [sum_const,smul_eq_mul,card_image_of_injective _ pt_inj] at e
  apply e.trans
  have := count_menu Q
  gcongr

lemma grid_split (cap : Green69.AtMostOnLine k (S.image pt))
    (h : triples (S.image pt) T) (Q : ℕ) :
    T.card ≤ low S Q + (bigPairs S (log (Q+1:ℝ))).card*k^3 := by
  let L := T.filter (viaMenu Q)
  let H := T.filter fun t => ¬ viaMenu Q t
  have s : H ⊆ T := filter_subset ..
  have z : H.image lineOf ⊆ (bigPairs S (log (Q+1:ℝ))).image carrier :=
    image_subset_iff.mpr (fun _ q => large_carrier h (s q) (mem_filter.mp q).2)
  have size := (triples.lines cap (h.sub s)).trans (Nat.mul_le_mul_right _
    ((card_le_card z).trans card_image_le))
  have p : L.card+H.card=T.card := card_filter_add_card_filter_not ..
  exact p.ge.trans (Nat.add_le_add (small_records h) size)

def primeTerm (k N r d W n : ℕ) : ℝ :=
  2*primeCost k N r d W*n+4*bitCost N d*(n:ℝ)^2/(d:ℝ)^2

lemma prime_real (s : S ⊆ range N ×ˢ range N) (cap : Capped (S.image pt) k)
    (hr : 0 < r) (hd : 2 ≤ d) (W : ℕ) :
    ((primePairs S W).card:ℝ) ≤ primeTerm k N r d W S.card := by
  have dpos : 0 < d := by omega
  have p : (d:ℝ)^2 * (primePairs S W).card ≤
      2*(primeCost k N r d W:ℝ)*(d:ℝ)^2*S.card +
        2*((bitCost N d:ℝ)*2)*(S.card:ℝ)^2 := by exact_mod_cast prime_pairs s cap hr hd W
  unfold primeTerm
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < (d:ℝ)^2)]
  linarith only [p]

def divisorTerm (k N n Q : ℕ) (a : ℝ) : ℝ :=
  (scaleCost k N n:ℝ)*exp (3-a*log (Q+1:ℝ))

/-- The three terms account respectively for low ratios, large common
prime factors of a displacement and large smooth contents. -/
theorem grid_records (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt))
    (h : triples (S.image pt) T) (hr : 0 < r) (hd : 2 ≤ d)
    (wp : 0 < W) {a : ℝ} (ha : 0 ≤ a) (aw : a*log W ≤ 1/4) (Q : ℕ) :
    (T.card:ℝ) ≤ low S Q +
      (primeTerm k N r d W S.card+divisorTerm k N S.card Q a)*(k:ℝ)^3 := by
  have q := capped_of_green cap
  have le : (T.card:ℝ) ≤ low S Q+((bigPairs S (log (Q+1:ℝ))).card:ℝ)*(k:ℝ)^3 :=
    by exact_mod_cast grid_split cap h Q
  apply le.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (grid_tail s q wp ha aw _).trans (add_le_add_left (prime_real s q hr hd W) _)


end GreenSmooth
end
