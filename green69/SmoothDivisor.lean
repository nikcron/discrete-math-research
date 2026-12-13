import InsideClasses

/-! # Small prime divisors and the three contributions to a large content

Strengthen the previous elementary Rankin lemma from smooth numbers to
numbers with a smooth divisor. Allow a fixed positive exponent even
when the prime cutoff grows. The extra cost is bounded explicitly when
the cutoff is a large fixed power of a logarithm. This leaves both
the large-prime sampling bound and the intermediate-prime recursion
at their full strength.

See GreenContent.divisor_tail, smooth_count and three_cost. The
alternative estimates for a single large prime are those already
proved in Lattice and HeightMinors.
-/

/- # The cost of a fixed positive divisor moment -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {a b C : ℝ} {d p f n W L j J D : ℕ}
open GreenSmooth (bonus fee weight primes smooth control)

lemma exp_gap (x : ℝ) : exp x - 1 ≤ exp x*x := by
  have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at t
  linarith only [t]

lemma power_half (ha : 0 ≤ a) (small : a ≤ 1/2) (pr : Nat.Prime p) :
    1 ≤ bonus a p ∧ bonus a p ≤ 3*(p:ℝ)/4 := by
  have q : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
  have t := log_nonneg (show (1:ℝ) ≤ p by linarith)
  refine ⟨one_le_exp (mul_nonneg ha t),?_⟩
  have m : (bonus a p)^2 ≤ (p:ℝ) := calc
    _ = exp ((2:ℕ)*(a*log p)) := (exp_nat_mul _ 2).symm
    _ ≤ exp (log p) := by
      rw [exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right small t]
    _ = _ := exp_log (by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  exact m.trans (by nlinarith only [q,mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) p)])

lemma factor_charge (ha : 0 ≤ a) (small : a ≤ 1/2) (h : p ∈ primes W) :
    fee (bonus a p) p ≤ exp ((4*a*bonus a W)*(log p/(p:ℝ))) := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
  have pw := pr.dvd_factorial.mp dv
  have pos : (0:ℝ)<p := by exact_mod_cast pr.pos
  have q : 0 ≤ log p := log_nonneg (by exact_mod_cast (show 1 ≤ p from pr.pos))
  have b := (power_half ha small pr).2
  have bound : bonus a p ≤ bonus a W :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_le_log pos (by exact_mod_cast pw)) ha)
  have f : bonus a p-1 ≤ bonus a W*(a*log p) :=
    (exp_gap _).trans (mul_le_mul_of_nonneg_right bound (mul_nonneg ha q))
  apply le_trans _ (add_one_le_exp _)
  rw [fee,add_comm]
  apply add_le_add_left
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-bonus a p) pos).mpr
  have t : (p:ℝ) ≤ 4*((p:ℝ)-bonus a p) := by linarith
  linarith only [mul_le_mul_of_nonneg_right f pos.le,mul_le_mul_of_nonneg_left t
    (by unfold bonus;positivity : 0 ≤ bonus a W*(a*log p))]

lemma moment_base (ha : 0 ≤ a) (small : a ≤ 1/2) (h : p ∈ primes W) :
    1 ≤ bonus a p ∧ bonus a p < (p:ℝ) := by
  have q := power_half ha small (Nat.prime_of_mem_primeFactors h)
  exact ⟨q.1,by linarith [q.1,q.2]⟩

lemma euler (wp : 0 < W) (ha : 0 ≤ a) (small : a ≤ 1/2) :
    GreenSmooth.price (primes W) (bonus a) ≤ exp (8*exp (2*a*log W)) := by
  have pos (p) (hp : p ∈ primes W) : 0 ≤ fee (bonus a p) p := by
    obtain ⟨t,u⟩ := moment_base ha small hp
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr u.le))
  apply (prod_le_prod pos (fun _ q => factor_charge ha small q)).trans
  rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
  have z : a*log W ≤ bonus a W := by
    unfold bonus
    linarith only [add_one_le_exp (a*log W)]
  have bp : 0 ≤ bonus a W := (exp_pos _).le
  rw [show 2*a*log W = a*log W+a*log W by ring,exp_add]
  change 4*a*bonus a W*(∑ p ∈ primes W, log p/(p:ℝ)) ≤ 8*(bonus a W*bonus a W)
  linarith only [mul_le_mul_of_nonneg_left (GreenSmooth.log_estimate wp)
    (by positivity : 0 ≤ a*bonus a W),mul_le_mul_of_nonneg_right z bp]

end GreenContent
end

/- # A tail bound for large smooth divisors, with the remaining factor arbitrary -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {a b C : ℝ} {d p f n W L j J D : ℕ}
open GreenSmooth (bonus fee weight primes smooth control)

lemma grow_weight (ha : 0 ≤ a) (small : a ≤ 1/2) (nz : n ≠ 0) (dv : d ∣ n) :
    weight (primes W) (bonus a) d ≤ weight (primes W) (bonus a) n := by
  have t := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero nz dv) nz).mpr dv
  exact prod_le_prod (fun _ _ => pow_nonneg (exp_pos _).le _)
    (fun p h => pow_le_pow_right₀ (moment_base ha small h).1 (t p))

lemma fixed_moment (nz : ∀ i ∈ S, g i ≠ 0) (cp : 0 ≤ C) (bound : control S g C)
    (wp : 0 < W) (ha : 0 ≤ a) (small : a ≤ 1/2) :
    ∑ i ∈ S, weight (primes W) (bonus a) (g i) ≤ C*exp (8*exp (2*a*log W)) :=
  (GreenSmooth.product_estimate nz cp bound _ (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => moment_base ha small h)).trans
      (mul_le_mul_of_nonneg_left (euler wp ha small) cp)

def has_smooth (W n t : ℕ) := ∃ d, d ∣ n ∧ smooth W d ∧ t ≤ d

theorem divisor_tail (nz : ∀ i ∈ S, g i ≠ 0) (cp : 0 ≤ C) (bound : control S g C)
    (wp : 0 < W) (ha : 0 ≤ a) (small : a ≤ 1/2) (fp : 0 < f)
    (sub : T ⊆ S) (large : ∀ i ∈ T, has_smooth W (g i) f) :
    (T.card:ℝ) ≤ C*exp (8*exp (2*a*log W)-a*log f) := by
  rw [exp_sub,← mul_div_assoc]
  apply (le_div_iff₀ (exp_pos _)).mpr
  apply le_trans _ (fixed_moment nz cp bound wp ha small)
  have bd (i) (hi : i ∈ T) : exp (a*log f) ≤ weight (primes W) (bonus a) (g i) := by
    obtain ⟨d,dv,h,q⟩ := large _ hi
    apply le_trans _ (grow_weight ha small (nz _ (sub hi)) dv)
    rw [GreenSmooth.price_of_value h (fp.trans_le q).ne',exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      (log_le_log (by exact_mod_cast fp) (by exact_mod_cast q)) ha
  have u := sum_le_sum bd
  rw [sum_const,nsmul_eq_mul] at u
  exact u.trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
    prod_nonneg fun _ _ => pow_nonneg (exp_pos _).le _)

lemma smooth_prime (h : Nat.Prime p) (le : p ≤ W) : smooth W p := by
  intro q hq
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
  obtain rfl := (Nat.prime_dvd_prime_iff_eq pr h).mp dv
  exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_factorial.mpr le,Nat.factorial_ne_zero _⟩

lemma smooth_mul (a : smooth W d) (b : smooth W f) : smooth W (d*f) := by
  intro q h
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp nz
  rcases pr.dvd_mul.mp dv with u|u
  · exact a (Nat.mem_primeFactors.mpr ⟨pr,u,x⟩)
  exact b (Nat.mem_primeFactors.mpr ⟨pr,u,y⟩)

lemma factor_split (L : ℕ) (nz : n ≠ 0) (h : ∀ p : ℕ, Nat.Prime p → p ∣ n → p < roof J) :
    ∃ d f, n=d*f ∧ middle L J d ∧ smooth (cut L) f := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => exact ⟨1,1,one_mul 1 |>.symm,fun _ hp dv => (hp.not_dvd_one dv).elim,
      by simp [smooth]⟩
  | prime p hp =>
    by_cases small : p ≤ cut L
    · exact ⟨1,p,(one_mul p).symm,fun _ hq dv => (hq.not_dvd_one dv).elim,
        smooth_prime hp small⟩
    refine ⟨p,1,(mul_one p).symm,?_,by simp [smooth]⟩
    intro q pr dv
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pr hp).mp dv
    exact zone_exists pr (lt_of_not_ge small) (h _ pr (dvd_refl _))
  | mul x y ix iy =>
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    obtain ⟨d,f,u,hx,e⟩ := ix a (fun p hp dv => h p hp (dvd_mul_of_dvd_left dv _))
    obtain ⟨l,r,v,hy,w⟩ := iy b (fun p hp dv => h p hp (dvd_mul_of_dvd_right dv _))
    refine ⟨d*l,f*r,by rw [u,v];ring,?_,smooth_mul e w⟩
    intro p hp dv
    exact (hp.dvd_mul.mp dv).elim (hx p hp) (hy p hp)

end GreenContent
end

/- # A power of a logarithm as the small prime cutoff -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {a b C : ℝ} {d p f n W L j J D : ℕ}
open GreenSmooth (bonus fee weight primes smooth control)

def rho : ℝ := 1/32768
def feeCap (D : ℕ) := ⌈exp (1+16*(D:ℝ))⌉₊
def depth (j : ℕ) := 128*j
def cutoff (j : ℕ) := roof (depth j) ^ 2

lemma power_x (lp : 0 < L) :
    (exp (2*rho*log (cut L))^2)^8 = 2*(L:ℝ) := by
  rw [← pow_mul,← Real.exp_nat_mul,cut]
  push_cast
  rw [Real.log_pow]
  unfold rho
  push_cast
  convert exp_log (by positivity : 0 < 2*(L:ℝ)) using 2
  ring

lemma square_x (lp : 0 < L) (bit : 2*L ≤ D*(j+1)^5) :
    exp (2*rho*log (cut L))^2 ≤ (D:ℝ)*(j+1) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp
  rw [power_x lp]
  have u := bit.trans (show D*(j+1)^5 ≤ (D*(j+1))^8 from by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) D)
      (Nat.pow_le_pow_right (Nat.succ_pos j) (by decide)))
  exact_mod_cast u

lemma x_charge (lp : 0 < L) (bit : 2*L ≤ D*(j+1)^5) :
    8*exp (2*rho*log (cut L)) ≤ (j:ℝ)+1+16*D := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<j+1 by positivity)
  linarith only [sq_nonneg ((j:ℝ)+1-4*exp (2*rho*log (cut L))),square_x lp bit]

lemma roof_log (j : ℕ) : rho*log (roof (depth j)) = 4*((j:ℝ)*log 2) := by
  unfold roof depth rho
  push_cast
  rw [Real.log_pow,Real.log_pow]
  push_cast
  ring

lemma smooth_scale (lp : 0 < L) (bit : 2*L ≤ D*(j+1)^5) :
    (2:ℝ)^j*exp (8*exp (2*rho*log (cut L))-rho*log (roof (depth j))) ≤ feeCap D := by
  apply le_trans _ (Nat.le_ceil _)
  rw [roof_log,← Real.exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul,← exp_add]
  rw [exp_log (by norm_num : (0:ℝ)<2),exp_le_exp]
  have a : (1:ℝ) ≤ 3*log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [x_charge lp bit,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]

lemma smooth_count (nz : ∀ i ∈ S, g i ≠ 0) (cp : 0 ≤ C) (bound : control S g C)
    (lp : 0 < L) (bit : 2*L ≤ D*(j+1)^5) (sub : T ⊆ S)
    (large : ∀ i ∈ T, has_smooth (cut L) (g i) (roof (depth j))) :
    (2:ℝ)^j*T.card ≤ C*feeCap D := by
  have t := divisor_tail nz cp bound (by unfold cut;positivity : 0 < cut L)
    (by unfold rho;norm_num : 0 ≤ rho) (by unfold rho;norm_num)
    (roof_pos (depth j)) sub large
  apply (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^j)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (smooth_scale lp bit) cp

end GreenContent
end

/- # Charging each pair to a large prime or a divisor in one of two ranges -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {I : Type} {S T : Finset I} {g : I → ℕ} {a b C : ℝ} {d p f n W L j J D : ℕ}
open GreenSmooth (bonus fee weight primes smooth control)

def selected (S : Finset I) (g : I → ℕ) (L J : ℕ) := S.filter fun i =>
  ∃ d, d ∣ g i ∧ roof J ≤ d ∧ middle L J d

lemma depth_ge (j : ℕ) : j ≤ depth j := by unfold depth;omega

lemma beyond (hj : 0 < j) : (2^j)^100 < roof (depth j) := by
  apply lt_of_lt_of_le _ (roof_mono (depth_ge j))
  exact Nat.pow_lt_pow_right (by simpa using Nat.pow_lt_pow_right (by decide : 1<2) hj)
    (by decide : 100<1024)

lemma large_factor (hj : 0 < j) (nz : n ≠ 0) (sm : smooth ((2^j)^100) n)
    (lg : log (cutoff j+1:ℝ) ≤ log n) (no : ¬∃ d, d ∣ n ∧ roof (depth j) ≤ d ∧ middle L (depth j) d) :
    has_smooth (cut L) n (roof (depth j)) := by
  have t : ∀ p : ℕ, Nat.Prime p → p ∣ n → p < roof (depth j) := by
    intro p hp dv
    have u := Nat.mem_primeFactors.mp (sm (Nat.mem_primeFactors.mpr ⟨hp,dv,nz⟩))
    exact (hp.dvd_factorial.mp u.2.1).trans_lt (beyond hj)
  obtain ⟨d,f,h,m,s⟩ := factor_split L nz t
  have dm : d ∣ n := h ▸ dvd_mul_right ..
  have small : d < roof (depth j) := lt_of_not_ge (fun e => no ⟨d,dm,e,m⟩)
  refine ⟨f,by rw [h];exact dvd_mul_left ..,s,?_⟩
  have gt : cutoff j+1 ≤ n := by
    exact_mod_cast (Real.log_le_log_iff (by positivity)
      (by exact_mod_cast Nat.pos_of_ne_zero nz : (0:ℝ)<n)).mp lg
  by_contra! a
  have b : n ≤ cutoff j := by rw [h,cutoff,sq];exact Nat.mul_le_mul small.le a.le
  exact (Nat.not_succ_le_self _ (gt.trans b)).elim

theorem three_cost {P : Finset I} {V : ℕ} (hj : 0 < j) (nz : ∀ i ∈ S, g i ≠ 0)
    (bound : control S g (V:ℝ)) (lp : 0 < L) (bit : 2*L ≤ D*(j+1)^5)
    (left : ∀ i ∈ S, i ∉ P → smooth ((2^j)^100) (g i)) :
    2^j*(S.filter fun i => log (cutoff j+1:ℝ) ≤ log (g i)).card ≤
      2^j*P.card + 2^(depth j)*(selected S g L (depth j)).card + V*feeCap D := by
  let R := selected S g L (depth j)
  let E := S.filter fun i => log (cutoff j+1:ℝ) ≤ log (g i)
  let T := E \ (P ∪ R)
  have sub : T ⊆ S := sdiff_subset.trans (filter_subset ..)
  have large (i : I) (hi : i ∈ T) : has_smooth (cut L) (g i) (roof (depth j)) := by
    obtain ⟨q,z⟩ := mem_sdiff.mp hi
    obtain ⟨x,y⟩ := mem_filter.mp q
    apply large_factor hj (nz i x) (left i x (fun p => z (mem_union_left _ p))) y
    exact fun e => z (mem_union_right _ (mem_filter.mpr ⟨x,e⟩))
  have b : 2^j*T.card ≤ V*feeCap D :=
    by exact_mod_cast smooth_count nz (Nat.cast_nonneg _) bound lp bit sub large
  have q : E.card ≤ P.card+R.card+T.card := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le P R) T.card)
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro i hi
    by_cases h : i ∈ P ∪ R
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  apply (Nat.mul_le_mul_left _ q).trans
  rw [mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (depth_ge j))) _) b

variable {α : Type} [DecidableEq α]

lemma selected_pairs (A : Finset α) (c : α → α → ℕ) (L J : ℕ) :
    (selected (GreenGrid.windows ↥A) (fun t => c t.1.val t.2.val) L J).card ≤
      (rich A c L J 1 J).card := by
  apply card_le_card_of_injOn (fun t : ↥A × ↥A => (t.1.val,t.2.val))
  · intro t h
    obtain ⟨q,d,dv,b,mi⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨t.1.property,t.2.property,
      fun e => (mem_offDiag.mp q).2.2 (Subtype.ext e)⟩,d,by rw [one_mul];exact dv,b,mi⟩
  exact fun _ _ _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (Subtype.ext (congrArg Prod.snd e))

end GreenContent
end
