import Mathlib

/-!
# Green 69 and the integer gap rule

This file verifies the arithmetic of the notes Gap-law.pdf and
Flecnodes.pdf independently of any geometric inverse theorem.

The principal statements are GreenGap.gap_law and GreenGap.rational_law.
They assume the displayed finite data GreenGap.Profile. For any fixed
uniform error allowance K they give the result simultaneously for all
such profiles at all sufficiently large n. GreenGap.target_count checks
the lower estimate from the construction. The geometric interpretation,
structural estimates, existence of realizations and uniform torsion
bounds are in the written notes. There are no Lean hypotheses about
the distribution of group orders or the arithmetic of the slope.

GreenGap.Proportional.height and GreenGap.Proportional.near_half check
the two exclusions in the proof of the explicit denominator bound.
GreenGap.frequent_earlier is an unconditional one-sided Diophantine
approximation result with constraints on both residues. It certifies
that the count for the preceding integer can be large enough infinitely
often. Section 10 evaluates the distribution formula. The derivation
of the formula from residues and equidistribution is a written proof.
-/

/- ## 1. The residue test and the largest shift -/

noncomputable section
open Finset

namespace GreenGap

/-- Exactly the four rows of the order criterion, in one orientation. -/
def oneWay (m l : ℤ) : Prop :=
  (m % 9 = 0 ∧ l % 3 = 0) ∨
  (m % 10 = 0 ∧ (l % 10 = 0 ∨ l % 11 = 0)) ∨
  (m % 20 = 10 ∧ l % 13 = 0)

def allowed (m l : ℤ) : Prop := oneWay m l ∨ oneWay l m

instance (m l : ℤ) : Decidable (allowed m l) := by
  unfold allowed oneWay
  infer_instance

/-- Two progressions of period 110, with a shorter choice when they meet. -/
theorem exists_shift (M L : ℤ) :
    ∃ i : ℕ, i ≤ 108 ∧ allowed (M+i) (L-i) := by
  let c := (-11*M-10*L) % 110
  let d := (10*M+11*L) % 110
  have hc : (M+c) % 10 = 0 ∧ (L-c) % 11 = 0 := by unfold c; omega
  have hd : (L-d) % 10 = 0 ∧ (M+d) % 11 = 0 := by unfold d; omega
  have bc : 0 ≤ c ∧ c ≤ 109 := by unfold c; omega
  have bd : 0 ≤ d ∧ d ≤ 109 := by unfold d; omega
  by_cases a : c ≤ 108
  · refine ⟨c.toNat,by omega,Or.inl (Or.inr (Or.inl ?_))⟩
    rw [Int.toNat_of_nonneg bc.1]
    exact ⟨hc.1,Or.inr hc.2⟩
  by_cases b : d ≤ 108
  · refine ⟨d.toNat,by omega,Or.inr (Or.inr (Or.inl ?_))⟩
    rw [Int.toNat_of_nonneg bd.1]
    exact ⟨hd.1,Or.inr hd.2⟩
  refine ⟨9,by decide,Or.inl (Or.inr (Or.inl ⟨?_,Or.inl ?_⟩))⟩ <;> omega

def shift (M L : ℤ) : ℕ :=
  Nat.find (exists_shift M L)

lemma shift_le (M L : ℤ) : shift M L ≤ 108 :=
  (Nat.find_spec (exists_shift M L)).1

lemma shift_valid (M L : ℤ) : allowed (M+shift M L) (L-shift M L) :=
  (Nat.find_spec (exists_shift M L)).2

lemma shift_min {M L : ℤ} {i : ℕ} (h : allowed (M+i) (L-i)) : shift M L ≤ i := by
  by_cases hi : i ≤ 108
  · exact Nat.find_min' (exists_shift M L) ⟨hi,h⟩
  · exact (shift_le M L).trans (not_le.mp hi).le

lemma rule {M L m l : ℤ} (e : m+l=M+L) (a : allowed m l) (h : m < M+shift M L) :
    m < M := by
  by_contra! h'
  have := shift_min (M:=M) (L:=L) (i:=(m-M).toNat)
  have f : M + ((m-M).toNat : ℤ) = m := by omega
  have g : L - ((m-M).toNat : ℤ) = l := by omega
  rw [f,g] at this
  have := this a
  omega

lemma shift_sharp : shift 12 119 = 108 := by
  have ha : ∀ i : Fin 108, ¬allowed (12+i.val) (119-i.val) := by decide +kernel
  have := shift_le 12 119
  by_contra hn
  exact ha ⟨shift 12 119,by omega⟩ (shift_valid 12 119)

end GreenGap
end

/- ## 2. The target integer and exact endpoint -/

noncomputable section
open Finset

namespace GreenGap

/-- The parameter interval on which all 108 shifts are covered. -/
structure Near (x : ℝ) : Prop where
  left : 1/2 < x
  right : x ≤ 217/433

def addend (x : ℝ) := (3-18*(1-x))/(2*(2*x-1))
def density (x : ℝ) := x^2+(1-x)^2
def threshold (x : ℝ) (n : ℕ) := x*n+addend x
def base (x : ℝ) (n : ℕ) : ℤ := ⌈threshold x n⌉
def target (x : ℝ) (n : ℕ) : ℤ :=
  base x n + shift (base x n) ((n:ℤ)+9-base x n)

variable {x : ℝ} {n : ℕ}

lemma Near.pos (hx : Near x) : 0 < 2*x-1 := by linarith [hx.left]
lemma Near.one (hx : Near x) : x < 1 := by linarith [hx.right]
lemma Near.bounds (hx : Near x) : 0 < x ∧ 0 < 1-x ∧ 1-x ≤ x := by
  constructor
  · linarith [hx.left]
  · constructor <;> linarith [hx.left,hx.right]

lemma Near.identity (hx : Near x) :
    2*(2*x-1)*addend x = 3-18*(1-x) := by
  unfold addend
  exact mul_div_cancel₀ _ (by have := hx.pos; positivity)

lemma Near.bound (hx : Near x) : addend x ≤ -2589/2 := by
  have ht := hx.pos
  rw [addend,div_le_iff₀ (by positivity)]
  linarith [hx.right]

lemma target_ok (x : ℝ) (n : ℕ) :
    allowed (target x n) ((n:ℤ)+9-target x n) := by
  unfold target
  rw [← sub_sub]
  exact shift_valid _ _

lemma target_bounds (x : ℝ) (n : ℕ) :
    threshold x n ≤ (target x n : ℝ) ∧ (target x n : ℝ) < threshold x n + 109 := by
  have s := shift_le (base x n) ((n:ℤ)+9-base x n)
  have f : (shift (base x n) ((n:ℤ)+9-base x n) : ℝ) ≤ 108 := by exact_mod_cast s
  unfold target
  push_cast
  have a : threshold x n ≤ (base x n : ℝ) := Int.le_ceil _
  have b : (base x n : ℝ) < threshold x n + 1 := Int.ceil_lt_add_one _
  constructor
  · exact a.trans (le_add_of_nonneg_right (by positivity))
  · linarith

lemma before_target {m : ℤ} (hm : m < target x n) :
    (m:ℝ)-x*n < addend x + 108 := by
  have a : (m:ℝ)+1 ≤ (target x n : ℝ) := by
    exact_mod_cast (show m+1 ≤ target x n by omega)
  have b := (target_bounds x n).2
  unfold threshold at b
  linarith

lemma count_expansion (hx : Near x) (m t : ℝ) :
    m^2+(t+9-m)^2-3*t-99 - density x*t^2 =
    2*(2*x-1)*(m-x*t-addend x)*t+(m-x*t)^2+(9-(m-x*t))^2-99 := by
  unfold density
  linear_combination t * hx.identity

/-- The uniform lower bound on the rich-pair count of a realized pair
of orders at the target suffices for the required density. -/
theorem target_count (hx : Near x) (n : ℕ) :
    density x*(n:ℝ)^2 ≤ (target x n : ℝ)^2+((n:ℝ)+9-target x n)^2-3*n-99 := by
  rw [← sub_nonneg,count_expansion hx]
  obtain ⟨hl,hu⟩ := target_bounds x n
  unfold threshold at hl hu
  have e : (target x n : ℝ)-x*n-addend x ≥ 0 := by linarith
  have f : (target x n : ℝ)-x*n ≤ -1000 := by linarith [hx.bound]
  have z : 0 ≤ 2*(2*x-1)*((target x n : ℝ)-x*n-addend x)*n := by
    have := hx.pos
    positivity
  nlinarith [sq_nonneg (9-((target x n : ℝ)-x*n))]

def margin (x : ℝ) : ℝ := if x=217/433 then 1/200000 else 217-433*x

lemma Near.margin_pos (hx : Near x) : 0 < margin x := by
  unfold margin
  split
  · norm_num
  · have := hx.right
    grind

/-- At the rational endpoint the spacing of the integer lattice supplies
the positive margin, even though H is exactly 108. -/
lemma Near.slack (hx : Near x) {m : ℤ} (hm : m < target x n) :
    margin x ≤ 1-x - 2*(2*x-1)*((m:ℝ)-x*n-addend x) := by
  have h := before_target hm
  unfold margin
  split
  · rename_i he
    subst x
    norm_num [addend] at h ⊢
    have g : (866:ℝ)*m - 434*n < -(2373*433:ℝ) := by linarith
    have k : 866*m - 434*(n:ℤ) < -(2373*433:ℤ) := by exact_mod_cast g
    have z : 866*m - 434*(n:ℤ) ≤ -(2373*433:ℤ)-1 := by omega
    have w : (866:ℝ)*m - 434*n ≤ -(2373*433:ℝ)-1 := by exact_mod_cast z
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h hx.pos]

end GreenGap
end

/- ## 3. A finite set of rational directions -/

noncomputable section
open Finset

namespace GreenGap

open Filter

lemma growth (K b : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, K < b*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (K/b)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_comm,← div_lt_iff₀ hb]
  exact hN.trans_le (by exact_mod_cast hn)

/-- For fixed x and bounded positive discrepancy from x, the common
factor g of the orders must be small. Exact proportionality is excluded
by the strict sign, so no Diophantine hypothesis on x is needed. -/
theorem small_factor (x K ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p q g : ℕ,
    (p:ℝ)*g ≤ 2*n → (q:ℝ)*g ≤ 2*n →
    0 < (x*q-(1-x)*p)*g → (x*q-(1-x)*p)*g ≤ K → (g:ℝ) < ε*n := by
  obtain ⟨B,hB⟩ := exists_nat_gt (2/ε)
  have f : ∀ᶠ n : ℕ in atTop, ∀ p ∈ range B, ∀ q ∈ range B,
      0 < x*q-(1-x)*p → K < (x*q-(1-x)*p)*(ε*n) := by
    refine (range B).eventually_all.mpr ?_
    intro p _
    refine (range B).eventually_all.mpr ?_
    intro q _
    by_cases h : 0 < x*q-(1-x)*p
    · filter_upwards [growth K ((x*q-(1-x)*p)*ε) (by positivity)] with n hn
      intro _
      rwa [← mul_assoc]
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [f,eventually_gt_atTop 0] with n hn hz p q g hp hq ha hb
  by_contra! h
  have n0 : (0:ℝ) < n := by exact_mod_cast hz
  have g0 : (0:ℝ) < g := (mul_pos he n0).trans_le h
  have bd (r : ℕ) (u : (r:ℝ)*g ≤ 2*n) : r ∈ range B := by
    rw [mem_range]
    have w : (r:ℝ) ≤ 2/ε := by
      rw [le_div_iff₀ he]
      apply le_of_mul_le_mul_right _ n0
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)).trans u
    exact_mod_cast w.trans_lt hB
  have hy : 0 < x*q-(1-x)*p := pos_of_mul_pos_left ha g0.le
  exact (hn p (bd p hp) q (bd q hq) hy).not_ge
    ((mul_le_mul_of_nonneg_left h hy.le).trans hb)

end GreenGap
end

/- ## 4. The count of triples and the cost of missing marks -/

noncomputable section
open Finset

namespace GreenGap

/-- Upper bound for the count internal to either of the two retained parts,
up to an additive error. The h and j terms charge the missing marks. -/
def internalBound (m l h j : ℤ) : ℝ :=
  (m:ℝ)^2+(l:ℝ)^2-(3+(h:ℝ))*m-(3+(j:ℝ))*l

/-- Finite hypotheses for the arithmetic part of the gap law.

m,l are the retained sizes; p*g,q*g the complete orders. The common
factor g can be the gcd. There are h,j holes, r outsiders and s shared
marks. The measured maximum on a cubic is v. A single uniform K
bounds the errors. The last assumption combines the order criterion
and the bounded mixed-triple count when the cosets are complete.
These geometric inputs are hypotheses throughout this file. -/
structure Profile (x K : ℝ) (n : ℕ) (v : ℤ) where
  m : ℤ
  l : ℤ
  h : ℤ
  j : ℤ
  s : ℤ
  r : ℤ
  p : ℕ
  q : ℕ
  g : ℕ
  first : (m:ℝ)+h = (p:ℝ)*g
  second : (l:ℝ)+j = (q:ℝ)*g
  total : m+l+r=(n:ℤ)+s
  largest : m ≤ v
  h0 : 0 ≤ h
  j0 : 0 ≤ j
  s0 : 0 ≤ s
  s9 : s ≤ 9
  r0 : 0 ≤ r
  close : |(m:ℝ)-x*n|+h+j+r ≤ K
  rich : density x*(n:ℝ)^2 ≤ internalBound m l h j+1200*g+K
  full : s=9 → r=0 → h=0 → j=0 →
    v=m ∧ allowed m l ∧ density x*(n:ℝ)^2 ≤ internalBound m l h j+K

def remainderBound (K : ℝ) := 4*(K+9)^2+K

lemma square_error {K z u : ℝ}
    (a : -(K+9) ≤ z) (b : z ≤ K+9) (c : 0 ≤ u) (d : u ≤ K) :
    z^2-(3+u)*z ≤ 2*(K+9)^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 3+u by linarith),
    mul_nonneg (show 0 ≤ K+9 by linarith) (show 0 ≤ K+9-(3+u) by linarith)]

variable {x K : ℝ} {n : ℕ} {v : ℤ}

namespace Profile
variable (P : Profile x K n v)

def change := (P.m:ℝ)-x*n

def cost := 2*(1-x)*(9-(P.s:ℝ)+P.r)+x*P.h+(1-x)*P.j

def lost := P.cost-2*(2*x-1)*(P.change-addend x)

lemma facts : 0 ≤ (P.h:ℝ) ∧ 0 ≤ (P.j:ℝ) ∧ 0 ≤ (P.s:ℝ) ∧
    (P.s:ℝ) ≤ 9 ∧ 0 ≤ (P.r:ℝ) ∧ K ≥ 0 := by
  have hh : 0 ≤ (P.h:ℝ) := by exact_mod_cast P.h0
  have hj : 0 ≤ (P.j:ℝ) := by exact_mod_cast P.j0
  have hs : 0 ≤ (P.s:ℝ) := by exact_mod_cast P.s0
  have ht : (P.s:ℝ) ≤ 9 := by exact_mod_cast P.s9
  have hr : 0 ≤ (P.r:ℝ) := by exact_mod_cast P.r0
  exact ⟨hh,hj,hs,ht,hr,by linarith [P.close,abs_nonneg ((P.m:ℝ)-x*n)]⟩

lemma close' : |P.change|+P.h+P.j+P.r ≤ K := P.close

lemma second_change : (P.l:ℝ)-(1-x)*n = P.s-P.r-P.change := by
  have e : (P.m:ℝ)+P.l+P.r=n+P.s := by exact_mod_cast P.total
  unfold change
  linear_combination e

lemma correction :
    P.change^2+((P.l:ℝ)-(1-x)*n)^2-(3+(P.h:ℝ))*P.change-
      (3+(P.j:ℝ))*((P.l:ℝ)-(1-x)*n)+K ≤ remainderBound K := by
  obtain ⟨hh,hj,hs,ht,hr,_⟩ := P.facts
  rw [P.second_change]
  have h := P.close'
  have p := le_abs_self P.change
  have q := neg_le_abs P.change
  have f := square_error (K:=K) (z:=P.change) (u:=P.h) (by linarith)
    (by linarith) hh (by linarith)
  have f' := square_error (K:=K) (z:=(P.s:ℝ)-P.r-P.change) (u:=P.j)
    (by linarith) (by linarith) hj (by linarith)
  unfold remainderBound
  linarith

lemma expansion (hx : Near x) : internalBound P.m P.l P.h P.j - density x*(n:ℝ)^2 =
    -(P.lost*n) + (P.change^2+((P.l:ℝ)-(1-x)*n)^2-(3+(P.h:ℝ))*P.change-
      (3+(P.j:ℝ))*((P.l:ℝ)-(1-x)*n)) := by
  have e : (P.m:ℝ)+P.l+P.r=n+P.s := by exact_mod_cast P.total
  unfold internalBound density lost cost change
  linear_combination 2*(1-x)*n*e + n*hx.identity

lemma basic (hx : Near x) : P.lost*n ≤ 1200*P.g+remainderBound K := by
  linarith only [P.rich,P.correction,P.expansion hx]

lemma ordinary (hx : Near x) (small : 1200*(P.g:ℝ)+remainderBound K < margin x*n)
    (hn : (0:ℝ) < n) (hv : v < target x n) :
    P.s=9 ∧ P.r=0 ∧ P.h=0 ∧ P.j=0 := by
  have t := lt_of_le_of_lt (P.basic hx) small
  have u := lt_of_mul_lt_mul_right t hn.le
  have z := hx.slack (P.largest.trans_lt hv)
  unfold lost change at u
  have f : P.cost < 1-x := by linarith
  obtain ⟨hh,hj,hs,ht,hr,_⟩ := P.facts
  have ne : (1-x)*(2*(9-P.s+P.r)+P.h+P.j) < 1-x := by
    unfold cost at f
    nlinarith only [f,mul_le_mul_of_nonneg_right hx.bounds.2.2 hh]
  have k := lt_of_mul_lt_mul_left (show (1-x)*(2*(9-P.s+P.r)+P.h+P.j) <
    (1-x)*1 by simpa using ne) hx.bounds.2.1.le
  have m : 2*(9-P.s+P.r)+P.h+P.j < 1 := by exact_mod_cast k
  have := P.s9
  have := P.r0
  have := P.h0
  have := P.j0
  omega

end Profile

end GreenGap
end

/- ## 5. Excluding exact proportionality before the target -/

noncomputable section
open Finset

namespace GreenGap

open Filter
variable {x K : ℝ} {n : ℕ} {v : ℤ}

namespace Profile
variable (P : Profile x K n v)

lemma first_dev : (P.p:ℝ)*P.g-x*n=P.change+P.h := by
  unfold change
  linear_combination -P.first

lemma second_dev : (P.q:ℝ)*P.g-(1-x)*n=(P.s:ℝ)-P.r-P.change+P.j := by
  linear_combination P.second_change - P.second

lemma both_dev :
    -K ≤ (P.p:ℝ)*P.g-x*n ∧ (P.p:ℝ)*P.g-x*n ≤ K ∧
    -K ≤ (P.q:ℝ)*P.g-(1-x)*n ∧ (P.q:ℝ)*P.g-(1-x)*n ≤ K+9 := by
  rw [P.first_dev,P.second_dev]
  obtain ⟨hh,hj,hs,ht,hr,_⟩ := P.facts
  have h := P.close'
  have p := le_abs_self P.change
  have q := neg_le_abs P.change
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma discrepancy :
    (x*P.q-(1-x)*P.p)*P.g =
      x*(P.s-P.r+P.j)-P.change-(1-x)*P.h := by
  linear_combination x*P.second_dev - (1-x)*P.first_dev

lemma discrepancy_le (hx : Near x) : (x*P.q-(1-x)*P.p)*P.g ≤ K+9 := by
  obtain ⟨hh,hj,hs,ht,hr,_⟩ := P.facts
  rw [P.discrepancy]
  have z : x*(P.s-P.r+P.j) ≤ 9+(P.j:ℝ) := by
    calc
      _ ≤ x*(9+(P.j:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hx.bounds.1.le
      _ ≤ 9+(P.j:ℝ) := mul_le_of_le_one_left (by linarith) hx.one.le
  linarith [P.close',neg_le_abs P.change,mul_nonneg hx.bounds.2.1.le hh]

lemma common_small (hx : Near x) (large : 2*K+9 < (2*x-1)*n) :
    1200*(P.g:ℝ) < 6*n := by
  obtain ⟨a,b,c,d⟩ := P.both_dev
  have f : (P.q:ℝ)*P.g < P.p*P.g := by linarith
  have g : P.q*P.g < P.p*P.g := by exact_mod_cast f
  have h : P.g ≤ P.p*P.g - P.q*P.g :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _))
  have k : (P.g:ℝ) ≤ P.p*P.g-P.q*P.g := by
    simpa [Nat.cast_sub g.le] using (Nat.cast_le (α:=ℝ)).mpr h
  have u := mul_le_mul_of_nonneg_right hx.right (Nat.cast_nonneg (α:=ℝ) n)
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma cost_small (hx : Near x) (large : 2*K+9 < (2*x-1)*n)
    (bound : remainderBound K < n) (hv : v < target x n) : P.cost < 8 := by
  have hn : (0:ℝ) < n := by
    have := P.facts.2.2.2.2.2
    unfold remainderBound at bound
    nlinarith
  have z : P.lost < 7 :=
    lt_of_mul_lt_mul_right (by linarith only [P.basic hx,P.common_small hx large,bound]) hn.le
  have f := hx.slack (P.largest.trans_lt hv)
  unfold lost change at z
  linarith [hx.margin_pos,hx.left]

lemma discrepancy_pos (hx : Near x) (large : 2*K+9 < (2*x-1)*n)
    (bound : remainderBound K < n) (hv : v < target x n) :
    0 < (x*P.q-(1-x)*P.p)*P.g := by
  have z := P.cost_small hx large bound hv
  obtain ⟨hh,hj,hs,ht,hr,hk⟩ := P.facts
  have xl := hx.bounds.1.le
  have yl := hx.bounds.2.1.le
  have w : x*P.r+(1-x)*P.h ≤ P.cost := by
    unfold cost
    nlinarith only [mul_nonneg yl (show 0 ≤ 9-(P.s:ℝ) by linarith),
      mul_nonneg yl hj,mul_nonneg (show 0 ≤ 2-3*x by linarith [hx.right]) hr,
      mul_nonneg (show 0 ≤ 2*x-1 from hx.pos.le) hh]
  rw [P.discrepancy]
  unfold change
  linarith [before_target (P.largest.trans_lt hv),hx.bound,mul_nonneg xl hs,mul_nonneg xl hj]

end Profile

end GreenGap
end

/- ## 6. The rule and the only possible exception -/

noncomputable section
open Finset

namespace GreenGap

open Filter
variable {x K : ℝ} {n : ℕ} {v : ℤ}

/-- Below the target the cost inequality forces every mark and order.
This is uniform in all profiles with a given bound K. -/
theorem full_below (hx : Near x) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : ℤ) (P : Profile x K n v), v < target x n →
      P.s=9 ∧ P.r=0 ∧ P.h=0 ∧ P.j=0 := by
  have he := hx.margin_pos
  filter_upwards [growth (2*K+9) _ hx.pos,growth (remainderBound K) 1 one_pos,
    growth (remainderBound K) (margin x/2) (by positivity),
    small_factor x (K+9) (margin x/2400) (by positivity),
    growth (K+9) 1 one_pos,eventually_gt_atTop 0] with n hl hb hm hw hk hn v P hv
  rw [one_mul] at hb hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨a,b,c,d⟩ := P.both_dev
  have hp : (P.p:ℝ)*P.g ≤ 2*n := by
    linarith [mul_lt_mul_of_pos_right hx.one hn']
  have hq : (P.q:ℝ)*P.g ≤ 2*n := by
    linarith [mul_pos hx.bounds.1 hn']
  have hg := hw P.p P.q P.g hp hq (P.discrepancy_pos hx hl hb hv) (P.discrepancy_le hx)
  exact P.ordinary hx (by linarith only [hm,hg]) hn' hv

lemma Profile.close_below (P : Profile x K n v) (hx : Near x)
    (hs : P.s=9) (hr : P.r=0) (hh : P.h=0) (hj : P.j=0) :
    2*(2*x-1)*(threshold x n-v)*n ≤ remainderBound K := by
  obtain ⟨ve,_,upper⟩ := P.full hs hr hh hj
  have f : P.lost*n ≤ remainderBound K := by
    linarith only [P.expansion hx, P.correction, upper]
  have z : P.cost=0 := by simp [Profile.cost,hs,hr,hh,hj]
  unfold Profile.lost at f
  rw [z] at f
  rw [ve]
  unfold Profile.change at f
  unfold threshold
  linarith only [f]

/-- At every sufficiently large size, any attainable maximum no larger
than the list target must be that target or its specified exception. -/
theorem gap_law (hx : Near x) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℤ, Nonempty (Profile x K n v) → v ≤ target x n →
      v = target x n ∨ (v = base x n-1 ∧ allowed v ((n:ℤ)+9-v) ∧
        0 < threshold x n-v ∧ 2*(2*x-1)*(threshold x n-v)*n ≤ remainderBound K) := by
  filter_upwards [full_below hx K,growth (remainderBound K) (2*(2*x-1))
    (mul_pos two_pos hx.pos),eventually_gt_atTop 0] with n full hb hn v prof h
  rcases h.eq_or_lt with h|h
  · exact Or.inl h
  obtain ⟨P⟩ := prof
  obtain ⟨hs,hr,hh,hj⟩ := full v P h
  obtain ⟨ve,ad,_⟩ := P.full hs hr hh hj
  have l : P.l=(n:ℤ)+9-v := by have := P.total; omega
  rw [← ve,l] at ad
  have low : v < base x n := by
    exact rule (L:=(n:ℤ)+9-base x n) (by omega) ad h
  have a : (v:ℝ) < threshold x n := Int.lt_ceil.mp low
  have b := P.close_below hx hs hr hh hj
  have w : threshold x n < (v:ℝ)+1 := by
    have e : 0 < (n:ℝ) := by exact_mod_cast hn
    by_contra! h'
    have h1 : (1:ℝ) ≤ threshold x n-v := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos two_pos hx.pos).le
    linarith only [b,hb,mul_le_mul_of_nonneg_right h2 e.le]
  have c : base x n ≤ v+1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact w.le
  exact Or.inr ⟨by omega,ad,sub_pos.mpr a,b⟩

/-- Rational thresholds have a uniform lattice spacing. -/
lemma lattice_step {t a b : ℤ} (ht : 0 < t) (ha : (t:ℝ)*x=a)
    (hb : (t:ℝ)*addend x=b) (h : 0 < threshold x n - v) :
    1 ≤ (t:ℝ)*(threshold x n-v) := by
  have e : (t:ℝ)*(threshold x n-v) = ((a*n+b-t*v : ℤ):ℝ) := by
    unfold threshold
    push_cast
    linear_combination n*ha+hb
  have pos := mul_pos (show (0:ℝ)<t by exact_mod_cast ht) h
  rw [e] at pos ⊢
  have k : (0:ℤ) < a*n+b-t*v := by exact_mod_cast pos
  exact_mod_cast (show (1:ℤ) ≤ a*n+b-t*v by omega)

theorem lattice_law (hx : Near x) (K : ℝ) {t a b : ℤ}
    (ht : 0 < t) (ha : (t:ℝ)*x=a) (hb : (t:ℝ)*addend x=b) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℤ, Nonempty (Profile x K n v) → v ≤ target x n →
      v = target x n := by
  filter_upwards [gap_law hx K,growth (t*remainderBound K) (2*(2*x-1))
    (mul_pos two_pos hx.pos)] with n law hk v hp hu
  rcases law v hp hu with h|⟨_,_,h,f⟩
  · exact h
  have e := lattice_step ht ha hb h
  have big := mul_le_mul_of_nonneg_left e
    (mul_nonneg (mul_pos two_pos hx.pos).le (Nat.cast_nonneg (α:=ℝ) n))
  have small := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ t by exact_mod_cast ht.le)
  linarith only [hk,big,small]

/-- The arithmetic rule is exact at rational fractions in this interval. -/
theorem rational_law (hx : Near x) (K : ℝ) (p t : ℤ) (ht : 0 < t)
    (eq : (t:ℝ)*x=p) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℤ, Nonempty (Profile x K n v) → v ≤ target x n →
      v = target x n := by
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hw : (0:ℝ) < 4*p-2*t := by
    linarith only [mul_pos ht' hx.pos,eq]
  have hi : (0:ℤ)<4*p-2*t := by exact_mod_cast hw
  refine lattice_law hx K (a:=(4*p-2*t)*p) (b:=t*(18*p-15*t)) (mul_pos ht hi) ?_ ?_
  · push_cast
    linear_combination (4*p-2*t)*eq
  · push_cast
    linear_combination (t:ℝ)^2*hx.identity-(4*addend x-18)*t*eq

end GreenGap
end

/- ## 7. Rational exclusions at the explicit coefficient 1200 -/

noncomputable section
open Finset

namespace GreenGap

/-- The arithmetic of exact proportionality, with x=p/(p+q), p>q.
The limit inequality is (9) in the note on mixed triples, after
writing 2(p-q)D as 3(p-q)-12q. -/
structure Proportional (p q x d : ℝ) (s r h j : ℤ) : Prop where
  qpos : 0 < q
  diff : 1 ≤ p-q
  frac : (p+q)*x=p
  s0 : 0 ≤ s
  s9 : s ≤ 9
  r0 : 0 ≤ r
  h0 : 0 ≤ h
  j0 : 0 ≤ j
  val : d=x*((s:ℝ)-r+j)-(1-x)*h
  limit : 2*q*(9-(s:ℝ)+r)+p*h+q*j+3*(p-q)-12*q-2*(p-q)*d ≤ 1200

namespace Proportional

variable {p q x d : ℝ} {s r h j : ℤ} (P : Proportional p q x d s r h j)

include P

lemma interval : 1/2 < x ∧ x < 1 := by
  have hp : 0 < p+q := by linarith [P.diff,P.qpos]
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith [P.frac,P.diff]
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith [P.frac,P.qpos]

lemma bounds :
    0 < x ∧ 0 < p ∧ 0 < p-q ∧ 0 ≤ 9-(s:ℝ)+r ∧ 0 ≤ (h:ℝ) ∧ 0 ≤ (j:ℝ) := by
  obtain ⟨hl,hu⟩ := P.interval
  refine ⟨by linarith, by linarith [P.diff,P.qpos],by linarith [P.diff],?_,?_,?_⟩
  · have := P.s9
    have := P.r0
    exact_mod_cast (show 0 ≤ 9-s+r by omega)
  · exact_mod_cast P.h0
  · exact_mod_cast P.j0

/-- If the complete orders are proportional and the discrepancy is at
most D, the denominator of the reduced fraction is at most 1200. -/
theorem height (hd : 2*(p-q)*d ≤ 3*(p-q)-12*q) : p+q ≤ 1200 := by
  by_contra! big
  obtain ⟨xp,hp,gp,sm,hm,jm⟩ := P.bounds
  obtain ⟨xl,xu⟩ := P.interval
  have qq := P.qpos
  have fee := P.limit
  have f : 2*q*(9-(s:ℝ)+r)+p*h+q*j ≤ 1200 := by linarith
  have z : d < 3*x/2 := by
    apply lt_of_mul_lt_mul_left _ gp.le
    nlinarith only [P.frac,hd,mul_pos qq (sub_pos.mpr xu),qq]
  have v := P.val
  have sj := P.s9
  have hs := P.h0
  have hj := P.j0
  have hr := P.r0
  have hj' := mul_nonneg qq.le jm
  have hq' := mul_nonneg (mul_pos two_pos qq).le sm
  by_cases a : h=0
  · rw [a] at v
    push_cast at v
    have b : s-r+j ≤ 1 := by
      by_contra! c
      have u : (2:ℝ) ≤ (s:ℝ)-r+j := by exact_mod_cast (show 2 ≤ s-r+j by omega)
      linarith [mul_le_mul_of_nonneg_left u xp.le]
    have w : d ≤ x := by
      have u : (s:ℝ)-r+j ≤ 1 := by exact_mod_cast b
      linarith [mul_le_mul_of_nonneg_left u xp.le]
    have b8 : (8:ℝ) ≤ 9-(s:ℝ)+r := by exact_mod_cast (show 8 ≤ 9-s+r by omega)
    nlinarith only [fee,mul_le_mul_of_nonneg_left b8 qq.le,mul_nonneg hp.le hm,hj',
      mul_lt_mul_of_pos_left (w.trans_lt xu) gp,big,qq]
  · have ha : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    have h1 : h = 1 := by
      by_contra c
      have u : (2:ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
      linarith [mul_le_mul_of_nonneg_left u hp.le]
    have abs : 2*(9-s+r)+j=0 := by
      by_contra c
      have u : (1:ℝ) ≤ 2*(9-(s:ℝ)+r)+j := by exact_mod_cast
        (show 1 ≤ 2*(9-s+r)+j by omega)
      linarith [mul_le_mul_of_nonneg_left u qq.le,mul_le_mul_of_nonneg_left ha hp.le]
    rw [h1,show s=9 by omega,show r=0 by omega,show j=0 by omega] at v
    push_cast at v
    linarith

/-- The stronger exclusion up to D+H when H is at least five. -/
theorem near_half (hq : 10*(p-q) ≤ q) :
    3*(p-q)-11*q < 2*(p-q)*d := by
  by_contra! hd
  obtain ⟨xp,hp,gp,_,hm,jm⟩ := P.bounds
  obtain ⟨xl,xu⟩ := P.interval
  have qq := P.qpos
  have q10 : 10 ≤ q := by linarith [P.diff]
  have r0 : 0 ≤ (r:ℝ) := by exact_mod_cast P.r0
  have s0 : 0 ≤ (s:ℝ) := by exact_mod_cast P.s0
  have s9 : (s:ℝ) ≤ 9 := by exact_mod_cast P.s9
  have dd : d ≤ -107/2 := by
    apply le_of_mul_le_mul_left _ gp
    linarith
  have a : (2*q+3)*x ≤ 2*q := by
    have b : x ≤ 3/5 := by
      apply le_of_mul_le_mul_left _ (add_pos hp qq)
      linarith [P.frac]
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*q+3 by linarith)]
  have b : (2*q+3)*(1-x) ≤ p := by
    nlinarith only [P.frac,P.diff,xl,mul_nonneg
      (sub_nonneg.mpr P.diff) (sub_nonneg.mpr xu.le)]
  have e : 107/2 ≤ x*r+(1-x)*h := by
    linarith [P.val,mul_nonneg xp.le s0,mul_nonneg xp.le jm]
  have f : 2*q*r+p*h ≤ 1200+q := by
    linarith [P.limit,mul_nonneg qq.le (sub_nonneg.mpr s9),mul_nonneg qq.le jm]
  have z := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*q+3 by linarith)
  linarith only [z,f,q10,mul_le_mul_of_nonneg_right a r0,mul_le_mul_of_nonneg_right b hm]

end Proportional

end GreenGap
end

/- ## 8. One-sided approximation with specified residues -/

noncomputable section
open Finset

namespace GreenGap

open Filter

lemma unbounded_den {x : ℝ} (irr : Irrational x) (xp : 0 < x) (xu : x < 1)
    (N : ℕ) : ∃ t : ℚ, N < t.den ∧ |x-t| < 1/(t.den:ℝ)^2 := by
  by_contra! h
  have large := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irr
  let I := Set.Icc (-(2*(N:ℤ))) (2*(N:ℤ))
  let J := Set.Icc 1 N
  have small : (I ×ˢ J).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply large
  refine (small.image (fun z : ℤ × ℕ => (z.1:ℚ)/z.2)).subset ?_
  intro t ht
  change |x-(t:ℝ)| < 1/(t.den:ℝ)^2 at ht
  have dn : t.den ≤ N := le_of_not_gt fun he => (h t he).not_gt ht
  have dt : (1:ℝ) ≤ t.den := by exact_mod_cast t.den_pos
  have dp : (0:ℝ) < t.den := by linarith
  have du : (t.den:ℝ) ≤ N := by exact_mod_cast dn
  have e : |x-(t:ℝ)| < 1 := by
    refine ht.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp e
  rw [Rat.cast_def] at hl hu
  have a : -(2:ℝ)*N ≤ t.num := by
    have := (lt_div_iff₀ dp).mp (show -(2:ℝ)<t.num/t.den by linarith)
    linarith
  have b : (t.num:ℝ) ≤ 2*N := by
    have := (div_lt_iff₀ dp).mp (show (t.num:ℝ)/t.den<2 by linarith)
    linarith
  refine ⟨(t.num,t.den),⟨?_,⟨t.den_pos,dn⟩⟩,Rat.num_div_den t⟩
  change -(2*(N:ℤ)) ≤ t.num ∧ t.num ≤ 2*(N:ℤ)
  rw [← neg_mul]
  exact_mod_cast And.intro a b

lemma residue_lift {a : ℤ} {q : ℕ} (ht : 0 < q) (cop : IsCoprime a (q:ℤ))
    (z : ℤ) : ∃ i : ℕ, i < q ∧ ∃ k : ℤ, (i:ℤ)*a-k*q=z := by
  obtain ⟨u,v,e⟩ := cop
  have pos : 0 < (q:ℤ) := by exact_mod_cast ht
  have hn := Int.emod_nonneg (z*u) pos.ne'
  have hu := Int.emod_lt_of_pos (z*u) pos
  refine ⟨((z*u) % q).toNat,by omega,-z*v-((z*u)/q)*a,?_⟩
  rw [Int.toNat_of_nonneg hn]
  linear_combination z*e+a*(Int.emod_add_mul_ediv (z*u) q)

lemma translated_grid (x β : ℝ) (t : ℚ) (good : |x-t| < 1/(t.den:ℝ)^2) :
    ∃ i : ℕ, i < t.den ∧ ∃ k : ℤ,
      0 < (t.den:ℝ)*(β+i*x-k) ∧ (t.den:ℝ)*(β+i*x-k) < 3 := by
  have dp : (0:ℝ)<t.den := by exact_mod_cast t.den_pos
  have cop : IsCoprime t.num (t.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using t.reduced)
  obtain ⟨i,hi,k,h⟩ := residue_lift t.den_pos cop (1-⌊(t.den:ℝ)*β⌋)
  have he : (i:ℝ)*t.num-k*t.den=1-⌊(t.den:ℝ)*β⌋ := by exact_mod_cast h
  have e : (t.den:ℝ)*t=t.num := by
    rw [Rat.cast_def,mul_div_cancel₀ _ dp.ne']
  have ap : |x-t| * (t.den:ℝ)^2 < 1 := (lt_div_iff₀ (by positivity)).mp good
  have ic : (i:ℝ) ≤ t.den := by exact_mod_cast hi.le
  have w : |(t.den:ℝ)*i*(x-t)| < 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t.den:ℝ)*i)]
    calc
      _ ≤ |x-t| * (t.den:ℝ)^2 := by
        simpa [sq,mul_comm,mul_left_comm,mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ic dp.le) (abs_nonneg (x-t))
      _ < 1 := ap
  obtain ⟨wl,wu⟩ := abs_lt.mp w
  have e' : (t.den:ℝ)*i*t = i*t.num := by linear_combination i*e
  refine ⟨i,hi,k,?_,?_⟩
  · linarith only [Int.floor_le ((t.den:ℝ)*β),he,e',wl]
  · linarith only [Int.lt_floor_add_one ((t.den:ℝ)*β),he,e',wu]

end GreenGap
end

/- ## 9. Infinitely many sizes admitting the preceding integer -/

noncomputable section
open Finset

namespace GreenGap

open Filter
variable {x : ℝ} {n : ℕ} {m : ℤ}

lemma one_sided (x D : ℝ) (irr : Irrational x) (xp : 0 < x) (xu : x < 1) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, m%10=0 ∧ ((n:ℤ)+9-m)%10=0 ∧
      0 < x*n+D-m ∧ (x*n+D-m)*n < 600 := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨t,ht,good⟩ := unbounded_den irr xp xu N
  obtain ⟨i,hi,k,a,b⟩ := translated_grid x ((x+D)/10+t.den*x) t good
  let n := 10*(t.den+i)+1
  let m := 10*k
  have dn : n < 20*t.den := by unfold n; omega
  have en : (n:ℝ) < 20*t.den := by exact_mod_cast dn
  have dp : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  have e : x*n+D-m = 10*(((x+D)/10+t.den*x)+i*x-k) := by
    unfold n m
    push_cast
    ring
  have pos : 0 < x*n+D-m := by
    rw [e]
    exact mul_pos (by norm_num) (pos_of_mul_pos_right a dp.le)
  refine ⟨n,by unfold n; omega,m,by unfold m; omega,by unfold n m; omega,pos,?_⟩
  apply lt_trans (mul_lt_mul_of_pos_left en pos)
  rw [e]
  linarith only [b]

lemma earlier_count (xl : 1/2 < x) (xu : x ≤ 3/5) (lo : 0 < threshold x n-m)
    (hi : (threshold x n-m)*n < 600) :
    density x*(n:ℝ)^2 ≤ (m:ℝ)^2+((n:ℝ)+9-m)^2-3*n-99 := by
  have xp : 0 < 2*x-1 := by linarith
  have hiD : 2*(2*x-1)*addend x = 3-18*(1-x) := by
    unfold addend
    exact mul_div_cancel₀ _ (by positivity)
  have bd : addend x ≤ -21/2 := by
    apply le_of_mul_le_mul_left _ (mul_pos two_pos xp)
    linarith
  have z : (m:ℝ)-x*n ≤ -21/2 := by unfold threshold at lo; linarith
  have w : 2*(2*x-1)*((threshold x n-m)*n) < 240 := by
    have nonneg := mul_nonneg lo.le (Nat.cast_nonneg (α:=ℝ) n)
    have h := mul_le_mul_of_nonneg_right (show 2*(2*x-1) ≤ 2/5 by linarith) nonneg
    linarith
  have c : (m:ℝ)^2+((n:ℝ)+9-m)^2-3*n-99 - density x*(n:ℝ)^2 =
      -2*(2*x-1)*((threshold x n-m)*n)+((m:ℝ)-x*n)^2+(9-((m:ℝ)-x*n))^2-99 := by
    unfold threshold density
    linear_combination n*hiD
  rw [← sub_nonneg,c]
  nlinarith only [z,w,sq_nonneg ((m:ℝ)-x*n+21/2)]

/-- Infinitely often a pair of multiples of ten one step below the
base integer already clears the density, even at a cost of 99.
Realization by the two reflected cubics is the geometric input. -/
theorem frequent_earlier (xl : 1/2 < x) (xu : x ≤ 3/5) (irr : Irrational x) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, m=base x n-1 ∧ m%10=0 ∧ ((n:ℤ)+9-m)%10=0 ∧
      density x*(n:ℝ)^2 ≤ (m:ℝ)^2+((n:ℝ)+9-m)^2-3*n-99 := by
  apply frequently_atTop.mpr
  intro N
  have f := one_sided x (addend x) irr (by linarith) (by linarith)
  obtain ⟨n,hn,m,hm,hl,a,b⟩ := frequently_atTop.mp f (max 600 N)
  have z : (600:ℝ) ≤ n := by exact_mod_cast (show 600 ≤ n by omega)
  change 0 < threshold x n-m at a
  change (threshold x n-m)*n < 600 at b
  have low : m < base x n := Int.lt_ceil.mpr (by linarith)
  have hi : base x n ≤ m+1 := by
    apply Int.ceil_le.mpr
    push_cast
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right
      (show 1 ≤ threshold x n-m by linarith) (Nat.cast_nonneg (α:=ℝ) n)]
  exact ⟨n,by omega,m,by omega,hm,hl,earlier_count xl xu a b⟩

end GreenGap
end

/- ## 10. Evaluating the closed expression for the residue probabilities -/

noncomputable section
open Finset

namespace GreenGap

/-- Numerator of the avoidance probability from the nine-by-three row.
Its denominator is 81. Natural subtraction gives the positive parts. -/
def nineNumer (j : ℕ) := 54+(9-j)+2*((3-j)+(6-j))

/-- The factor from one orientation of the remaining rows, scaled by 286. -/
def weight (k : ℕ) := (11-k)*(26-k)

/-- Numerator of equation (9) in Gap-law, with denominator 2860 squared.
Of ten positions j%10 have one extra trial. -/
def otherNumer (j : ℕ) : ℕ :=
  let r := j%10
  let a := weight (j/10)
  let b := weight (j/10+1)
  ((10-r)*a+r*b)^2-((10-r)*a^2+r*b^2)+(10-j)*286^2

/-- The closed expression, with denominator 25740 squared. -/
def tailNumer (j : ℕ) := nineNumer j * otherNumer j

lemma first_tail : tailNumer 0 = 25740^2 ∧
    tailNumer 1 * 32175 = 29203 * 25740^2 := by decide +kernel

lemma last_tail : tailNumer 108 * 1533675 = 64 * 25740^2 ∧
    tailNumer 109 = 0 := by decide +kernel

lemma middle_tail : 25740^2 < 2 * tailNumer 8 ∧
    2 * tailNumer 9 < 25740^2 := by decide +kernel

lemma all_masses : ∀ i : Fin 109, tailNumer (i.val+1) < tailNumer i.val := by
  decide +kernel

lemma mean_tail : (((List.range 108).map (fun i => tailNumer (i+1))).sum)*4601025 =
    85457278 * 25740^2 := by decide +kernel

end GreenGap
end
