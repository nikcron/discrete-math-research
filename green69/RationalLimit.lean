import GapLaw
import CapThree

/-!
# The rational lower limit at line cap three

GreenLimit.rational_limit establishes the complete arithmetic formula
conditional on the structural and existence hypotheses in GreenLimit.Geometry.
GreenLimit.eventual and GreenLimit.attained give the sharp lattice bound
and its repeated attainment. This does not formalize the geometric inputs.

For coprime p > q > 0 put x=p/(p+q), D=3/2-6q/(p-q). The initial numerator
is ceil((p+q)D). Test that numerator and at most two successors against
the allowed orders. If q=1 keep the initial numerator, except at 13:1
where the answer is 15. The final limit is the answer divided by p+q.

The order tests, tie arithmetic, construction budgets and proportional
exclusions are proved here. The proofs use the definitions of admissible
orders in GapLaw and identities for the mixed-triple requirements in
CapThree. See Rational-limit.pdf and Rigid-grids.pdf for the written
mathematics and external inputs. Counts in this file are in ordered pairs.
-/

noncomputable section
open Finset

namespace GreenLimit

open GreenGap (oneWay allowed)

/- ## 1. Which constant discrepancies occur? -/

variable {p q z : ℤ}

structure Slope (p q : ℤ) : Prop where
  pos : 0 < q
  gap : q < p
  cop : IsCoprime p q

def line (p q m l : ℤ) := q*m-p*l+9*p

def hit (p q z : ℤ) : Prop := ∃ m l, allowed m l ∧ line p q m l = z

/-- Solve m = a i + u, l = b j + v on one prescribed line. -/
def row (p q z a b u v : ℤ) : Prop :=
  (Int.gcd (a*q) (b*p) : ℤ) ∣ z - 9*p - q*u + p*v

def test (p q z : ℤ) : Prop :=
  row p q z 9 3 0 0 ∨ row p q z 3 9 0 0 ∨ row p q z 10 10 0 0 ∨
  row p q z 10 11 0 0 ∨ row p q z 11 10 0 0 ∨
  row p q z 20 13 10 0 ∨ row p q z 13 20 0 10

instance (p q z : ℤ) : Decidable (test p q z) := by
  unfold test row
  infer_instance

lemma linear (a b c : ℤ) :
    (Int.gcd a b : ℤ) ∣ c ↔ ∃ i j : ℤ, a*i-b*j = c := by
  constructor
  · rintro ⟨k,e⟩
    refine ⟨a.gcdA b*k,-(a.gcdB b*k),?_⟩
    rw [e, Int.gcd_eq_gcd_ab]
    ring
  rintro ⟨i,j,rfl⟩
  exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) _)

lemma row_iff (a b u v : ℤ) : row p q z a b u v ↔
    ∃ m l, a ∣ m - u ∧ b ∣ l - v ∧ line p q m l = z := by
  unfold row line
  rw [linear]
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨a*i+u,b*j+v,⟨i,by ring⟩,⟨j,by ring⟩,by linarith⟩
  rintro ⟨m,l,⟨i,f⟩,⟨j,g⟩,e⟩
  refine ⟨i,j,?_⟩
  linear_combination e - q*f + p*g

lemma test_iff : test p q z ↔ hit p q z := by
  unfold test hit allowed oneWay
  simp only [row_iff,sub_zero]
  constructor
  · rintro (⟨m,l,a,b,e⟩|⟨m,l,a,b,e⟩|⟨m,l,a,b,e⟩|⟨m,l,a,b,e⟩|⟨m,l,a,b,e⟩|
      ⟨m,l,a,b,e⟩|⟨m,l,a,b,e⟩)
    all_goals exact ⟨m,l,by omega,e⟩
  rintro ⟨m,l,h,e⟩
  rcases h with ((⟨a,b⟩|⟨a,b|b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b|b⟩|⟨a,b⟩))
  · exact Or.inl ⟨m,l,by omega,by omega,e⟩
  · exact Or.inr (Or.inr (Or.inl ⟨m,l,by omega,by omega,e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m,l,by omega,by omega,e⟩)))
  · right; right; right; right; right; left
    exact ⟨m,l,by omega,by omega,e⟩
  · exact Or.inr (Or.inl ⟨m,l,by omega,by omega,e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m,l,by omega,by omega,e⟩))
  · right; right; right; right; left
    exact ⟨m,l,by omega,by omega,e⟩
  right; right; right; right; right; right
  exact ⟨m,l,by omega,by omega,e⟩

lemma forever {m l : ℤ} (v : oneWay m l) (i j : ℤ) :
    oneWay (m+25740*i) (l+25740*j) := by
  rcases v with (⟨a,b⟩|⟨a,b|b⟩|⟨a,b⟩)
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,Or.inl (by omega)⟩)
  · exact Or.inr (Or.inl ⟨by omega,Or.inr (by omega)⟩)
  exact Or.inr (Or.inr ⟨by omega,by omega⟩)

lemma infinitely_many (h : Slope p q) (H : hit p q z) (B : ℤ) :
    ∃ m l, B ≤ m ∧ B ≤ l ∧ allowed m l ∧ line p q m l = z := by
  obtain ⟨m,l,v,e⟩ := H
  let k := max 0 (max (B-m) (B-l))
  have hk : 0 ≤ k := by unfold k; omega
  have hm : B-m ≤ k := by unfold k; omega
  have hl : B-l ≤ k := by unfold k; omega
  have hq := h.pos
  have hp := h.gap
  refine ⟨m+25740*(p*k),l+25740*(q*k),?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) hk]
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) hk]
  · exact v.imp (fun a => forever a _ _) (fun b => forever b _ _)
  unfold line at *
  linarith

lemma bezout {a b d : ℤ} (h : IsCoprime a b) : ∃ i j : ℤ, a*i-b*j=d := by
  rw [← linear, Int.isCoprime_iff_gcd_eq_one.mp h]
  simp

lemma triple (h : Slope p q) (hz : 3 ∣ z) : hit p q z := by
  obtain ⟨k,ek⟩ := hz
  have prime : Prime (3 : ℤ) := by norm_num
  by_cases a : (3:ℤ) ∣ p
  · have c : ¬(3:ℤ) ∣ q := by
      exact fun b => prime.not_isUnit (h.cop.isUnit_of_dvd' a b)
    have C := ((prime.coprime_iff_not_dvd.mpr c).mul_left h.cop).symm
    obtain ⟨i,j,e⟩ := bezout (d := k-3*p) C
    exact ⟨3*i,9*j,Or.inr (Or.inl ⟨by omega,by omega⟩),by unfold line; linarith⟩
  have C := (prime.coprime_iff_not_dvd.mpr a).mul_left h.cop.symm
  obtain ⟨i,j,e⟩ := bezout (d := k-3*p) C
  exact ⟨9*i,3*j,Or.inl (Or.inl ⟨by omega,by omega⟩),by unfold line; linarith⟩

/- ## 2. Small denominators and the extra shift -/

lemma primitive_row (h : Slope p q) {a b v : ℤ}
    (c : IsCoprime a (b*p)) (y : (Int.gcd q b : ℤ) ∣ z - 9*p + p*v) :
    row p q z a b 0 v := by
  let d := Int.gcd (a*q) (b*p)
  have f : (d:ℤ) ∣ a*q := Int.gcd_dvd_left _ _
  have g : (d:ℤ) ∣ b*p := Int.gcd_dvd_right _ _
  have i : (d:ℤ) ∣ q := (c.symm.of_isCoprime_of_dvd_left g).dvd_of_dvd_mul_left f
  have j : (d:ℤ) ∣ b := (h.cop.symm.of_isCoprime_of_dvd_left i).dvd_of_dvd_mul_right g
  unfold row
  rw [mul_zero,sub_zero]
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd i j)) y

lemma eleven (h : Slope p q) (e : ¬(11:ℤ) ∣ p)
    (y : (Int.gcd q 10 : ℤ) ∣ z - 9*p) : test p q z := by
  right; right; right; right; left
  have c := (show Prime (11:ℤ) by norm_num).coprime_iff_not_dvd.mpr e
  apply primitive_row h ((show IsCoprime (11:ℤ) 10 by norm_num).mul_right c)
  simpa using y

lemma thirteen (h : Slope p q) (e : ¬(13:ℤ) ∣ p)
    (y : (Int.gcd q 20 : ℤ) ∣ z - 9*p + p*10) : test p q z := by
  right; right; right; right; right; right
  have c := (show Prime (13:ℤ) by norm_num).coprime_iff_not_dvd.mpr e
  exact primitive_row h ((show IsCoprime (13:ℤ) 20 by norm_num).mul_right c) y

/-- This is (twice the order difference) times the distance to tD. -/
def err (p q z : ℤ) := 2*(p-q)*z-(3*(p-q)-12*q)*(p+q)

def start (p q : ℤ) : ℤ := - ((-((3*(p-q)-12*q)*(p+q))) / (2*(p-q)))

lemma start_bounds (h : Slope p q) :
    0 ≤ err p q (start p q) ∧ err p q (start p q) < 2*(p-q) := by
  have a : 0 < 2*(p-q) := by linarith [h.gap]
  let u := -((3*(p-q)-12*q)*(p+q))
  have b := Int.ediv_mul_le u a.ne'
  have c := Int.lt_ediv_add_one_mul_self u a
  unfold u at b c
  unfold err start
  constructor <;> linarith

lemma start_le (h : Slope p q) : start p q ≤ z ↔ 0 ≤ err p q z := by
  obtain ⟨a,b⟩ := start_bounds h
  have e : 0 < 2*(p-q) := by linarith [h.gap]
  unfold err at *
  constructor
  · exact fun hz => by linarith [mul_le_mul_of_nonneg_left hz e.le]
  contrapose!
  intro y
  linarith [mul_le_mul_of_nonneg_left (show z+1 ≤ start p q by omega) e.le]

lemma large_start (h : Slope p q) (big : 24*q^2 < p-q) :
    2*start p q = 3*(p-q)-6*q ∨ 2*start p q = 3*(p-q)-6*q+1 := by
  have g := h.gap
  obtain ⟨a,b⟩ := start_bounds h
  unfold err at a b
  let e := 2*start p q - 3*(p-q) + 6*q
  have lo : 0 ≤ e := by
    by_contra! h'
    have r := mul_le_mul_of_nonneg_left (show e ≤ -1 by omega) (sub_nonneg.mpr g.le)
    unfold e at r
    linarith
  have hi : e ≤ 1 := by
    by_contra! h'
    have r := mul_le_mul_of_nonneg_left (show 2 ≤ e by omega) (sub_nonneg.mpr g.le)
    unfold e at r
    nlinarith
  unfold e at lo hi
  omega

lemma small_q (h : Slope p q) (a : q ≤ 3) :
    test p q (start p q) ∨ test p q (start p q+1) := by
  have b := h.pos
  have c := h.gap
  by_cases e : (11:ℤ) ∣ p
  · by_cases f : (13:ℤ) ∣ p
    · have h143 : (143:ℤ) ∣ p := by omega
      by_cases big : 24*q^2 < p-q
      · have d := large_start h big
        have r : 3 ∣ start p q ∨ 3 ∣ start p q + 1 := by omega
        exact r.imp (fun u => test_iff.mpr (triple h u)) (fun u => test_iff.mpr (triple h u))
      have l : q^2 ≤ 9 := by nlinarith
      have ep : p=143 := by omega
      have eq : q=3 := by
        by_contra n
        have l' : q^2 ≤ 4 := by nlinarith [show q ≤ 2 by omega]
        omega
      subst p q
      decide
    have d : (Int.gcd q 20 : ℤ) ∣ 2 := by interval_cases q <;> decide
    have r : 2 ∣ start p q - 9*p + p*10 ∨ 2 ∣ start p q + 1 - 9*p + p*10 := by omega
    exact r.imp (fun v => thirteen h f (dvd_trans d v)) (fun v => thirteen h f (dvd_trans d v))
  have d : (Int.gcd q 10 : ℤ) ∣ 2 := by interval_cases q <;> decide
  have r : 2 ∣ start p q - 9*p ∨ 2 ∣ start p q + 1 - 9*p := by omega
  exact r.imp (fun v => eleven h e (dvd_trans d v)) (fun v => eleven h e (dvd_trans d v))


/- ## 3. The formula -/

def first (p q : ℤ) :=
  if test p q (start p q) then start p q
  else if test p q (start p q+1) then start p q+1 else start p q+2

def answer (p q : ℤ) :=
  if q=1 then if p=13 then 15 else start p q else first p q

lemma first_spec (h : Slope p q) : hit p q (first p q) ∧ start p q ≤ first p q ∧
    first p q ≤ start p q + 2 ∧ (q ≤ 3 → first p q ≤ start p q + 1) ∧
    ∀ z, start p q ≤ z → hit p q z → first p q ≤ z := by
  unfold first
  split
  · rename_i v
    exact ⟨test_iff.mp v,le_rfl,by omega,by omega,fun _ e _ => e⟩
  rename_i a
  split
  · rename_i v
    refine ⟨test_iff.mp v,by omega,by omega,by omega,?_⟩
    intro z b c
    have e : z ≠ start p q := fun H => a (H ▸ test_iff.mpr c)
    omega
  rename_i b
  have na : ¬(3:ℤ) ∣ start p q := fun e => a (test_iff.mpr (triple h e))
  have nb : ¬(3:ℤ) ∣ start p q + 1 := fun e => b (test_iff.mpr (triple h e))
  refine ⟨triple h (by omega),by omega,by omega,?_,?_⟩
  · exact fun y => absurd ((small_q h y).resolve_left a) b
  intro z y c
  have e : z ≠ start p q := fun H => a (H ▸ test_iff.mpr c)
  have f : z ≠ start p q + 1 := fun H => b (H ▸ test_iff.mpr c)
  omega

set_option maxHeartbeats 600000 in
lemma one_fail (h : Slope p 1) (f : ¬ hit p 1 (start p 1)) :
    286 ∣ p ∧ err p 1 (start p 1) = p+1+22 := by
  have g : ¬test p 1 (start p 1) := mt test_iff.mp f
  have n11 : (11:ℤ) ∣ p := by
    by_contra v
    exact g (eleven h v (by rw [show Int.gcd 1 10 = 1 by decide]; simp))
  have n13 : (13:ℤ) ∣ p := by
    by_contra v
    exact g (thirteen h v (by rw [show Int.gcd 1 20 = 1 by decide]; simp))
  have hp := h.gap
  have a : 143 ∣ p := by omega
  have big : 24*(1:ℤ)^2 < p-1 := by omega
  rcases large_start h big with b|b
  · exact (f (triple h (by omega))).elim
  exact ⟨by omega,by unfold err; linear_combination (p-1)*b⟩

/-- Either nine common points in two full groups have suitable orders, or
one deleted point on the small side can be paid for strictly. -/
theorem answer_spec (h : Slope p q) :
    0 ≤ err p q (answer p q) ∧ answer p q ≤ start p q+2 ∧
    (hit p q (answer p q) ∨ (q=1 ∧ 286 ∣ p ∧ err p q (answer p q) = p+1+22)) := by
  unfold answer
  by_cases a : q=1
  · subst q
    rw [if_pos rfl]
    by_cases b : p=13
    · subst p
      rw [if_pos rfl]
      exact ⟨by decide,by decide,Or.inl (triple h (by decide))⟩
    rw [if_neg b]
    exact ⟨(start_bounds h).1,by omega,or_iff_not_imp_left.mpr fun f => ⟨rfl,one_fail h f⟩⟩
  rw [if_neg a]
  obtain ⟨v,x,y,_⟩ := first_spec h
  exact ⟨(start_le h).mp x,y,Or.inl v⟩

/-- Every candidate preceding the answer lies in the narrow range in
which the proportional case can be ruled out. The only possible hit
there is the equal-leading-term configuration at 13/14. -/
theorem before (h : Slope p q) (e : 0 ≤ err p q z) (v : z < answer p q) :
    err p q z < q*(p+q) ∧ ((2 ≤ q ∧ ¬ hit p q z) ∨ (p=13 ∧ q=1 ∧ z=14)) := by
  have b := (start_le h).mpr e
  have d := h.gap
  have f := h.pos
  unfold answer at v
  by_cases a : q=1
  · subst q
    rw [if_pos rfl] at v
    split at v
    · rename_i y
      subst p
      rw [show start 13 1 = 14 by decide] at b
      have : z=14 := by omega
      subst z
      exact ⟨by decide,Or.inr ⟨rfl,rfl,rfl⟩⟩
    omega
  rw [if_neg a] at v
  obtain ⟨_,_,u,w,r⟩ := first_spec h
  refine ⟨?_,Or.inl ⟨by omega,fun k => (v.not_ge (r z b k))⟩⟩
  have bound := (start_bounds h).2
  unfold err at *
  by_cases t : q ≤ 3
  · have zz : z=start p q := by specialize w t; omega
    rw [zz]
    nlinarith [mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ p+q by omega)]
  have l : z ≤ start p q+1 := by omega
  nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ p-q by omega),
    mul_nonneg (show 0 ≤ q-4 by omega) (show 0 ≤ p+q by omega)]

lemma exceptional_value : answer 13 1 = 15 := by decide
lemma deleted_point_example : answer 286 1 = start 286 1 ∧ ¬ test 286 1 (start 286 1) := by decide


lemma two_shift_example : answer 55 8 = 33 ∧ start 55 8 = 31 := by decide

/- ## 4. Paying the constant term at equality -/

lemma tie_factors (h : Slope p q) (e : err p q z = 0) :
    ∃ k : ℤ, (p-q)*k = 24 ∧ 2 ∣ p-q ∧ 2 ∣ k ∧
      2*z = 3*(p-q)-6*q-k*q^2 := by
  let d := p-q
  have g : 0 < d := sub_pos.mpr h.gap
  have c : IsCoprime d q := by
    obtain ⟨i,j,s⟩ := h.cop
    exact ⟨i,j+i,by unfold d; linarith⟩
  have L : d ∣ 24*q^2 := by
    unfold err at e
    exact ⟨3*d-6*q-2*z,by unfold d; linarith⟩
  obtain ⟨k,s⟩ := (c.pow_right (n:=2)).dvd_of_dvd_mul_right L
  have f : 2*z = 3*d-6*q-k*q^2 := by
    apply mul_left_cancel₀ g.ne'
    unfold err at e
    unfold d at *
    linear_combination e - q^2*s
  have a : (2:ℤ) ∣ k := by
    by_contra v
    have pr : Prime (2:ℤ) := by norm_num
    have u : (2:ℤ) ∣ d := (pr.dvd_or_dvd (show (2:ℤ) ∣ d*k by rw [← s]; decide)).resolve_right v
    have b : (2:ℤ) ∣ k*q^2 := by omega
    have w := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd b).resolve_left v)
    exact pr.not_isUnit (c.isUnit_of_dvd' u w)
  have w : (2:ℤ) ∣ k*q^2 := dvd_mul_of_dvd_left a _
  exact ⟨k,s.symm,show 2 ∣ d by omega,a,f⟩

lemma tie_gaps (h : Slope p q) (e : err p q z = 0) :
    ((p-q = 2 ∨ p-q = 4) ∨ (p-q = 6 ∨ p-q = 12)) ∧
    (3 ∣ z → p-q = 2 ∨ p-q = 4) := by
  obtain ⟨k,v,e₂,k₂,u⟩ := tie_factors h e
  have c : (p-q) ∣ 12 := by
    obtain ⟨b,hb⟩ := k₂
    exact ⟨b,by rw [hb] at v; linarith⟩
  have f : (p-q = 2 ∨ p-q = 4) ∨ (p-q = 6 ∨ p-q = 12) := by
    have lower := sub_pos.mpr h.gap
    have upper := Int.le_of_dvd (show 0<(12:ℤ) by decide) c
    generalize p-q = d at *
    interval_cases d <;> first | decide | omega
  refine ⟨f,fun hz => ?_⟩
  by_contra a
  have D : (3:ℤ) ∣ p-q := by omega
  have pr : Prime (3:ℤ) := by norm_num
  have b : (3:ℤ) ∣ k*q^2 := by omega
  rcases pr.dvd_or_dvd b with w|w
  · have eq : (9:ℤ) ∣ (p-q)*k := by
      exact show 3*3 ∣ (p-q)*k from mul_dvd_mul D w
    rw [v] at eq
    exact (by decide : ¬(9:ℤ) ∣ 24) eq
  have y := pr.dvd_of_dvd_pow w
  exact pr.not_isUnit (h.cop.isUnit_of_dvd' (by omega) y)

def penalty (z : ℤ) := if 3 ∣ z then (75:ℤ) else 71

lemma tie_cost (h : Slope p q) (e : err p q z = 0) (n : ¬ (p=13 ∧ q=1)) :
    penalty z * (p+q)^2 ≤ z^2+(9*(p+q)-z)^2 := by
  obtain ⟨a,b⟩ := tie_gaps h e
  have c := h.pos
  have f := h.gap
  have w := sub_pos.mpr f
  unfold err at e
  unfold penalty
  split
  · rename_i v
    have l := b v
    have dz : z ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ w
      nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (show 3*(p-q)-12*q ≤ 0 by omega) (show 0 ≤ p+q by omega)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg dz (show 0 ≤ p+q by omega)]
  have g : 0 ≤ p+q-2*z := by
    apply nonneg_of_mul_nonneg_right _ w
    nlinarith [mul_nonneg (show 0 ≤ 6*q-(p-q) by omega) (show 0 ≤ p+q by omega)]
  nlinarith [mul_nonneg g (show 0 ≤ p+q by omega),sq_nonneg (p+q-2*z)]

end GreenLimit
end

noncomputable section
open Finset

namespace GreenLimit

open GreenThree (need room)

/- ## 5. Ruling out proportional orders in the first interval -/

variable {p q z s r h j w : ℤ}

structure Close (p q z s r h j w : ℤ) : Prop where
  slope : Slope p q
  upper : err p q z < q*(p+q)
  count : z = p*(s-r+j)-q*h+(p+q)*w
  share : s ≤ 9
  r0 : 0 ≤ r
  h0 : 0 ≤ h
  j0 : 0 ≤ j
  w0 : 0 ≤ w
  budget : need p q s r h j ≤ (p+q)*30
  small : q=1 → need p q s r h j ≤ (p+q)*24

namespace Close

variable (e : Close p q z s r h j w)
include e

lemma paid : 0 < room p q s r h j w + q*(p+q) := by
  have b := e.upper
  rw [e.count] at b
  unfold err at b
  unfold room
  linarith

lemma comparable (a : p ≤ 2*q) : q < 2 := by
  have hp := e.slope.pos
  have g := e.slope.gap
  have d := sub_pos.mpr g
  have t : 0 < p+q := by omega
  have A : z < -4*(p+q) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(p-q) by omega)
    have b := e.upper
    unfold err at b
    linarith [mul_nonneg (show 0 ≤ 2*q-p by omega) t.le]
  rw [e.count] at A
  have B : 17*q < 2*q*(9-s+r)+p*h+q*j+2*(p-q)*w := by
    have V : 0 < p := hp.trans g
    linarith only [A,g,mul_nonneg (show 0 ≤ 2*q-p by omega)
        (show 0 ≤ 9-s+r by linarith [e.r0,e.share]),
      mul_nonneg d.le e.h0,mul_nonneg t.le e.w0,mul_nonneg d.le e.w0,
      mul_nonneg hp.le e.j0,mul_nonneg V.le e.j0]
  have C : (p+q)*(16*q) < need p q s r h j := by
    rw [GreenThree.identity_one p q s r h j w]
    linarith [mul_lt_mul_of_pos_left B t,e.paid]
  have y := lt_of_mul_lt_mul_left (C.trans_le e.budget) t.le
  omega

lemma key : (p+q)*(14*q*p*(p-q)+q^2*(8*p+14*q)+(p^2-2*q^2)*(p-q)*h+
      3*q*p*(p-q)*j+2*(p^2+q^2)*(p-q)*w) <
    p*(p-q)*need p q s r h j := by
  have b := e.paid
  have v := e.slope.pos
  rw [GreenThree.identity_two p q s r h j w]
  linarith only [mul_pos (show 0 < p^2+q^2 by positivity) b]

lemma spend {V : ℤ} (upper : need p q s r h j ≤ (p+q)*V) :
    14*q*p*(p-q)+q^2*(8*p+14*q)+(p^2-2*q^2)*(p-q)*h+
      3*q*p*(p-q)*j+2*(p^2+q^2)*(p-q)*w < V*p*(p-q) := by
  have a := e.slope.pos
  have d := sub_pos.mpr e.slope.gap
  have b := a.trans e.slope.gap
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ p+q by omega)
  linarith only [e.key,mul_le_mul_of_nonneg_left upper (show 0 ≤ p*(p-q) by positivity)]

lemma only_two (a : 2*q ≤ p) : q ≤ 2 ∧ (q=2 → 21 ≤ p) := by
  have y := e.slope.pos
  have g := e.slope.gap
  have b := y.trans g
  have c := sub_pos.mpr g
  have f : 0 ≤ p^2-2*q^2 := by nlinarith
  have k : 14*q*p*(p-q)+q^2*(8*p+14*q) < 30*p*(p-q) := by
    have r := e.j0
    have v := e.w0
    linarith only [e.spend e.budget,mul_nonneg (mul_nonneg f c.le) e.h0,
      show 0 ≤ 3*q*p*(p-q)*j by positivity,
      show 0 ≤ 2*(p^2+q^2)*(p-q)*w by positivity]
  constructor
  · have L : (14*q)*(p*(p-q)) < 30*(p*(p-q)) := by
      linarith only [k,show 0 < q^2*(8*p+14*q) by positivity]
    have := lt_of_mul_lt_mul_right L (show 0 ≤ p*(p-q) by positivity)
    omega
  rintro rfl
  by_contra! h'
  nlinarith [mul_nonneg (show 0 ≤ 20-p by omega) (show 0 ≤ p+2 by omega)]

lemma no_edits (a : 13 ≤ p) (b : q ≤ 2) : h=0 ∧ w=0 := by
  have y := e.slope.pos
  have g := e.slope.gap
  have v := y.trans g
  have c := sub_pos.mpr g
  have K : need p q s r h j ≤ (p+q)*(14*q+12) := by
    by_cases q1 : q=1
    · exact le_trans (e.small q1) (mul_le_mul_of_nonneg_left (by omega) (by omega))
    exact le_trans e.budget (mul_le_mul_of_nonneg_left (by omega) (by omega))
  have U : 12*p ≤ p^2-2*q^2 := by nlinarith [show q^2 ≤ 4 by nlinarith]
  have V : 12*p ≤ 2*(p^2+q^2) := by nlinarith
  have hh := e.h0
  have ww := e.w0
  have jj := e.j0
  by_contra n
  have l : 1 ≤ h+w := by omega
  linarith only [e.spend K, show 0 < q^2*(8*p+14*q) by positivity,
    mul_le_mul_of_nonneg_right U (show 0 ≤ (p-q)*h by positivity),
    mul_le_mul_of_nonneg_right V (show 0 ≤ (p-q)*w by positivity),
    mul_le_mul_of_nonneg_left l (show 0 ≤ 12*p*(p-q) by positivity),
    show 0 ≤ 3*q*p*(p-q)*j by positivity]

lemma two (a : q=2) : False := by
  subst q
  have d := e.slope.gap
  have f : (2:ℤ)*2 ≤ p := by
    by_contra! b
    exact (by have := e.comparable b.le; omega)
  have L := (e.only_two f).2 rfl
  obtain ⟨rfl,rfl⟩ := e.no_edits (by omega) (by decide)
  have hL : s-r+j ≤ 1 := by
    have E := e.upper
    rw [e.count] at E
    unfold err at E
    by_contra! x
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ s-r+j by omega)
      (show 0 ≤ p*(p-2) from mul_nonneg (by omega) (by omega))]
  have b := e.budget
  unfold need at b
  nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ p^2+2^2 by positivity),
    mul_nonneg (show 0 ≤ p+2 by omega) e.j0]

theorem impossible (a : 2 ≤ q ∨ (p=13 ∧ q=1 ∧ z=14)) : False := by
  rcases a with x|⟨rfl,rfl,rfl⟩
  · have f : 2*q ≤ p := by
      by_contra! v
      have := e.comparable v.le
      omega
    exact e.two (by have := (e.only_two f).1; omega)
  obtain ⟨rfl,rfl⟩ := e.no_edits (by decide) (by decide)
  have := e.count
  omega

end Close

end GreenLimit
end

noncomputable section
open Finset

namespace GreenLimit

open GreenThree (need)
open GreenGap (allowed)
open Filter

/- ## 6. Input from the structural argument and the two constructions -/

variable {p q z m l : ℤ}

def clears (p q m l u : ℤ) : Prop :=
  (p^2+q^2)*(m+l-9)^2 ≤ (p+q)^2*u

def common (m l : ℤ) := m^2+l^2-3*(m+l-9)

def flex (m : ℤ) : ℤ := if 3 ∣ m then 6 else 2

def full (p q z : ℤ) : Prop :=
  ∃ m l, allowed m l ∧ line p q m l=z ∧
    ((¬(3 ∣ m ∧ 3 ∣ l)) → m%2 ≠ l%2 →
      clears p q m l (common m l - 75 + flex m + flex l))

/-- The non-proportional count inequality, or the two proportional budgets.
A complete intersection with no edits must have its indicated orders.
The extra count on full groups in opposite parity is the input from rigidity. -/
def feasible (p q z : ℤ) : Prop :=
  ∃ s r h j w : ℤ, s ≤ 9 ∧ 0 ≤ r ∧ 0 ≤ h ∧ 0 ≤ j ∧ 0 ≤ w ∧ w ≤ r ∧
    (((p+q)*(2*q*(9-s+r)+p*h+q*j+2*(p-q)*w) ≤ err p q z ∧
      (s=9 → r=0 → h=0 → j=0 → full p q z)) ∨
     (z=p*(s-r+j)-q*h+(p+q)*w ∧
      need p q s r h j ≤ (p+q)*30 ∧ (q=1 → need p q s r h j ≤ (p+q)*24)))

def buildable (p q m l : ℤ) : Prop :=
  (allowed m l ∧ clears p q m l (common m l - penalty (line p q m l))) ∨
  ((l+1)%10=0 ∧ clears p q m l (common m l - l - 74))

def score (p q : ℤ) (M : ℕ → ℤ) (n : ℕ) := (p+q)*M n - p*n

/-- All the geometric input. Here M n is meant to be the smallest possible
largest cubic size. The first field uses the cap-three lower theorem,
the second uses the structural description at a fixed discrepancy, and
the third uses existence of the two kinds of examples at large orders. -/
structure Geometry (p q : ℤ) (M : ℕ → ℤ) : Prop where
  coarse : ∀ᶠ n in atTop, 0 ≤ err p q (score p q M n)
  traces : ∀ z, (∃ᶠ n in atTop, score p q M n=z) → feasible p q z
  construct : ∃ K : ℤ, ∀ m l, K ≤ l → l ≤ m → buildable p q m l →
    M (m+l-9).toNat ≤ m

lemma equality_obstruction : ¬full 13 1 14 := by
  rintro ⟨m,l,_,e,h⟩
  unfold line at e
  have d : ¬(3 ∣ m ∧ 3 ∣ l) := by omega
  have b := h d (by omega)
  have f : flex m + flex l ≤ 8 := by unfold flex; split_ifs <;> omega
  have eq : m = 13*l - 103 := by omega
  unfold clears common at b
  rw [eq] at f b
  linarith

lemma lower (a : Slope p q) (e : 0 ≤ err p q z) (v : feasible p q z) : answer p q ≤ z := by
  by_contra! w
  obtain ⟨u,b⟩ := before a e w
  obtain ⟨s,r,h,j,t,hs,hr,hh,hj,ht,tr,c⟩ := v
  rcases c with ⟨lo,all⟩|⟨D,N,B⟩
  · have g := a.gap
    have d := a.pos
    rw [mul_comm q (p+q)] at u
    have f := lt_of_mul_lt_mul_left (lo.trans_lt u) (by omega : 0 ≤ p+q)
    have C : s=9 ∧ r=0 ∧ h=0 ∧ j=0 := by
      have l : 0 ≤ 2*(p-q)*t := mul_nonneg (by omega) ht
      by_contra n
      have y : 1 ≤ 2*(9-s+r)+h+j := by omega
      nlinarith [mul_le_mul_of_nonneg_left y d.le, mul_nonneg (sub_nonneg.mpr g.le) hh]
    obtain ⟨rfl,rfl,rfl,rfl⟩ := C
    have F := all rfl rfl rfl rfl
    rcases b with ⟨_,bad⟩|⟨rfl,rfl,rfl⟩
    · obtain ⟨m,l,V,E,_⟩ := F
      exact bad ⟨m,l,V,E⟩
    exact equality_obstruction F
  exact Close.impossible (show Close p q z s r h j t from ⟨a,u,D,hs,hr,hh,hj,ht,N,B⟩)
    (b.imp And.left id)

/- ## 7. Exact finite counts -/

lemma identity (e : line p q m l = z) :
    (p+q)^2*common m l - (p^2+q^2)*(m+l-9)^2 =
    err p q z * (m+l-9) + z^2 + (9*(p+q)-z)^2 := by
  rw [← e]
  unfold common line err
  ring

lemma enough (a : Slope p q) (e : line p q m l = answer p q)
    (big : 75*(p+q)^2 ≤ m+l-9) :
    clears p q m l (common m l - penalty (answer p q)) := by
  have d := (answer_spec a).1
  unfold clears
  rcases lt_or_eq_of_le d with y|y
  · have lo := mul_le_mul_of_nonneg_right (show 1 ≤ err p q (answer p q) by omega)
      (show 0 ≤ m+l-9 by nlinarith [sq_nonneg (p+q)])
    have P : penalty (answer p q) ≤ 75 := by unfold penalty; split <;> omega
    linarith only [identity e,lo,big,sq_nonneg (answer p q),sq_nonneg (9*(p+q)-answer p q),
      mul_le_mul_of_nonneg_left P (sq_nonneg (p+q))]
  have v : ¬(p=13 ∧ q=1) := by
    rintro ⟨rfl,rfl⟩
    exact (by decide : (0:ℤ) ≠ err 13 1 (answer 13 1)) y
  have b := identity e
  rw [← y] at b
  linarith only [b,tie_cost a y.symm v]

lemma hole (e : line p q m l = z) (d : q*(p+q) < err p q z)
    (big : 75*(p+q)^2 ≤ m+l-9) :
    clears p q m l (common m l - l - 74) := by
  unfold clears
  have c := mul_le_mul_of_nonneg_right (show 1+q*(p+q) ≤ err p q z by omega)
    (show 0 ≤ m+l-9 by nlinarith [sq_nonneg (p+q)])
  have w : (p+q)*l = q*(m+l-9) + 9*(p+q)-z := by unfold line at e; linarith
  linarith only [identity e,big,c,congrArg (fun x => (p+q)*x) w,sq_nonneg z,
    sq_nonneg (2*(9*(p+q)-z)-(p+q)),sq_nonneg (p+q)]


lemma constructions (a : Slope p q) (B : ℤ) :
    ∃ m l, B ≤ l ∧ l ≤ m ∧ line p q m l = answer p q ∧ buildable p q m l := by
  let z := answer p q
  let K := max B (max (75*(p+q)^2+9) (9*p-z))
  have b : B ≤ K := le_max_left ..
  have y : 75*(p+q)^2+9 ≤ K := le_trans (le_max_left ..) (le_max_right ..)
  have f : 9*p-z ≤ K := le_trans (le_max_right ..) (le_max_right ..)
  have kp : 9 ≤ K := by nlinarith [sq_nonneg (p+q)]
  have g := a.gap
  have v := a.pos
  have sorted {m l} (t : K ≤ l) (e : line p q m l=z) :
      l ≤ m ∧ 75*(p+q)^2 ≤ m+l-9 := by
    have le : l ≤ m := by
      apply le_of_mul_le_mul_left _ v
      unfold line at e
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ p-q by omega) (show 0 ≤ l by omega)]
    exact ⟨le,by omega⟩
  rcases (answer_spec a).2.2 with c|⟨q1,_,r⟩
  · obtain ⟨m,l,_,t,V,e⟩ := infinitely_many a c K
    obtain ⟨u,n⟩ := sorted t e
    refine ⟨m,l,b.trans t,u,e,Or.inl ⟨V,?_⟩⟩
    rw [e]
    exact enough a e n
  let l := 10*K-1
  let m := p*l+z-9*p
  have t : K ≤ l := by unfold l; omega
  have e : line p q m l = z := by unfold line m; rw [q1]; ring
  obtain ⟨u,n⟩ := sorted t e
  have Z : q*(p+q) < err p q z := by unfold z; rw [r,q1]; omega
  exact ⟨m,l,b.trans t,u,e,Or.inr ⟨by unfold l; omega,hole e Z n⟩⟩

/- ## 8. The limit -/

variable {M : ℕ → ℤ}

theorem eventual (a : Slope p q) (v : Geometry p q M) :
    ∀ᶠ n in atTop, answer p q ≤ score p q M n := by
  have guarded (z : ℤ) : ∀ᶠ n in atTop, score p q M n=z → answer p q ≤ z := by
    by_cases f : ∃ᶠ n in atTop, score p q M n=z
    · obtain ⟨n,e,d⟩ := (f.and_eventually v.coarse).exists
      rw [e] at d
      exact Eventually.of_forall fun _ _ => lower a d (v.traces _ f)
    exact (not_frequently.mp f).mono fun _ e g => (e g).elim
  have b := (answer_spec a).2.1
  filter_upwards [v.coarse,guarded (start p q),guarded (start p q+1)] with n e f g
  have d := (start_le a).mpr e
  omega

theorem attained (a : Slope p q) (v : Geometry p q M) :
    ∃ᶠ n in atTop, score p q M n = answer p q := by
  obtain ⟨K,c⟩ := v.construct
  obtain ⟨N,t⟩ := eventually_atTop.1 (eventual a v)
  apply frequently_atTop.2
  intro B
  obtain ⟨m,l,r,s,e,f⟩ := constructions a (max K ((B:ℤ)+N+9))
  let n := (m+l-9).toNat
  have h : B ≤ n ∧ N ≤ n := by unfold n; omega
  refine ⟨n,h.1,le_antisymm ?_ (t n h.2)⟩
  have lowerBound : M n ≤ m := c _ _ (by omega) s f
  have hc : (n:ℤ) = m+l-9 := by unfold n; omega
  unfold score
  rw [hc,← e]
  unfold line
  linarith only [mul_le_mul_of_nonneg_left lowerBound
    (show 0 ≤ p+q by linarith [a.pos,a.gap])]

theorem rational_limit (a : Slope p q) (v : Geometry p q M) :
    liminf (fun n : ℕ => (M n:ℝ)-(p:ℝ)/(p+q)*n) atTop =
      (answer p q:ℝ)/(p+q) := by
  have hp := a.pos
  have hq := hp.trans a.gap
  have u : (0:ℝ) < p+q := by positivity
  have identity (n : ℕ) :
      (M n:ℝ)-(p:ℝ)/(p+q)*n = (score p q M n:ℝ)/(p+q) := by
    unfold score
    push_cast
    field_simp
  rw [liminf_eq]
  apply IsGreatest.csSup_eq
  constructor
  · change ∀ᶠ n in atTop, (answer p q:ℝ)/(p+q) ≤ (M n:ℝ)-(p:ℝ)/(p+q)*n
    filter_upwards [eventual a v] with n e
    rw [identity]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) u.le
  intro b g
  change ∀ᶠ n in atTop, b ≤ (M n:ℝ)-(p:ℝ)/(p+q)*n at g
  obtain ⟨n,e,t⟩ := ((attained a v).and_eventually g).exists
  rwa [identity,e] at t

end GreenLimit
end
