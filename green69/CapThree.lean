import Mathlib

/-!
# The rational lower bound at cap three in Green 69

This file verifies the arithmetic and finite group steps of
Cap-three.pdf. It does not import a geometric inverse theorem.
The final statement is GreenThree.cap_three_lower. Its hypotheses
are the limiting count inequalities in GreenThree.Budgets and the
availability, in the last case, of the information GreenThree.Labels
about the larger coset.

The two identities in section 1 and the comparison in section 2 check
the reduced slope and the exceptional integer parameters. Section 3
uses the catalogue of projection counts from the written proof.
Section 4 verifies several of the polynomial and absolute value tests
used to derive that catalogue. Sections 5 and 6 give the label argument
with the flexes and the logical conclusion.

The geometric derivation of the inputs, including the classification
of projection centers, the uniform torsion cover and the passage to
limiting inequalities, is in the written argument.
-/

/- ## 1. The mixed-triple coefficient at exact proportionality -/

noncomputable section
open Finset

namespace GreenThree

/-- The order quotient is p:q and t=p+q. This is t times the number
of mixed triples required per unit of common divisor. -/
def need (p q s r h j : ℤ) :=
  3*(p+q)^2-2*(p^2+q^2)*(s-r+j)+(3*p*(p+q)-2*(p^2+q^2))*h+3*q*(p+q)*j

/-- The discrepancy d equals (p(s-r+j)-qh)/(p+q). A positive value
below means d+w < D, where w counts extra marks on the larger cubic. -/
def room (p q s r h j w : ℤ) :=
  (3*(p-q)-12*q)*(p+q)-2*(p-q)*(p*(s-r+j)-q*h+(p+q)*w)

structure Edits (p q s r h j w : ℤ) : Prop where
  qpos : 0 < q
  gap : q < p
  s0 : 0 ≤ s
  s9 : s ≤ 9
  r0 : 0 ≤ r
  h0 : 0 ≤ h
  j0 : 0 ≤ j
  w0 : 0 ≤ w
  fail : 0 < room p q s r h j w

variable {p q s r h j w : ℤ}

lemma identity_one (p q s r h j w : ℤ) :
    need p q s r h j =
    (p+q)*(2*q*(9-s+r)+p*h+q*j+2*(p-q)*w)+room p q s r h j w := by
  unfold need room
  ring

lemma identity_two (p q s r h j w : ℤ) :
    p*(p-q)*need p q s r h j =
    (p+q)*(15*q*p*(p-q)+q^2*(9*p+15*q)+(p^2-2*q^2)*(p-q)*h+
      3*q*p*(p-q)*j+2*(p^2+q^2)*(p-q)*w)+(p^2+q^2)*room p q s r h j w := by
  unfold need room
  ring

namespace Edits

variable (e : Edits p q s r h j w)
include e

lemma few_edits : (p+q)*(2*q*(9-s+r)+p*h+q*j) < need p q s r h j := by
  have hq := e.qpos
  have d := sub_pos.mpr e.gap
  have hp := hq.trans e.gap
  have hw := e.w0
  rw [identity_one p q s r h j w]
  linarith only [e.fail,show 0 ≤ (p+q)*(2*(p-q)*w) by positivity]

lemma positive : 0 < need p q s r h j := by
  have a : 0 ≤ 9-s+r := by linarith [e.s9,e.r0]
  have b := e.h0
  have c := e.j0
  have d := e.qpos
  have f := d.trans e.gap
  exact lt_of_le_of_lt (by positivity) e.few_edits

/-- When p ≤ 2q, even the required lower bound on the number of edits
is already too costly for q at least two. -/
lemma comparable (c : p ≤ 2*q) : (p+q)*(18*q) < need p q s r h j := by
  have hq := e.qpos
  have dg := sub_pos.mpr e.gap
  have hp := hq.trans e.gap
  have hw := e.w0
  have a : 0 ≤ 9-s+r := by linarith [e.s9,e.r0]
  have sum : 9*(p+q) < p*(9-s+r)+q*h := by
    have d := e.fail
    unfold room at d
    apply lt_of_mul_lt_mul_left _ (mul_pos two_pos dg).le
    have fj := e.j0
    have z : 0 ≤ (2*q-p)*(p+q) := mul_nonneg (by linarith) (by linarith)
    linarith only [d,show 0 ≤ 2*(p-q)*(p*j+(p+q)*w) by positivity,
      z,show 0 < (p-q)^2 by positivity]
  have fee : 18*q < 2*q*(9-s+r)+p*h+q*j := by
    apply lt_of_mul_lt_mul_left _ (add_pos hp hq).le
    have hh := e.h0
    have jj := e.j0
    have big : 0 ≤ (p*(p+q)-2*q^2)*h := by
      apply mul_nonneg _ hh
      nlinarith only [mul_pos dg (show 0 < p+2*q by linarith)]
    linarith only [mul_lt_mul_of_pos_left sum hq,big,show 0 ≤ q^2*(9-s+r) by positivity,
      show 0 ≤ (p+q)*q*j by positivity]
  exact (mul_lt_mul_of_pos_left fee (add_pos hp hq)).trans e.few_edits

lemma ratio (c : 2*q ≤ p) :
    (p+q)*(15*q+3*q*j) < need p q s r h j := by
  have hq := e.qpos
  have dg := sub_pos.mpr e.gap
  have hp := hq.trans e.gap
  have hw := e.w0
  have hh := e.h0
  have gap : 0 ≤ p^2-2*q^2 := by nlinarith
  apply lt_of_mul_lt_mul_left _ (mul_pos hp dg).le
  rw [identity_two p q s r h j w]
  linarith only [show 0 < (p+q)*q^2*(9*p+15*q) by positivity,
    show 0 ≤ (p+q)*(p^2-2*q^2)*(p-q)*h by positivity,
    show 0 ≤ (p+q)*2*(p^2+q^2)*(p-q)*w by positivity,
    mul_pos (show 0 < p^2+q^2 by positivity) e.fail]

lemma large_q (c : 2 ≤ q) : 30*(p+q) < need p q s r h j := by
  have hq := e.qpos
  have hp := hq.trans e.gap
  rcases le_total p (2*q) with h|h
  · have := mul_le_mul_of_nonneg_left (show 30 ≤ 18*q by omega) (add_pos hp hq).le
    linarith only [this,e.comparable h]
  · have b : 30 ≤ 15*q+3*q*j := by nlinarith only [c,mul_nonneg hq.le e.j0]
    linarith only [mul_le_mul_of_nonneg_left b (add_pos hp hq).le,e.ratio h]

end Edits

end GreenThree
end

/- ## 2. The remaining integer alternatives -/

noncomputable section
open Finset

namespace GreenThree

variable {p s r h j w : ℤ}

namespace Edits

variable (e : Edits p 1 s r h j w)
include e

lemma paid : (p+1)*(15+3*j) < need p 1 s r h j := by
  have g := e.gap
  simpa using e.ratio (by omega)

lemma surplus (k : ℤ) (bound : need p 1 s r h j ≤ (p+1)*k) :
    9*p+15+(p^2-2)*(p-1)*h+3*p*(p-1)*j+2*(p^2+1)*(p-1)*w <
      (k-15)*p*(p-1) := by
  have hp := e.gap
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ p+1 by omega)
  have f := mul_le_mul_of_nonneg_left bound (show 0 ≤ p*(p-1) by
    exact mul_nonneg (by omega) (by omega))
  rw [identity_two p 1 s r h j w] at f
  linarith only [f,mul_pos (show 0 < p^2+1 by positivity) e.fail]

lemma no_extra (bound : need p 1 s r h j ≤ (p+1)*24) : w=0 := by
  have hp := e.gap
  have a : 0 < p := by omega
  have b : 0 < p-1 := by omega
  have c : 0 ≤ p-2 := by omega
  have d : 0 < p^2-2 := by nlinarith
  have hh := e.h0
  have hj := e.j0
  have hw := e.w0
  by_contra hn
  have ge : 1 ≤ w := by omega
  linarith only [e.surplus 24 bound,show 0 ≤ (p^2-2)*(p-1)*h by positivity,
    show 0 ≤ 3*p*(p-1)*j by positivity,
    mul_le_mul_of_nonneg_left ge (show 0 ≤ 2*(p^2+1)*(p-1) by positivity),
    show 0 ≤ 2*(p-2)^3+(p-2)^2 by positivity]

lemma no_holes (bound : need p 1 s r h j ≤ (p+1)*24) : h=0 := by
  have hp := e.gap
  have a : 0 < p := by omega
  have b : 0 < p-1 := by omega
  have d : 0 < p^2-2 := by nlinarith
  have hh := e.h0
  have hj := e.j0
  have hw := e.w0
  have f : 9*p+15+(p^2-2)*(p-1)*h < 9*p*(p-1) := by
    linarith only [e.surplus 24 bound,show 0 ≤ 3*p*(p-1)*j by positivity,
      show 0 ≤ 2*(p^2+1)*(p-1)*w by positivity]
  by_contra hn
  have h1 : 1 ≤ h := by omega
  have ge := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (p^2-2)*(p-1) by positivity)
  have small : p ≤ 7 := by
    by_contra! h8
    have e8 : 0 ≤ p-8 := by omega
    linarith only [f,ge,show 0 ≤ (p-8)^3+14*(p-8)^2+48*(p-8) by positivity]
  have F := e.fail
  have w0 := e.no_extra bound
  unfold need at bound
  unfold room at F
  interval_cases p <;> norm_num at f F bound <;> omega

lemma many_shared (bound : need p 1 s r h j ≤ (p+1)*18) : j=0 ∧ r<s := by
  have hp := e.gap
  have hj := e.j0
  have jj : j=0 := by
    by_contra nn
    have z := mul_le_mul_of_nonneg_left (show 18 ≤ 15+3*j by omega) (show 0 ≤ p+1 by omega)
    linarith only [e.paid,z,bound]
  refine ⟨jj,?_⟩
  have hh := e.h0
  have hw := e.w0
  have f := e.surplus 18 bound
  have p6 : 6 ≤ p := by
    by_contra! h5
    interval_cases p <;> norm_num at f <;> omega
  have h0 := e.no_holes (by linarith)
  unfold need at bound
  rw [jj,h0] at bound
  by_contra! c
  have z : 0 ≤ (p^2+1)*(r-s) := mul_nonneg (by positivity) (by omega)
  nlinarith only [p6,bound,z]

end Edits

end GreenThree
end

/- ## 3. Limiting counts and the last geometric alternatives -/

noncomputable section
open Finset

namespace GreenThree

/-- Upper bounds for four kinds of centers. The counts are o outside
both curves, c smooth common centers, z at the node, and b for a
moving tangent family. -/
def catalogue (o c z b : ℤ) : Prop :=
  (z=0 ∧ b=0 ∧ ((o≤4 ∧ c=0) ∨ (o≤3 ∧ c≤1) ∨ (o=0 ∧ c≤2))) ∨
  (z≤1 ∧ b=0 ∧ ((o≤3 ∧ c=0) ∨ (o≤1 ∧ c≤1))) ∨
  (z≤1 ∧ b≤1 ∧ o=0 ∧ c=0)

structure Budgets (p q s r h j w o c z b : ℤ) (full both : Prop) : Prop where
  types : catalogue o c z b
  centers : o ≤ r
  general : need p q s r h j ≤ (p+q)*(6*(o+2*c+z+b))
  single : q=1 → need p q s r h j ≤ (p+q)*(6*(o+c+z+b))
  tight : q=1 → w=0 → h=0 → need p q s r h j ≤ (p+q)*(6*o+3*c+6*b)
  half : q=1 → w=0 → h=0 → ¬full → need p q s r h j ≤ (p+q)*(3*o+3*c+6*b)
  triple : ¬both → o ≤ 3 ∧ (o=3 → c=0)

variable {p q s r h j w o c z b : ℤ} {full both : Prop}

theorem last_cases (e0 : Edits p q s r h j w) (H : Budgets p q s r h j w o c z b full both) :
    q=1 ∧ w=0 ∧ h=0 ∧ 3 ≤ o ∧ full ∧ (both ∨ 4 ≤ s) := by
  have ty := H.types
  unfold catalogue at ty
  have hp := e0.gap
  have hq := e0.qpos
  have e : q=1 := by
    by_contra n
    have bd : 6*(o+2*c+z+b) ≤ 30 := by omega
    linarith only [H.general,e0.large_q (by omega),
      mul_le_mul_of_nonneg_left bd (show 0 ≤ p+q by omega)]
  subst q
  have sm : 6*(o+c+z+b) ≤ 24 := by omega
  have bound := (H.single rfl).trans (mul_le_mul_of_nonneg_left sm
    (show 0 ≤ p+1 by omega))
  have w0 := e0.no_extra bound
  have h0 := e0.no_holes bound
  have f := H.tight rfl w0 h0
  have paid := e0.paid
  have jj := e0.j0
  have pay : (p+1)*15 < need p 1 s r h j :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by omega) (by omega)) paid
  have big : 15 < 6*o+3*c+6*b := lt_of_mul_lt_mul_left (pay.trans_le f) (by omega)
  have size : 3 ≤ o := by omega
  refine ⟨rfl,w0,h0,size,?_,?_⟩
  · by_contra hf
    have lt := lt_of_mul_lt_mul_left (pay.trans_le (H.half rfl w0 h0 hf)) (by omega)
    omega
  · by_cases hb : both
    · exact .inl hb
    have a := H.triple hb
    have co : 6*o+3*c+6*b ≤ 18 := by omega
    have e18 := f.trans (mul_le_mul_of_nonneg_left co (by omega))
    have fin := e0.many_shared e18
    have := H.centers
    exact .inr (by omega)

end GreenThree
end

/- ## 4. Coefficient tests for the projection argument -/

noncomputable section
open Finset

namespace GreenThree

/-- The diagonal entries and determinant of the block of M⁻¹ when all
three maps in one orientation are central projectivities. -/
lemma diagonal {a d k ζ : ℂ} (root : ζ^2+ζ+1=0) (different : ζ≠ζ^2)
    (e0 : k+1-a-d=0) (e1 : k+1-a*ζ^2-d*ζ=0) (e2 : k+1-a*ζ-d*ζ^2=0) :
    a=0 ∧ d=0 ∧ k= -1 := by
  have eq : (a-d)*(ζ-ζ^2)=0 := by linear_combination e1-e2
  have f := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr different))
  subst d
  have h : a=0 := by linear_combination (e1-e0+a*root)/3
  rw [h] at e0 ⊢
  exact ⟨rfl,rfl,by linear_combination e0⟩

/-- A common smooth center with an additional center off both curves,
for nodal cubics with the same node and different tangent cones. -/
lemma second_center {a b c d s u : ℂ} (rank : a*d-b*c=a+d-1)
    (leading : u=d-s*b) (constant : u*(a*s-c)=s) (diff : u ≠ 1) :
    a*u=d := by
  have h : (u-1)*(a*u-d)=0 := by
    linear_combination (u*a-1)*leading - b*constant + u*rank
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr diff))

lemma only_center {a b c d s u s' u' : ℂ} (rank : a*d-b*c=a+d-1)
    (ha : a≠0) (hb : b≠0)
    (l : u=d-s*b) (k : u*(a*s-c)=s) (n : u ≠ 1)
    (l' : u'=d-s'*b) (k' : u'*(a*s'-c)=s') (n' : u' ≠ 1) :
    s=s' := by
  have eq := mul_left_cancel₀ ha ((second_center rank l k n).trans
    (second_center rank l' k' n').symm)
  apply mul_right_cancel₀ hb
  linear_combination l-l'-eq

/-- In the aligned case the scale of a matching smooth-center map is
forced and there is at most one possible smooth center unless the
normalized curves agree. -/
lemma aligned_center {u v s t β γ : ℂ}
    (diff : γ≠1 ∨ β≠0)
    (a : γ*u=1) (c : s*(1-u)= -β*u)
    (a' : γ*v=1) (c' : t*(1-v)= -β*v) : s=t := by
  have e := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one a) (a.trans a'.symm)
  subst v
  have h : 1-u ≠ 0 := by
    intro he
    have := (sub_eq_zero.mp he).symm
    subst u
    simp at a c
    exact diff.elim (fun h => h a) (fun h => h c)
  exact mul_right_cancel₀ h (c.trans c'.symm)

/-- The nontrivial unit argument giving the leading coefficient of
a moving family of tangents must strictly increase the absolute value. -/
lemma tangent_scale {r : ℂ} (unit : ‖r‖=1) (diff : r≠1) : 1 < ‖2-r‖ := by
  have n : 0 < ‖r-1‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr diff))
  have eq : ‖2-r‖^2 = 1+2*‖r-1‖^2 := by
    have e : Complex.normSq r=1 := by rw [Complex.normSq_eq_norm_sq,unit,one_pow]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.one_re,Complex.one_im,show (2:ℂ)=1+1 by norm_num,
      Complex.add_re,Complex.add_im] at *
    linear_combination -e
  nlinarith [norm_nonneg (2-r)]

lemma tangent_unique {r s : ℂ} (rr : ‖r‖=1) (ss : ‖s‖=1)
    (diff : r≠1) (e : 2*r-r^2=2*s-s^2) : r=s := by
  have z : (r-s)*(2-r-s)=0 := by linear_combination e
  rcases mul_eq_zero.mp z with h|h
  · exact sub_eq_zero.mp h
  · have u := tangent_scale rr diff
    rw [sub_eq_zero.mp h,ss] at u
    exact (lt_irrefl _ u).elim

lemma tangent_expands {r : ℂ} (rr : ‖r‖=1) (diff : r≠1) :
    1 < ‖2*r-r^2‖ := by
  rw [show 2*r-r^2=r*(2-r) by ring,norm_mul,rr,one_mul]
  exact tangent_scale rr diff

end GreenThree
end

/- ## 5. The three flexes in a real closed coset -/

noncomputable section
open Finset

namespace GreenThree

variable {G : Type} [AddCommGroup G]

/-- From a marked center, the second point u on a line through s must
coincide with s or give one of the two tangencies. -/
def compatible (s u : G) : Prop :=
  u=s ∨ u+(2:ℕ) • s=0 ∨ (2:ℕ) • u+s=0

lemma ninth {s u v : G} (U : compatible s u) (V : compatible s v)
    (ne : u≠v) (e : (3:ℕ) • u=(3:ℕ) • v) : (9:ℕ) • s=0 := by
  rcases U with a|a|a <;> rcases V with b|b|b
  · exact (ne (a.trans b.symm)).elim
  · linear_combination (norm := abel) e-(3:ℕ) • a+(3:ℕ) • b
  · linear_combination (norm := abel) (2:ℕ) • e-(6:ℕ) • a+(3:ℕ) • b
  · linear_combination (norm := abel) -e+(3:ℕ) • a-(3:ℕ) • b
  · apply (ne _).elim
    linear_combination (norm := abel) a-b
  · linear_combination (norm := abel) -((2:ℕ) • e)+(6:ℕ) • a-(3:ℕ) • b
  · linear_combination (norm := abel) -((2:ℕ) • e)+(3:ℕ) • a-(6:ℕ) • b
  · linear_combination (norm := abel) (2:ℕ) • e-(3:ℕ) • a+(6:ℕ) • b
  · apply (ne _).elim
    linear_combination (norm := abel) e-a+b

lemma nine_order {n : ℕ} (a : 4 ≤ n) (b : n ∣ 9) : n=9 := by
  have h := Nat.le_of_dvd (by decide : 0<9) b
  interval_cases n <;> norm_num at *

/-- Four points in a coset of H and in the nine-torsion group force
the whole nine-torsion group into that coset. -/
lemma entire_nine (H T : AddSubgroup G) [Finite T] (n : Nat.card T=9)
    (z : G) (S : Finset G) (big : 4 ≤ S.card)
    (inside : ∀ s ∈ S, s-z ∈ H) (tor : ∀ s ∈ S, s ∈ T) :
    ∀ t ∈ T, t-z ∈ H := by
  classical
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < S.card)
  let f : S → H.addSubgroupOf T := fun s =>
    ⟨⟨s.val-u,T.sub_mem (tor _ s.property) (tor _ hu)⟩,
      AddSubgroup.mem_addSubgroupOf.mpr (by
        change s.val-u ∈ H
        simpa using H.sub_mem (inside _ s.property) (inside _ hu))⟩
  have inj : Function.Injective f := by
    intro x y he
    have e : x.val-u=y.val-u := congrArg (fun v : H.addSubgroupOf T => v.val.val) he
    apply Subtype.ext
    simpa using congrArg (· + u) e
  have hc := Nat.card_le_card_of_injective f inj
  have ce : Nat.card S = S.card := by simp
  have d := (H.addSubgroupOf T).card_addSubgroup_dvd_card
  rw [n] at d
  have eq := nine_order (by omega : 4 ≤ Nat.card (H.addSubgroupOf T)) d
  have all := (H.addSubgroupOf T).eq_top_of_card_eq (eq.trans n.symm)
  intro t ht
  have e : (⟨t-u,T.sub_mem ht (tor _ hu)⟩:T) ∈ H.addSubgroupOf T := by rw [all]; simp
  have h : t-u ∈ H := AddSubgroup.mem_addSubgroupOf.mp e
  simpa using H.add_mem h (inside _ hu)

/-- Opposite orientations yield two points with sum a flex.
If the difference subgroup already contains the flexes, a closed coset
containing these two points contains all flexes as well. -/
lemma opposite (H : AddSubgroup G) (z u v : G) (closed : (3:ℕ) • z ∈ H)
    (a : u-z ∈ H) (b : v-z ∈ H) (sum : u+v ∈ H) :
    ∀ t ∈ H, t-z ∈ H := by
  have p := H.sub_mem sum (H.add_mem a b)
  have hz : z ∈ H := by
    have e : (3:ℕ) • z - (u+v-(u-z+(v-z))) = z := by abel
    exact e ▸ H.sub_mem closed p
  intro t ht
  exact H.sub_mem ht hz

end GreenThree
end

/- ## 6. The conditional lower bound at cap three -/

noncomputable section
open Finset

namespace GreenThree

/-- Consequences of two matching projectivities of the same sign,
and of a third one when it has the other sign. A flex is a label killed
by three. The geometric derivation uses the real flex line. -/
structure Labels (G : Type) [AddCommGroup G] (s : ℤ) (both : Prop) where
  z : G
  H : AddSubgroup G
  T : AddSubgroup G
  nine : Nat.card T=9
  tor : ∀ t : G, (9:ℕ) • t=0 → t ∈ T
  closed : (3:ℕ) • z ∈ H
  diff : ∀ t : G, (3:ℕ) • t=0 → t ∈ H
  missing : ∃ t : G, (3:ℕ) • t=0 ∧ t-z ∉ H
  opp : both → ∃ u v : G, u-z ∈ H ∧ v-z ∈ H ∧ (3:ℕ) • (u+v)=0
  S : Finset G
  size : (S.card:ℤ)=s
  inside : ∀ a ∈ S, a-z ∈ H
  pairs : ∀ a ∈ S, ∃ u v : G, u≠v ∧ (3:ℕ) • u=(3:ℕ) • v ∧
    compatible a u ∧ compatible a v

lemma Labels.exclude {G : Type} [AddCommGroup G] {s : ℤ} {both : Prop}
    (L : Labels G s both) (e : both ∨ 4 ≤ s) : False := by
  obtain ⟨t,ht,ht'⟩ := L.missing
  apply ht'
  rcases e with b|n
  · obtain ⟨u,v,hu,hv,hs⟩ := L.opp b
    exact opposite L.H L.z u v L.closed hu hv (L.diff _ hs) _ (L.diff _ ht)
  · let _ : Finite L.T := Nat.finite_of_card_ne_zero (by rw [L.nine]; decide)
    have big : 4 ≤ L.S.card := by have := L.size; omega
    apply entire_nine L.H L.T L.nine L.z L.S big L.inside
    · intro a ha
      obtain ⟨u,v,ne,eq,p,q⟩ := L.pairs a ha
      exact L.tor _ (ninth p q ne eq)
    · apply L.tor
      rw [show 9=3*3 by rfl,mul_smul,ht,smul_zero]

/-- The arithmetic and finite group conclusion from the projection
bounds. After division by 2(p-q)(p+q) this is d+w ≥ D. -/
theorem cap_three_lower {G : Type} [AddCommGroup G]
    {p q s r h j w o c z b : ℤ} {full both : Prop}
    (qpos : 0 < q) (gap : q < p) (s0 : 0 ≤ s) (s9 : s ≤ 9)
    (r0 : 0 ≤ r) (h0 : 0 ≤ h) (j0 : 0 ≤ j) (w0 : 0 ≤ w)
    (bounds : Budgets p q s r h j w o c z b full both)
    (geometry : q=1 → w=0 → h=0 → 3 ≤ o → full → Nonempty (Labels G s both)) :
    (3*(p-q)-12*q)*(p+q) ≤ 2*(p-q)*(p*(s-r+j)-q*h+(p+q)*w) := by
  by_contra! hbad
  have e : Edits p q s r h j w :=
    ⟨qpos,gap,s0,s9,r0,h0,j0,w0,sub_pos.mpr hbad⟩
  obtain ⟨a,d,f,u,v,l⟩ := last_cases e bounds
  obtain ⟨L⟩ := geometry a d f u v
  exact L.exclude l

end GreenThree
end
