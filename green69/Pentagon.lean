import Mathlib

/-!
# Short vanishing sums over roots of unity

Raising all the roots to a power coprime to a common order preserves
a vanishing sum. For five terms of order prime to three, the first
and third power sums, and their conjugates, suffice. The five terms
are exactly the roots, without repetition, of a binomial T^5 − c.
-/

open Polynomial
open scoped ComplexConjugate
noncomputable section
namespace GreenMixing.Cycles

variable {n k : ℕ} {a b c d e : ℂ}

theorem power_sum {ι : Type*} [Fintype ι] (hn : 0 < n) (hk : k.Coprime n)
    (x : ι → ℂ) (hx : ∀ i, x i ^ n=1) (s : ∑ i, x i = 0) : ∑ i, x i ^ k=0 := by
  let : NeZero n := ⟨hn.ne'⟩
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  choose r _ h using fun i => hz.eq_pow_of_pow_eq_one (hx i)
  let p : ℚ[X] := ∑ i, X ^ r i
  have E (u : ℂ) : aeval u p = ∑ i, u ^ r i := by simp [p]
  have z0 : aeval z p=0 := by simpa only [E,h] using s
  have irr := cyclotomic.irreducible_rat hn
  have related : IsConjRoot ℚ z (z^k) :=
    (hz.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans
      ((hz.pow_of_coprime _ hk).minpoly_eq_cyclotomic_of_irreducible irr)
  have aux := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z z0) related.aeval_eq_zero
  have pw (i : ι) : (z^k)^r i = (x i)^k := by
    rw [← pow_mul,mul_comm,pow_mul,h]
  simpa only [E,pw] using aux

lemma nz (hn : 0<n) (ha : a^n=1) : a≠0 := by
  rintro rfl
  rw [zero_pow hn.ne'] at ha
  exact zero_ne_one ha

lemma inv_conj (hn : 0<n) (ha : a^n=1) : conj a = a⁻¹ :=
  (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ha hn.ne')).symm

lemma power_five (hn : 0<n) (hk : k.Coprime n) (ha : a^n=1) (hb : b^n=1)
    (hc : c^n=1) (hd : d^n=1) (he : e^n=1) (s : a+b+c+d+e=0) :
    a^k+b^k+c^k+d^k+e^k=0 := by
  have h := power_sum hn hk ![a,b,c,d,e]
    (by intro i; fin_cases i <;> simp [ha,hb,hc,hd,he])
    (by simpa [Fin.sum_univ_succ,← add_assoc] using s)
  simpa [Fin.sum_univ_succ,← add_assoc] using h

def third (a b c d e : ℂ) : ℂ :=
  a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e

lemma vanishing_third (s : a+b+c+d+e=0) (t : a^3+b^3+c^3+d^3+e^3=0) :
    third a b c d e = 0 := by
  unfold third
  linear_combination (t + (3*(a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e)
    - (a+b+c+d+e)^2)*s) / 3

def Five (a b c d e : ℂ) :=
  ∀ x : ℂ, (x-a)*(x-b)*(x-c)*(x-d)*(x-e)=x^5-a*b*c*d*e

theorem pentagon (hn : 0<n) (hk : ¬ 3 ∣ n) (ha : a^n=1) (hb : b^n=1)
    (hc : c^n=1) (hd : d^n=1) (he : e^n=1) (s : a+b+c+d+e=0) :
    Five a b c d e := by
  have h := vanishing_third s
    (power_five hn (Nat.prime_three.coprime_iff_not_dvd.mpr hk) ha hb hc hd he s)
  have hs := congrArg (conj : ℂ → ℂ) s
  have ht := congrArg (conj : ℂ → ℂ) h
  have na := nz hn ha
  have nb := nz hn hb
  have nc := nz hn hc
  have nd := nz hn hd
  have ne := nz hn he
  simp only [third,map_zero,map_add,map_mul,inv_conj hn ha,inv_conj hn hb,
    inv_conj hn hc,inv_conj hn hd,inv_conj hn he] at hs ht
  field_simp at hs ht
  unfold third at h
  intro x
  linear_combination -x^4*s + x^3*ht - x^2*h + x*hs

namespace Five

lemma values (f : Five a b c d e) :
    a^5=a*b*c*d*e ∧ b^5=a*b*c*d*e ∧ c^5=a*b*c*d*e ∧
    d^5=a*b*c*d*e ∧ e^5=a*b*c*d*e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [sub_eq_zero] using (f a).symm
  · simpa [sub_eq_zero] using (f b).symm
  · simpa [sub_eq_zero] using (f c).symm
  · simpa [sub_eq_zero] using (f d).symm
  · simpa [sub_eq_zero] using (f e).symm

lemma first (f : Five a b c d e) (na : a≠0) : a ≠ b := by
  intro eq
  subst b
  have P (u : ℂ) : HasDerivAt (fun x => x-u) 1 a := (hasDerivAt_id' a).sub_const u
  have l := ((((P a).mul (P a)).mul (P c)).mul (P d)).mul (P e)
  have r := ((hasDerivAt_id' a).pow 5).sub_const (a*a*c*d*e)
  have g : (fun x => (x-a)*(x-a)*(x-c)*(x-d)*(x-e)) =
      (fun x => x^5-a*a*c*d*e) := funext f
  change HasDerivAt (fun x => x^5-a*a*c*d*e) _ a at r
  rw [← g] at r
  have k := l.unique r
  norm_num [na] at k

lemma rotation (f : Five a b c d e) : Five b c d e a := by
  intro x
  linear_combination f x

end Five

/-- Four units summing to zero have an opposite pair at any
specified term. -/
lemma four (hn : 0<n) (ha : a^n=1) (hb : b^n=1)
    (hc : c^n=1) (hd : d^n=1) (s : a+b+c+d=0) :
    a+b=0 ∨ a+c=0 ∨ a+d=0 := by
  have si := congrArg (conj : ℂ → ℂ) s
  simp only [map_add,map_zero,inv_conj hn ha,inv_conj hn hb,
    inv_conj hn hc,inv_conj hn hd] at si
  have na := nz hn ha
  have nb := nz hn hb
  have nc := nz hn hc
  have nd := nz hn hd
  field_simp at si
  have h : (a+b)*(a+c)*(a+d)=0 := by linear_combination a^2*s + si
  simpa only [mul_eq_zero,or_assoc] using h

/-- A trace determines a nonzero complex number up to inversion. -/
def tr (x : ℂ) := x+x⁻¹

lemma same_trace (na : a≠0) (nb : b≠0) (h : tr a=tr b) : a=b ∨ a=b⁻¹ := by
  unfold tr at h
  field_simp at h
  have k : (a-b)*(a*b-1)=0 := by linear_combination h
  exact (mul_eq_zero.mp k).imp sub_eq_zero.mp
    (fun e => eq_inv_of_mul_eq_one_left (sub_eq_zero.mp e))

lemma trace_power (na : a ≠ 0) : tr (a^3)=(tr a)^3-3*tr a := by
  unfold tr
  field_simp
  ring

/-- Three traces with the indicated relation force one to vanish. -/
lemma three_traces (hn : 0<n) (hk : ¬ 3 ∣ n) (ev : Even n)
    (ha : a^n=1) (hb : b^n=1) (hc : c^n=1)
    (h : tr a=tr b+tr c) (ne : tr a ≠ 0) : tr b=0 ∨ tr c=0 := by
  have s : ∑ i, (![a,a⁻¹,-b,-b⁻¹,-c,-c⁻¹] : Fin 6 → ℂ) i = 0 := by
    simp [Fin.sum_univ_succ]
    unfold tr at h
    linear_combination h
  have p := power_sum hn (Nat.prime_three.coprime_iff_not_dvd.mpr hk) _
    (by intro i; fin_cases i <;> simp [ev.neg_pow,inv_pow,ha,hb,hc]) s
  simp [Fin.sum_univ_succ,inv_pow, show Odd 3 by decide, Odd.neg_pow] at p
  have t : tr (a^3)=tr (b^3)+tr (c^3) := by
    unfold tr
    linear_combination p
  rw [trace_power (nz hn ha),trace_power (nz hn hb),trace_power (nz hn hc)] at t
  have e : tr a * (tr b * tr c)=0 := by
    rw [h] at t ⊢
    linear_combination t / 3
  exact mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ne)

end GreenMixing.Cycles
end
