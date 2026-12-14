import Mathlib

/-!
# Products of three differences of roots of unity

An elementary divisibility argument for the two real nodal cubics.
The first part holds in any integral domain in which two is noninvertible.
-/

noncomputable section
open Finset
open scoped Classical

namespace GreenMixing

section
variable {A : Type*} [CommRing A] [IsDomain A]

omit [IsDomain A] in
lemma fourth_divisor {x : A} (h : x^4 = -1) : (1-x)^4 ∣ 2 := by
  have v := mul_dvd_mul (mul_dvd_mul (one_sub_dvd_one_sub_pow x 1)
    (one_sub_dvd_one_sub_pow x 5)) (mul_dvd_mul (one_sub_dvd_one_sub_pow x 3)
    (one_sub_dvd_one_sub_pow x 7))
  have k : (1-x^1)*(1-x^5)*((1-x^3)*(1-x^7)) = 2 := by
    rw [show (5:ℕ) = 4+1 from rfl, pow_add,show (7:ℕ) = 4+3 from rfl,pow_add,h]
    linear_combination (x^4-x^2-1) * h
  rwa [k,show (1-x)*(1-x)*((1-x)*(1-x)) = (1-x)^4 by ring] at v

lemma odd_divisor {x : A} (hx : IsOfFinOrder x) (h : x^4 ≠ 1) :
    ∃ m : ℕ, Odd m ∧ (1-x)^4 ∣ 2*(m:A) := by
  let n := orderOf (x^4)
  have hn : 0 < n := (hx.pow).orderOf_pos
  have e : (x^4)^n = 1 := pow_orderOf_eq_one _
  by_cases he : Even n
  · obtain ⟨k,hk⟩ := he
    have hu : (x^k)^4 = -1 := by
      have hy : (x^k)^4 ≠ 1 := by
        rw [← pow_mul,mul_comm,pow_mul]
        intro hz
        have : n ≤ k := orderOf_le_of_pow_eq_one (by omega : 0 < k) hz
        omega
      apply eq_neg_of_add_eq_zero_left
      exact (mul_eq_zero.mp (show ((x^k)^4+1)*((x^k)^4-1)=0 by
        rw [hk,pow_add] at e
        have ht : (x^k)^4 = (x^4)^k := by rw [← pow_mul, mul_comm, pow_mul]
        rw [ht]
        linear_combination e)).resolve_right (sub_ne_zero.mpr hy)
    exact ⟨1,by decide,by simpa using
      (pow_dvd_pow_of_dvd (one_sub_dvd_one_sub_pow x k) 4).trans (fourth_divisor hu)⟩
  have hv : ∑ i ∈ range n, (x^4)^i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
    rw [geom_sum_mul,e,sub_self]
  have hw : 1-x ∣ (n:A) := by
    have hh := Finset.dvd_sum (s := range n)
      (fun i _ => (one_sub_dvd_one_sub_pow x 4).trans (one_sub_dvd_one_sub_pow (x^4) i))
    simpa [sum_sub_distrib,hv] using hh
  refine ⟨n^4,(Nat.not_even_iff_odd.mp he).pow,?_⟩
  rw [Nat.cast_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw 4) 2

theorem fourth_root {x y z : A} (hA : ¬ (2:A) ∣ 1)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hz : IsOfFinOrder z)
    (h : (2:A) ∣ (1-x)*(1-y)*(1-z)) : x^4=1 ∨ y^4=1 ∨ z^4=1 := by
  by_contra! no
  obtain ⟨a,ha,da⟩ := odd_divisor hx no.1
  obtain ⟨b,hb,db⟩ := odd_divisor hy no.2.1
  obtain ⟨c,hc,dc⟩ := odd_divisor hz no.2.2
  obtain ⟨d,hd⟩ := ((ha.mul hb).mul hc)
  have hm := pow_dvd_pow_of_dvd h 4
  simp only [mul_pow] at hm
  obtain ⟨w,hw⟩ := hm.trans (mul_dvd_mul (mul_dvd_mul da db) dc)
  have he := congrArg (Nat.cast : ℕ → A) hd
  push_cast at he
  have H : (2:A) ≠ 0 := by
    intro ht
    rw [ht, zero_dvd_iff, mul_eq_zero, mul_eq_zero] at h
    rcases h with (h|h)|h
    · exact no.1 (by rw [← sub_eq_zero.mp h,one_pow])
    · exact no.2.1 (by rw [← sub_eq_zero.mp h,one_pow])
    · exact no.2.2 (by rw [← sub_eq_zero.mp h,one_pow])
  apply hA
  refine ⟨w-d,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 H)
  linear_combination hw - 8 * he
end


private abbrev Z := integralClosure ℤ ℂ
private lemma not_two : ¬ (2:Z) ∣ 1 := by
  rintro ⟨u,hu⟩
  have he := congrArg (fun x : Z => (x:ℂ)) hu
  have h₂ : (↑(2:Z):ℂ)=2 := by
    change (integralClosure ℤ ℂ).val 2 = 2
    exact map_ofNat _ _
  norm_num [h₂] at he
  have i : IsIntegral ℤ ((1:ℚ)/2) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    have e : algebraMap ℚ ℂ ((1:ℚ)/2) = u.val := by
      rw [map_div₀,map_one,map_ofNat]
      linear_combination he / 2
    rw [e]
    exact u.property
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp i
  have e : (a:ℚ) = 1/2 := by simpa using ha
  have h : (a:ℚ)*2 = 1 := by rw [e]; norm_num
  have h' : a*2 = 1 := by exact_mod_cast h
  omega

lemma finite_integral {x : ℂ} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  exact IsIntegral.of_pow hx.orderOf_pos (by rw [pow_orderOf_eq_one]; exact isIntegral_one)

theorem product_test {x y z u : ℂ} (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (hz : IsOfFinOrder z) (hu : IsIntegral ℤ u)
    (eq : (1-x)*(1-y)*(1-z) = 2*u) : x^4=1 ∨ y^4=1 ∨ z^4=1 := by
  have lift {w : ℂ} (h : IsOfFinOrder w) : IsOfFinOrder (⟨w,finite_integral h⟩:Z) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf w,h.orderOf_pos,?_⟩
    ext1
    push_cast
    exact pow_orderOf_eq_one w
  have hd : (2:Z) ∣ (1-(⟨x,finite_integral hx⟩:Z))*(1-(⟨y,finite_integral hy⟩:Z))*
      (1-(⟨z,finite_integral hz⟩:Z)) := by
    refine ⟨⟨u,hu⟩,?_⟩
    ext1
    push_cast
    exact eq
  have e := fourth_root not_two (lift hx) (lift hy) (lift hz) hd
  rcases e with e | e | e
  · left; simpa using congrArg (fun x : Z => (x:ℂ)) e
  · right; left; simpa using congrArg (fun x : Z => (x:ℂ)) e
  · right; right; simpa using congrArg (fun x : Z => (x:ℂ)) e


lemma split4 {x : ℂ} (h : x^4=1) : x=1 ∨ x= -1 ∨ x^2= -1 := by
  have hh : (x-1)*((x+1)*(x^2+1))=0 := by linear_combination h
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using hh

def Opposite (x y z : ℂ) := x+y=0 ∨ x+z=0 ∨ y+z=0

lemma opposite4 {x y z : ℂ} (h : x^4=1) (ne : x*y*z ≠ 1)
    (e : (1-x)*(1-y)*(1-z) = 2*(1-x*y*z)) : Opposite x y z := by
  rcases split4 h with rfl | rfl | h
  · exact (ne (by linear_combination e / 2)).elim
  · exact .inr (.inr (by linear_combination -e / 2))
  · have k : (1+x)*((x+y)*(x+z)) = 0 := by linear_combination e + (1+x+y+z)*h
    have d : 1+x ≠ 0 := by
      intro hx
      rw [show x = -1 by linear_combination hx] at h
      norm_num at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_left d)).elim
      (.inl ·) (fun u => .inr (.inl u))

/-- The three roots on the first cubic, divided by the parameter
on the reflected cubic, give this product identity. -/
theorem mixed_roots {x y z : ℂ}
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hz : IsOfFinOrder z)
    (ne : x*y*z ≠ 1) (e : (1-x)*(1-y)*(1-z) = 2*(1-x*y*z)) : Opposite x y z := by
  have t := product_test hx hy hz
    (isIntegral_one.sub (((finite_integral hx).mul (finite_integral hy)).mul (finite_integral hz))) e
  rcases t with h|h|h
  · exact opposite4 h ne e
  · have he := opposite4 (y:=x) (z:=z) h (by rwa [mul_comm y x]) (by
      rwa [mul_comm (1-y) (1-x),mul_comm y x])
    simpa [Opposite,add_comm,or_left_comm,or_comm,or_assoc] using he
  · have he := opposite4 (y:=x) (z:=y) h (by rwa [mul_assoc,mul_comm z]) (by
      rw [mul_assoc,mul_comm (1-z),mul_assoc z,mul_comm z]
      exact e)
    simpa [Opposite,add_comm,or_left_comm,or_comm,or_assoc] using he

def Central (x y z : ℂ) :=
  x^3=1 ∧ y^3=1 ∧ z^3=1 ∨ x^2= -1 ∧ y+z=0 ∨ y^2= -1 ∧ x+z=0 ∨ z^2= -1 ∧ x+y=0

lemma central4 {x y z : ℂ} (h : x^4=1) (p : x*y*z=1)
    (e : (1+x)*(1+y)*(1+z) = 2) : Central x y z := by
  rcases split4 h with rfl | rfl | h
  · have a : 1+y+z=0 := by linear_combination e / 2 - p
    have b : y^2+y+1=0 := by linear_combination y*a - p
    have c : z^2+z+1=0 := by linear_combination z*a - p
    exact .inl ⟨one_pow _,by linear_combination (y-1)*b,by linear_combination (z-1)*c⟩
  · norm_num at e
  · have h₁ : 1+x ≠ 0 := by intro hl; rw [hl] at e; norm_num at e
    have u : y*z = -x := by linear_combination -x*p + (y*z)*h
    have k : (1+x)*(y+z)=0 := by linear_combination e - (1+x)*u + h
    exact .inr (.inl ⟨h,(mul_eq_zero.mp k).resolve_left h₁⟩)

theorem central_roots {x y z : ℂ}
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hz : IsOfFinOrder z)
    (p : x*y*z=1) (e : (1+x)*(1+y)*(1+z) = 2) : Central x y z := by
  have g : IsOfFinOrder (-1:ℂ) := isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩
  have neg {t : ℂ} (ht : IsOfFinOrder t) : IsOfFinOrder (-t) := by simpa using g.mul ht
  have u := product_test (neg hx) (neg hy) (neg hz) (isIntegral_one (R:=ℤ)) (by simpa using e)
  simp only [show Even 4 by decide,Even.neg_pow] at u
  rcases u with h|h|h
  · exact central4 h p e
  · have hh := central4 (y:=x) (z:=z) h (by rwa [mul_comm y]) (by rwa [mul_comm (1+y)])
    unfold Central at *
    grind [add_comm]
  · have hh := central4 (y:=x) (z:=y) h (by rwa [mul_assoc,mul_comm z])
      (by rwa [mul_assoc,mul_comm (1+z)])
    unfold Central at *
    grind [add_comm]

end GreenMixing
end
