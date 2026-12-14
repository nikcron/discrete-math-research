import Pentagon

/-!
# Three exponent classes for eight terms

The terms occur in reciprocal pairs. Sort them using the m-th power
character on the roots of order dividing 3m. A power coprime to 3m
compares the three class sums. We use both such comparisons when 3
divides m.
-/

noncomputable section
namespace GreenMixing.Cycles

variable {m : ℕ} {a b c d w r : ℂ}

structure Third (w : ℂ) : Prop where
  cube : w^3=1
  ne : w≠1

namespace Third
variable (h : Third w)
include h

lemma nonzero : w ≠ 0 := nz (by decide : 0<3) h.cube

lemma quad : w^2 + w + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne)
  linear_combination h.cube

lemma inv : w⁻¹=w^2 := by
  apply mul_left_cancel₀ h.nonzero
  rw [mul_inv_cancel₀ h.nonzero,← pow_succ',h.cube]

lemma trace : tr w = -1 := by
  unfold tr
  rw [h.inv]
  linear_combination h.quad

lemma diff : w ≠ w^2 := by
  intro e
  apply h.ne
  linear_combination h.cube + (w+1)*e

lemma sq : Third (w^2) := by
  refine ⟨by rw [← pow_mul,mul_comm,pow_mul,h.cube,one_pow],?_⟩
  intro he
  exact h.ne (by linear_combination h.cube - w*he)

lemma classes (ha : a^3=1) : a=1 ∨ a=w ∨ a=w⁻¹ := by
  rw [h.inv]
  have e : (a-1)*((a-w)*(a-w^2))=0 := by
    linear_combination ha - a*(a-1)*h.quad + (a-1)*h.cube
  simpa only [mul_eq_zero,sub_eq_zero] using e

end Third

/-- The selected class, the opposite class, and the zero class. -/
def Classes (m : ℕ) (w C D Z : ℂ) : Prop :=
  C + D + Z = 0 ∧ ∀ s : ℕ, ¬ 3 ∣ 1+s*m → w^s*C+(w^s)⁻¹*D+Z=0

namespace Classes
variable {C D Z : ℂ} (e : Classes m w C D Z)
include e

lemma comparison {s : ℕ} (u : Third (w^s)) (hs : ¬ 3 ∣ 1+s*m) : C=w^s*Z := by
  have E := e.2 s hs
  rw [u.inv] at E
  apply mul_left_cancel₀ (sub_ne_zero.mpr u.diff)
  linear_combination E - (w^s)^2*e.1 + Z*u.cube

theorem conclusion (hw : Third w) :
    C=0 ∨ (¬ 3 ∣ m) ∧ ∃ t : ℂ, Third t ∧ t^m=w ∧ C=t*Z := by
  have e1 (h : ¬ 3 ∣ 1+1*m) : C=w*Z := by
    simpa using e.comparison (s:=1) (by rwa [pow_one]) h
  by_cases hm : 3 ∣ m
  · have l := e1 (by omega)
    have r := e.comparison hw.sq (by omega)
    left
    apply mul_left_cancel₀ (sub_ne_zero.mpr hw.diff)
    linear_combination w*r - w^2*l
  right
  refine ⟨hm,?_⟩
  by_cases h : m%3=1
  · refine ⟨w,hw,?_,e1 (by omega)⟩
    obtain ⟨i,hi⟩ : ∃ i : ℕ, m=3*i+1 := ⟨m/3,by omega⟩
    rw [hi,pow_succ,pow_mul,hw.cube,one_pow,one_mul]
  refine ⟨w^2,hw.sq,?_,e.comparison hw.sq (by omega)⟩
  rw [← pow_mul]
  obtain ⟨i,hi⟩ : ∃ i : ℕ, 2*m=3*i+1 := ⟨(2*m)/3,by omega⟩
  rw [hi,pow_succ,pow_mul,hw.cube,one_pow,one_mul]

end Classes

theorem all_powers (hm : 0 < m) (ha : a^(3*m)=1) (hb : b^(3*m)=1)
    (hc : c^(3*m)=1) (hd : d^(3*m)=1)
    (e : tr a+tr b+tr c+tr d=0) (s : ℕ) (hs : ¬ 3 ∣ 1+s*m) :
    tr (a*(a^m)^s)+tr (b*(b^m)^s)+tr (c*(c^m)^s)+tr (d*(d^m)^s)=0 := by
  let k := 1+s*m
  have hk : k.Coprime (3*m) := by
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr hs).symm,
      (Nat.coprime_add_mul_right_left 1 m s).mpr (Nat.coprime_one_left _)⟩
  have he : ∑ i, (![a,a⁻¹,b,b⁻¹,c,c⁻¹,d,d⁻¹] : Fin 8 → ℂ) i = 0 := by
    simpa [Fin.sum_univ_succ,tr,← add_assoc] using e
  have p := power_sum (by omega : 0<3*m) hk _
    (by intro i; fin_cases i <;> simp [inv_pow,ha,hb,hc,hd]) he
  have eq (z : ℂ) : z^k=z*(z^m)^s := by
    dsimp [k]; rw [pow_add,pow_one,mul_comm s,pow_mul]
  simpa [Fin.sum_univ_succ,← add_assoc,tr,inv_pow,eq,mul_comm] using p

end GreenMixing.Cycles
end
