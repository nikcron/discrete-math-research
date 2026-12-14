import MixingCounts

/-!
# Rational densities beyond one half

Conditional on the two-group reduction and line budgets of the companion
papers. The calculations use integers throughout. p and q are the relative
group orders, h and j are the deletion counts, l is the number of shared
marks less the number of outsiders, and w counts additional marks of the
first cubic. The parameter g does not enter the inequalities after the
limit is taken.
-/

namespace GreenMixing.Screen

def gap (p q h j l w : ℤ) :=
  (3*(p-q)-12*q)*(p+q) - 2*(p-q)*(p*(l+h+j)-(p+q)*h+(p+q)*w)

def cost (p q h j l : ℤ) :=
  (3*(p+q)+3*p*h+3*q*j)*(p+q) - 2*(p^2+q^2)*(l+h+j)

def budget (p q l w : ℤ) : ℤ :=
  if w ≠ 0 then 36
  else (if Odd p ∧ Odd q then 24 else 27) + (if 1 ≤ l then 0 else 3)

structure Deficit (p q h j l w : ℤ) : Prop where
  pos : 0 < q
  larger : q < p
  left : 0 ≤ h
  right : 0 ≤ j
  extra : 0 ≤ w
  shared : l ≤ 9
  drop : 0 < gap p q h j l w

variable {p q h j l w B : ℤ}

lemma near_half (d : Deficit p q h j l w) (low : p^2 ≤ 2*q^2) :
    30*q*(p+q) < cost p q h j l := by
  obtain ⟨pq,pp,hj,jj,ww,ll,c⟩ := d
  have pos : 0 < p := by omega
  have lt : 0 < p-q := by omega
  have small : 2*(p-q) ≤ q := by nlinarith
  let L := p*(l+h+j)-(p+q)*h
  have s : 21*(p+q) < -2*L := by
    apply lt_of_mul_lt_mul_left _ lt.le
    unfold gap at c
    dsimp [L]
    linarith only [c, mul_le_mul_of_nonneg_right small (show 0 ≤ 12*(p+q) by omega),
      show 0 ≤ 2*(p-q)*(p+q)*w by positivity]
  have u : 30*q < 2*q*(9-l)+p*h+q*j := by
    apply lt_of_mul_lt_mul_left _ pq.le
    unfold L at s
    linarith only [mul_lt_mul_of_pos_left s pos,
      mul_le_mul_of_nonneg_right low (show 0 ≤ 9-l by omega),
      show 0 ≤ (p^2+q^2)*j by positivity,
      show 60*q^2 ≤ 18*p^2+21*p*(p+q) by nlinarith]
  unfold gap at c
  unfold cost
  linarith only [mul_lt_mul_of_pos_right u (show 0 < p+q by omega),c,
    show 0 ≤ 2*(p-q)*(p+q)*w by positivity]

def lower (p q h j w : ℤ) :=
  (15*p*q+9*q^2+(p^2-2*q^2)*h+3*p*q*j+2*(p^2+q^2)*w)*(p-q)+24*q^3

lemma weighted (d : Deficit p q h j l w) (hb : cost p q h j l ≤ B*(p+q)) :
    lower p q h j w < p*(p-q)*B := by
  have pq := d.pos
  have pp := d.larger
  have hp := pq.trans pp
  have c := mul_pos (show 0 < p^2+q^2 by positivity) d.drop
  have e := mul_le_mul_of_nonneg_left hb (show 0 ≤ p*(p-q) by
    exact mul_nonneg hp.le (by omega))
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ p+q by omega)
  unfold lower
  unfold gap at c
  unfold cost at e
  linarith only [c,e]

lemma limits (d : Deficit p q h j l w) (hb : cost p q h j l ≤ B*(p+q)) :
    15*p*q+9*q^2+(p^2-2*q^2)*h+2*(p^2+q^2)*w < p*B := by
  have h₀ := d.pos
  have h₁ := d.larger
  have h₂ := d.right
  have h₃ := h₀.trans h₁
  have h₄ : 0 < p-q := by omega
  apply lt_of_mul_lt_mul_right _ h₄.le
  have e := weighted d hb
  unfold lower at e
  linarith only [e, show 0 ≤ 3*p*q*j*(p-q) by positivity, show 0 < q^3 by positivity]


lemma no_deletion (d : Deficit p q 0 j l w) : l+j ≤ 1 := by
  obtain ⟨pq,pp,_,_,hw,_,dg⟩ := d
  by_contra! h
  have p0 := pq.trans pp
  have h₁ : 2 ≤ l+j := by omega
  have h₂ : 0 ≤ p-q := by omega
  unfold gap at dg
  linarith only [dg,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*(p-q)*p by positivity),
    show 0 ≤ (p-q)*(p+q)*w by positivity,
    show 0 < p^2+8*p*q+15*q^2 by positivity]

lemma bounds (d : Deficit p q h j l w) (hb : cost p q h j l ≤ B*(p+q)) :
    15*q < B ∧ (p+q)^2 + 4*p*q ≤ B*(p+q) := by
  have hq := d.pos
  have pp := d.larger
  have hp := hq.trans pp
  have hw := d.extra
  have hj := d.right
  have hh := d.left
  have t : 0 < p+q := by omega
  by_cases a : p^2 ≤ 2*q^2
  · have m : 30*q < B := lt_of_mul_lt_mul_right ((near_half d a).trans_le hb) t.le
    have low : 2*p ≤ 3*q := by nlinarith
    exact ⟨by omega,by nlinarith [mul_lt_mul_of_pos_right m t]⟩
  have z : 0 ≤ p^2-2*q^2 := by omega
  have h₁ := limits d hb
  have h₂ : 0 ≤ 2*(p^2+q^2)*w := by positivity
  refine ⟨lt_of_mul_lt_mul_left ?_ hp.le,?_⟩
  · linarith only [h₁,h₂,mul_nonneg z hh,sq_nonneg q]
  by_cases he : h=0
  · subst h
    have h₃ := mul_le_mul_of_nonneg_left (no_deletion d)
      (show 0 ≤ 2*(p^2+q^2) by positivity)
    unfold cost at hb
    linarith only [hb,h₃,show 0 ≤ 3*q*j*(p+q) by positivity]
  · have m : p+15*q < B := by
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (by omega : 1 ≤ h) z,sq_nonneg q]
    nlinarith [mul_lt_mul_of_pos_right m t]

/-- A necessary test for the selected-triple formulation. -/
theorem selected (d : Deficit p q h j l w) (hb : cost p q h j l ≤ 87*(p+q)) :
    q ≤ 5 ∧ p+q ≤ 83 := by
  obtain ⟨a,b⟩ := bounds d hb
  have hq := d.pos
  have hp := d.larger
  constructor
  · omega
  by_contra! hh
  have low : p+q-1 ≤ p*q := by nlinarith
  nlinarith [show 84 ≤ p+q by omega]

lemma one (d : Deficit p q h j l w) (hb : cost p q h j l ≤ budget p q l w*(p+q)) :
    q=1 := by
  have hq := d.pos
  have hp := d.larger
  have p₀ := hq.trans hp
  have top : budget p q l w ≤ 36 := by unfold budget; split_ifs <;> omega
  obtain ⟨e,_⟩ := bounds d hb
  by_cases a : w=0
  · have : budget p q l w ≤ 30 := by simp [budget,a]; split_ifs <;> omega
    omega
  have q2 : q=1 ∨ q=2 := by omega
  rcases q2 with t | t
  · exact t
  subst q
  have h₀ := limits d hb
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ w by have := d.extra; omega)
    (show 0 ≤ 2*(p^2+2^2) by positivity)
  have h₂ : 0 ≤ p^2-2*2^2 := by nlinarith [show 3 ≤ p by omega]
  nlinarith [mul_nonneg h₂ d.left, mul_le_mul_of_nonneg_left top p₀.le,show 3 ≤ p by omega]

def exceptions : Finset ℤ := {3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,22}

lemma large (d : Deficit p 1 h j l w) (hb : cost p 1 h j l ≤ budget p 1 l w*(p+1))
    (big : 21 ≤ p) : p=22 := by
  have p₀ : 0 < p := by omega
  have top : budget p 1 l w ≤ 36 := by unfold budget; split_ifs <;> omega
  have h₁ := limits d hb
  have z : 0 ≤ p^2-2*1^2 := by nlinarith
  have h₂ := d.extra
  have hw : w=0 := by
    by_contra hn
    linarith only [p₀,h₁,mul_nonneg z d.left,mul_le_mul_of_nonneg_left top p₀.le,
      mul_le_mul_of_nonneg_left (show 1 ≤ w by omega) (show 0 ≤ 2*(p^2+1^2) by positivity),
      show 21*p ≤ p^2 by nlinarith]
  have hh : h=0 := by
    have := d.left
    by_contra hn
    subst w
    linarith only [h₁,mul_le_mul_of_nonneg_left top p₀.le,
      mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) z,
      show 21*p ≤ p^2 by nlinarith]
  subst h w
  have hm := no_deletion d
  have hj := d.right
  have h₃ := (bounds d hb).2
  have sub : budget p 1 l 0 ≤ 30 := by simp [budget]; split_ifs <;> omega
  have m : l+j=1 := by
    by_contra hn
    have lo := mul_nonpos_of_nonpos_of_nonneg (by omega : l+0+j ≤ 0)
      (show 0 ≤ 2*(p^2+1^2) by positivity)
    unfold cost at hb
    linarith only [lo,hb,mul_le_mul_of_nonneg_right sub (by omega : 0 ≤ p+1),
      show 30*(p+1) < 3*(p+1)^2 by nlinarith,
      show 0 ≤ j*(p+1) by positivity]
  have i : p+4+3*j < budget p 1 l 0 := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ p+1 by omega)
    unfold cost at hb
    rw [add_zero,m] at hb
    linarith
  by_cases odd : Odd p
  · simp [budget,odd] at i
    split_ifs at i <;> omega
  · simp [budget,odd] at i
    rw [Int.not_odd_iff_even] at odd
    obtain ⟨k,hk⟩ := odd
    split_ifs at i <;> omega

/-- Only the 17 listed fractions can have a strict deficit under
the indicated geometric budgets. -/
theorem necessary (d : Deficit p q h j l w)
    (hb : cost p q h j l ≤ budget p q l w*(p+q)) :
    q=1 ∧ p ∈ exceptions := by
  have hq := one d hb
  subst q
  refine ⟨rfl,?_⟩
  by_cases big : 21 ≤ p
  · rw [large d hb big]
    decide
  obtain ⟨_,lt,h₁,h₂,h₃,h₄,h₅⟩ := d
  have cases : p=2 ∨ p=9 ∨ p=11 ∨ p ∈ exceptions := by
    simp [exceptions]
    omega
  rcases cases with hp|hp|hp|hp
  · subst p
    norm_num [gap,cost,budget,Int.odd_iff] at h₅ hb
    split_ifs at hb <;> omega
  · subst p
    norm_num [gap,cost,budget,Int.odd_iff] at h₅ hb
    split_ifs at hb <;> by_cases he : h=0 <;> omega
  · subst p
    norm_num [gap,cost,budget,Int.odd_iff] at h₅ hb
    split_ifs at hb <;> first | omega | by_cases he : h = 0 <;> omega
  · exact hp


/-- Relate the two integer budget conventions. -/
theorem geometric_budget {g W u v : ℕ}
    (b : Counts.Budget g W l (Odd p ∧ Odd q) u v) :
    (2:ℤ)*v ≤ budget p q l W * g := by
  have e : (Counts.bound W l (Odd p ∧ Odd q):ℤ) = budget p q l W := by
    simp [Counts.bound,budget]
  rw [← e]
  exact_mod_cast (Counts.sharp b).2

/-- For a given p each row specifies l, h, j and the available
coefficient for additional rich ordered pairs. The nine-point
smooth construction supplies the rows for 17 and 19. -/
def choices (p : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if p=17 ∨ p=19 then (1,0,0,24)
  else if p=3 then (-3,0,0,27)
  else
    let l := if p≤5 then -1 else if 12≤p ∧ p≤18 then 1 else 0
    let h := if p=10 then 1 else 0
    let j := if p=10 ∨ p=20 ∨ p=22 then 1 else 0
    (l,h,j,(if Odd p then 9 else 12)+6*min 3 (3-l))

def valid (p : ℤ) : Prop :=
  let (l,h,j,b) := choices p
  0 < gap p 1 h j l 0 ∧
  (if p=3 then cost p 1 h j l = b*(p+1) else cost p 1 h j l < b*(p+1))

/-- This conclusion checks only the arithmetic of the constructions.
The exact constant at three and the realized geometries are separate. -/
theorem construction_cost (p : ℤ) (hp : p ∈ exceptions) : valid p := by
  simp only [exceptions,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [valid,choices,gap,cost,Int.odd_iff]

end GreenMixing.Screen
