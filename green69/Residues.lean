import Recurrent
import RationalLimit
import Halves

/-! # The integer lower limit at every residue

The main theorem GreenMixing.Screen.rational_residue is conditional on
the geometric estimates and existence of examples in Geometry. It gives
the exact liminf for each rational slope in each residue class. -/

noncomputable section

open Filter

namespace GreenMixing.Screen

open GreenLimit (line common clears Slope)

variable {p q b z m l : ℤ}

/-- The two alternatives for the nine common points. The generic grid
has an absolute penalty of at most 71. The five-line theorem reduces
this to 47 in one progression. -/
def enough (p q m l : ℤ) : Prop :=
  clears p q m l (common m l - 71) ∨
    (20 ∣ m ∧ 13 ∣ l ∧ Odd l ∧ clears p q m l (common m l - 47))

lemma grid (a : Slope p q) (e : line p q m l = z)
    (big : 71*(p+q)^2 ≤ m+l-9) (rs : 0 ≤ slack p q z)
    (tie : slack p q z = 0 → p=13 → q=1 → False) : enough p q m l := by
  left
  unfold clears
  change 0 ≤ GreenLimit.err p q z at rs
  rcases lt_or_eq_of_le rs with d|d
  · have lo := mul_le_mul_of_nonneg_right (show 1 ≤ GreenLimit.err p q z by omega)
      (show 0 ≤ m+l-9 by nlinarith [sq_nonneg (p+q)])
    linarith only [GreenLimit.identity e,lo,big,sq_nonneg z,sq_nonneg (9*(p+q)-z)]
  have te := GreenLimit.identity e
  rw [← d] at te
  have hc := GreenLimit.tie_cost a d.symm (fun h => tie d.symm h.1 h.2)
  have f : 71 ≤ GreenLimit.penalty z := by unfold GreenLimit.penalty; split <;> decide
  linarith only [te,hc,mul_le_mul_of_nonneg_right f (sq_nonneg (p+q))]

lemma five_lines (v : ℤ) :
    let i := Fourteen.index v
    enough 13 1 (13*i+1) (i+8) := by
  obtain ⟨a,c,d,_⟩ := Fourteen.progression v
  right
  refine ⟨a,c,d,?_⟩
  unfold clears common
  linarith only [(Fourteen.balance (Fourteen.index v) 1 1 le_rfl le_rfl).2]

theorem grid_sizes (a : Slope p q) (lo : 0 ≤ b) (hi : b < p+q)
    (K : ℤ) (N : ℕ) :
    ∃ (i : ℕ) (m l : ℤ), N ≤ i ∧ K ≤ l ∧ l ≤ m ∧
      size p q b i = m+l-9 ∧ (p+q)*m - p*size p q b i = baseline p q b ∧
      enough p q m l := by
  have hp := a.gap
  have hq := a.pos
  have t : 0 < p+q := by omega
  have E := baseline_slot p q b
  have rs := (baseline_le hq hp E).mp le_rfl
  by_cases tie : slack p q (baseline p q b) = 0 ∧ p=13 ∧ q=1
  · obtain ⟨e,rfl,rfl⟩ := tie
    have eq : baseline 13 1 b = 14 := by unfold slack at e; omega
    rw [eq] at E ⊢
    unfold lattice at E
    have zero : b=0 := by omega
    let u := Fourteen.index (N+max K 0)
    have big : (N:ℤ) ≤ u ∧ K ≤ u ∧ 1 ≤ u := by unfold u Fourteen.index; omega
    refine ⟨u.toNat,13*u+1,u+8,?_,?_,?_,?_,?_,five_lines _⟩ <;>
      first | omega | unfold size; omega
  obtain ⟨u,eu⟩ := E
  let i := (max (N:ℤ) (max (71*(p+q)^2) (max (K-b-9+u) (b+9-2*u)))).toNat
  have big : (N:ℤ) ≤ i ∧ 71*(p+q)^2 ≤ (i:ℤ) ∧ K-b-9+u ≤ (i:ℤ) ∧
      b+9-2*u ≤ (i:ℤ) := by unfold i; omega
  let m := p*i+u
  let l := q*i+b+9-u
  have sz : size p q b i=m+l-9 := by unfold m l size; ring
  have hit : line p q m l = baseline p q b := by unfold line m l; linarith only [eu]
  have step (x : ℤ) (h : 0 < x) : (i:ℤ) ≤ x*i := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) (Int.natCast_nonneg i)
  refine ⟨i,m,l,by omega,?_,?_,sz,?_,grid a hit ?_ rs (fun e h g => tie ⟨e,h,g⟩)⟩
  · unfold l
    linarith [step q hq]
  · unfold m l
    linarith [step (p-q) (sub_pos.mpr hp)]
  · unfold m size
    linarith only [eu]
  · rw [← sz]
    unfold size
    linarith [step _ t]

end GreenMixing.Screen
end

noncomputable section
open Filter

namespace GreenMixing.Screen

variable {small : Bool} {p q b z h j l w B : ℤ} {M : ℕ → ℤ}

/-- Ordered pairs supplied, up to a bounded loss T, by the edited
groups of sizes p*g and g. A negative T is a guaranteed gain. -/
def supplied (p h j B T g : ℤ) :=
  (p^2+1)*g^2 + (B-3*(p+1+p*h+j))*g - T

def required (p h j l B T g : ℤ) :=
  (p^2+1)*((p+1)*g-(l+h+j))^2 ≤ (p+1)^2 * supplied p h j B T g

def Family (p b : ℤ) (M : ℕ → ℤ) (h j l w B : ℤ) :=
  ∃ T : ℤ, (p=3 → excess p h j l w= -9 → l+h+j= -3 ∧ T ≤ -30) ∧
    ∀ K : ℤ, ∃ g : ℤ, K ≤ g ∧
      ∀ i : ℕ, size p 1 b i = (p+1)*g-(l+h+j) → required p h j l B T g →
        M i ≤ p*g-h+w

theorem sufficient (hp : 1 < p) (e : lattice p 1 b z)
    (u : validPlan p z (h,j,l,w,B)) (f : Family p b M h j l w B) :
    ∃ᶠ i in atTop, value p 1 b M i ≤ z := by
  obtain ⟨eq,_,budget⟩ := u
  obtain ⟨T,eqcase,F⟩ := f
  obtain ⟨r,H⟩ := e
  have E := eq
  unfold excess at E
  let L := l+h+j
  let k := L+b-h+w-r
  have ky : (p+1)*k=L+b := by unfold k L; linarith only [E,H]
  let R := (p+1)^2*T + (p^2+1)*L^2
  apply frequently_atTop.2
  intro N
  obtain ⟨g,G,y⟩ := F (max R (max 0 (k+N)))
  have s : 0 ≤ g ∧ R ≤ g ∧ k+(N:ℤ) ≤ g := by omega
  let i := (g-k).toNat
  have iv : (i:ℤ)=g-k := by unfold i; omega
  have isz : size p 1 b i=(p+1)*g-(l+h+j) := by
    unfold size
    rw [iv]
    unfold L at ky
    linarith only [ky]
  have budget' : R ≤ (p+1)*(B*(p+1)-cost p 1 h j l)*g := by
    rcases budget with strict|⟨rfl,rfl,v⟩
    · have a : 1 ≤ (p+1)*(B*(p+1)-cost p 1 h j l) :=
        one_le_mul_of_one_le_of_one_le (by omega) (by omega)
      exact s.2.1.trans (by simpa using mul_le_mul_of_nonneg_right a s.1)
    rw [v,sub_self,mul_zero,zero_mul]
    obtain ⟨et,d⟩ := eqcase rfl eq
    unfold R L
    rw [et]
    linarith
  have rq : required p h j l B T g := by
    unfold required supplied
    unfold R L cost at budget'
    linarith only [budget']
  refine ⟨i,by omega,?_⟩
  have C := y i isz rq
  unfold value
  rw [isz]
  linarith only [E,mul_le_mul_of_nonneg_left C (show 0 ≤ p+1 by omega)]

/-- The remaining geometric hypotheses. No limiting or rounding formula
is assumed. A capacity of four or five uses small=true, and a capacity
of at least six uses small=false. -/
structure Geometry (small : Bool) (p q b : ℤ) (M : ℕ → ℤ) : Prop where
  reduction : ∀ᶠ i in atTop, slack p q (value p q b M i) < 0 →
    possible small p q (value p q b M i)
  full : ∃ K : ℤ, ∀ (i : ℕ) (m l : ℤ), K ≤ l → l ≤ m →
    size p q b i=m+l-9 → enough p q m l → M i ≤ m
  edited : q=1 → available small p → ∀ h j l w B, (h,j,l,w,B) ∈ recipes small p →
    Family p b M h j l w B

lemma of_geometry (a : GreenLimit.Slope p q) (lo : 0 ≤ b) (hi : b < p+q)
    (g : Geometry small p q b M) : Input small p q b M := by
  refine ⟨g.reduction,?_,?_⟩
  · obtain ⟨K,F⟩ := g.full
    apply frequently_atTop.2
    intro N
    obtain ⟨i,m,l,hN,k,e,sz,hs,h⟩ := grid_sizes a lo hi K N
    have d := F i m l k e sz h
    refine ⟨i,hN,?_⟩
    unfold value
    rw [← hs]
    linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ p+q by linarith [a.pos,a.gap])]
  rintro rfl ha ⟨h,j,l,w,B⟩ hr z e u
  exact sufficient a.gap e u (g.edited rfl ha h j l w B hr)

/-- Exact lower limit along a fixed residue, conditional on Geometry. -/
theorem rational_residue (a : GreenLimit.Slope p q) (lo : 0 ≤ b) (hi : b < p+q)
    (g : Geometry small p q b M) :
    liminf (fun i : ℕ => (M i:ℝ)-(p:ℝ)/(p+q)*size p q b i) atTop =
      (answer small p q b:ℝ)/(p+q) :=
  residue_limit a.pos a.gap (of_geometry a lo hi g)

end GreenMixing.Screen
end
