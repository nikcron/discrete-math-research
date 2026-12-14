import Mathlib

/-!
# Fourteen equal parts in the inverse orchard problem

Algebraic checks for the pair of elliptic curves with common marks of
orders ten and thirteen. The Galois and elliptic curve arguments are
given in the accompanying paper. Here the Frobenius calculation needs
only a point count and an elementary calculation in exponent eight.
-/

namespace GreenMixing.Fourteen

section Halving

variable {K : Type*} [CommRing K]

/-- For e₁=x−a², e₂=x−b² and e₃=x−c², a line cutting the cubic
y²=∏(z−eᵢ) at the point opposite (x,−abc) and twice at a half. -/
theorem half (x a b c : K) :
    let u := x+a*b+a*c+b*c
    let v := -(a+b)*(a+c)*(b+c)
    let L := fun z => a*b*c-(a+b+c)*(z-x)
    L x = a*b*c ∧ L u = v ∧
    ∀ z, (z-(x-a^2))*(z-(x-b^2))*(z-(x-c^2))-L z^2=(z-x)*(z-u)^2 := by
  dsimp
  exact ⟨by ring,by ring,fun z => by ring⟩

end Halving

open Finset

/-- Monic model at the prime above 19 given by d = 2.
There is one more point at infinity. -/
theorem count19 :
    ((univ : Finset (ZMod 19 × ZMod 19)).filter
      fun t => t.2^2=t.1^3+5*t.1^2+5*t.1+4).card = 19 := by
  decide +kernel

theorem nonsingular19 :
    ∀ x : ZMod 19, x^3+5*x^2+5*x+4 = 0 → 3*x^2+10*x+5 ≠ 0 := by
  decide +kernel

section Action

variable {M : Type*} [AddCommGroup M] {F : M →+ M} {z : M}

lemma frobenius_plus (level : ∀ w : M, (8:ℤ) • w = 0)
    (red : ∀ w, ∃ t, F w = w+(2:ℤ) • t) (prim : (4:ℤ) • z ≠ 0)
    (sq : F (F z) = (-19:ℤ) • z) (w : M) (h : F z = z + (4:ℤ) • w) : False := by
  obtain ⟨v,hv⟩ := red w
  rw [h,map_add,map_zsmul,h,hv] at sq
  apply prim
  calc
    (4:ℤ) • z =
      z + (4:ℤ) • w + (4:ℤ) • (w+(2:ℤ) • v) - (-19:ℤ) • z -
        (8:ℤ) • w - (8:ℤ) • v - (2:ℤ) • ((8:ℤ) • z) := by module
    _ = 0 := by rw [sq,level,level,level]; simp

/-- A primitive vector cannot be an eigenvector modulo four. -/
theorem no_four (level : ∀ w : M, (8:ℤ) • w = 0)
    (red : ∀ w, ∃ t, F w = w+(2:ℤ) • t) (prim : (4:ℤ) • z ≠ 0)
    (sq : F (F z) = (-19:ℤ) • z) (w : M) :
    F z ≠ z + (4:ℤ) • w ∧ F z ≠ -z + (4:ℤ) • w := by
  refine ⟨frobenius_plus level red prim sq w,?_⟩
  intro h
  apply frobenius_plus (F:= -F) level _ prim _ (-w)
  · simp [h,add_comm]
  · intro y
    obtain ⟨t,e⟩ := red y
    refine ⟨-(t+y),?_⟩
    rw [AddMonoidHom.neg_apply,e]
    module
  · simpa using sq

end Action

section Tie

variable (v : ℤ)

def index := 83+260*v

theorem progression :
    20 ∣ 13*index v+1 ∧ 13 ∣ index v+8 ∧ Odd (index v+8) ∧
    (13*index v+1)+(index v+8)-9=14*index v := by
  unfold index
  rw [Int.odd_iff]
  omega

/-- The extra 24 ordered pairs leave a surplus of at least eighteen. -/
theorem balance (u a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let m := 13*u+1
    let l := u+8
    let R := m^2+l^2 - 3*(m+l) + 2*a + 2*b - 48 + 24
    R = 170*u^2+14+2*a+2*b ∧ 170*u^2+18 ≤ R := by
  dsimp
  constructor
  · ring
  linarith

end Tie
end GreenMixing.Fourteen
