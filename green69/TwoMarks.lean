import Recurrent

/-!
# Only four fifths can save two marks

An integer consequence of the rich ordered pair exclusion. The geometric
hypotheses are in GreenMixing.Screen.possible. The arithmetic assertion
works at any large size to which that exclusion applies.
-/

namespace GreenMixing.Screen

open Finset

theorem limits_of_drop : ∀ p ∈ exceptions, ∀ z ∈ spectrum p,
    0 ≤ slack p 1 (z + 2*(p+1)) ∧
    (slack p 1 (z + (p+1)) < 0 ↔ p=4 ∧ z= -8) := by
  decide +kernel

theorem overall {p q b z : ℤ} {small : Bool}
    (hq : 0 < q) (hp : q < p) (e : lattice p q b z)
    (u : slack p q z < 0 → possible small p q z) :
    baseline p q b ≤ z + 2*(p+q) ∧
      (z + (p+q) < baseline p q b ↔ p=4 ∧ q=1 ∧ z= -8) := by
  have pos : 0 < p+q := by omega
  by_cases d : slack p q z < 0
  · have c := u d
    obtain ⟨h,j,l,w,o,rfl,D,B,H,_⟩ := c
    obtain ⟨rfl,a,v⟩ := survivors D B H
    have U := limits_of_drop p a _ v
    have k (t : ℤ) : lattice p 1 b (excess p h j l w + t*(p+1)) := by
      obtain ⟨r,hr⟩ := e
      refine ⟨r+t,?_⟩
      unfold excess
      linarith only [hr]
    have k' := k 1
    rw [one_mul] at k'
    refine ⟨(baseline_le hq hp (k 2)).mpr U.1,?_⟩
    unfold excess at k' U
    rw [← not_le,(baseline_le hq hp k'),not_le,U.2]
    simp
  have w := (baseline_le hq hp e).mpr (le_of_not_gt d)
  refine ⟨by omega,iff_of_false (by omega) ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact d (by decide)

theorem double_drop :
    baseline 4 1 2 = 2 ∧ answer true 4 1 2 = -8 ∧ answer false 4 1 2 = -8 := by
  decide +kernel

theorem thirteen : baseline 13 1 0 = 14 ∧ answer true 13 1 0 = 14 ∧
    answer false 13 1 0 = 14 := by
  decide +kernel

end GreenMixing.Screen
