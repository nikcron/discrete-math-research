import TripleProfile
import ProfileFromGreen

/-! # Sharp simultaneous Green 69 guarantees using the verified input -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

/-- For any prescribed density and line cap, one family meets the sharp
point and triple bounds simultaneously. Each supporting line counted in
the final term has all of its ambient points on a single chosen component.
For the individual statement see carried_full. -/
theorem whole_profile (k r : ℕ) (kp : 0 < k) (rp : 0 < r)
    {δ ε : ℝ} (p : 0 < δ) (u : δ < 1) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card →
      ∃ V : Traces, V.card ≤ r ∧ (∀ X ∈ V, Arc A X) ∧
        (guarantee r δ-ε)*A.card ≤ ((V.biUnion id).card:ℝ) ∧
        (guarantee r δ-ε)*A.card ≤ ∑ X ∈ V, mass A T V X ∧
        (beta r δ-ε)*(A.card:ℝ)^2 ≤ (carried A T V).card :=
  one_family (supplied kp) p u rp ep

end GreenProfile
end
