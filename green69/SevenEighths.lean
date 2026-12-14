import ChordCounts

/-!
# The constant loss at seven eighths

The root-of-unity classification gives an absolute bound on the
oriented labels outside the conic. The last theorem uses the pair
accounting of the written argument. It does not formalize the limit
argument or the decomposition of a planar point set.
-/

open scoped Classical
noncomputable section
namespace GreenMixing.Cycles

/-- u and v count exclusive marks. s and w count a single possible
shared mark and an exterior center. The lines here are outside the
two-shared-mark pencils and the matches with just two other marks. -/
def charged (u v s w : ℕ) :=
  1 ≤ u ∧ 1 ≤ v ∧ s ≤ 1 ∧ w ≤ 1 ∧ u+s ≤ 3 ∧ v+s ≤ 3 ∧
  u+v+s+w ≤ 5 ∧ (2 ≤ u+s ∨ 2 ≤ v+s) ∧ (w=1 → u=v)

def internal (n : ℕ) := if n=3 then 6 else 0
def costAt (u v s w : ℕ) :=
  (u+v+s+w)*(u+v+s+w-1) - (internal (u+s)+internal (v+s))
def labelsAt (u v s : ℕ) :=
  (if 2 ≤ u+s then v else 0) + (if 2 ≤ v+s then u else 0)

lemma charge (u v s w : ℕ) (h : charged u v s w) :
    costAt u v s w ≤ 6*labelsAt u v s := by
  let z := u+v+s+w
  have bound : z ≤ 5 := h.2.2.2.2.2.2.1
  change z*(z-1)-(internal (u+s)+internal (v+s)) ≤ 6*labelsAt u v s
  unfold charged at h
  have eq : z=u+v+s+w := rfl
  interval_cases z <;> norm_num [internal,labelsAt] <;> split_ifs <;> omega

/-- Two exclusive marks of each kind with a shared point. -/
lemma pentagon_charge : costAt 2 2 1 0 = 8 ∧ labelsAt 2 2 1 = 4 := by decide

/-- R bounds the rich ordered pairs after including every counted line.
The internal term has a first-order loss of 24g. The conic contributes
at most 6(g−6) and the graph matches at most 18(g−3). Six pairs are
on the line of exterior centers. The last two terms depend on the
order of the coefficient. -/
structure Accounting (g R common extra : ℕ) : Prop where
  bound : ∃ I C P : ℕ, I+24*g ≤ 50*g^2 ∧ C+36 ≤ 6*g ∧ P+54 ≤ 18*g ∧
    R ≤ I+C+P+6+common+extra

lemma loss {g R common extra : ℕ} (h : Accounting g R common extra)
    (lo : common+extra ≤ 66) : R+18 ≤ 50*g^2 := by
  obtain ⟨I,C,P,hI,hC,hP,hR⟩ := h.bound
  omega

variable {m g R common extra : ℕ} {t : ℂ}

/-- For an order-six coefficient it suffices to count one orientation.
Each pentagon line uses two labels in that orientation. -/
theorem six_loss (A : Records) (six : t^3= -1)
    (ha : ∀ i ∈ A, Label m t i.1 i.2.1 i.2.2)
    (q : Accounting g R common extra)
    (hs : common ≤ 18) (he : extra ≤ 4*A.card) : R+18 ≤ 50*g^2 := by
  have h := twelve A six ha
  exact loss q (by omega)

/-- Otherwise, after excluding order thirty, at most three labels in
each orientation occur off the conic and the two-shared-mark lines. -/
theorem other_loss (A B : Records) (e : t^15≠ -1)
    (ha : ∀ i ∈ A, Label m t i.1 i.2.1 i.2.2 ∧ ¬PairOfCommon i.1 i.2.1 i.2.2)
    (hb : ∀ i ∈ B, Label m t⁻¹ i.1 i.2.1 i.2.2 ∧ ¬PairOfCommon i.1 i.2.1 i.2.2)
    (q : Accounting g R common extra)
    (hs : common ≤ 30) (he : extra ≤ 6*(A.card+B.card)) : R+18 ≤ 50*g^2 := by
  have h := three_labels A e ha
  have k : (t⁻¹)^15≠ -1 := by
    rw [inv_pow]
    intro h
    exact e (by simpa using congrArg Inv.inv h)
  have j := three_labels B k hb
  exact loss q (by omega)

end GreenMixing.Cycles
end
