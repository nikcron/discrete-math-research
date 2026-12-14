import RationalScreen

/-!
# Four or five points per line

Arithmetic component of the small-cap theorem.  The hypotheses are
the necessary inequalities obtained from the two cubic groups.
The only additional survivor is the equality case at 7/8.
-/

namespace GreenMixing.Screen

def lowFractions : Finset ℤ := {4,8,12,13,14,16,20}

def moving (p : ℤ) := if 4 ∣ p then (12:ℤ) else 6

/-- All cases other than the two nodal cubics with their common conic.
The ceiling of 18 uses absence of deletions on the larger side, and
absence of other marks of the first cubic. -/
def ordinary (p h j l w : ℤ) : Prop :=
  cost p 1 h j l ≤ 24*(p+1) ∧
  (w=0 → h=0 → cost p 1 h j l ≤ 18*(p+1))

/-- The parameter o counts marked exterior centers realizing a match.
The last clause records the conflict with six marks on the flex line. -/
def conicCase (p h j l w o : ℤ) : Prop :=
  cost p 1 h j l ≤ (6*o + moving p + (if w=0 then 0 else 6))*(p+1) ∧
  0 ≤ o ∧ o ≤ 3 ∧ l+o ≤ 3 ∧ (o=3 → -1 ≤ l → h=0 → ¬ 3 ∣ p)

variable {p q h j l w o : ℤ}

/-- The non-conic alternatives leave only three possible numerators. -/
theorem ordinary_only (d : Deficit p 1 h j l w) (old : p ∈ exceptions)
    (b : ordinary p h j l w) : p=4 ∨ p=12 ∨ p=13 := by
  obtain ⟨_,_,hh,hj,hw,hl,hg⟩ := d
  simp only [exceptions,Finset.mem_insert,Finset.mem_singleton] at old
  rcases old with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [gap,cost,ordinary] at b hg ⊢ <;> by_cases he : h=0 <;> omega

/-- For the remaining numerators, the common conic and the centered
projections have to supply every term of a budget of 24. -/
theorem last_case (d : Deficit p 1 h j l w) (old : p ∈ exceptions)
    (b : conicCase p h j l w o) (other : p ∉ lowFractions) :
    p=7 ∧ h=0 ∧ j=0 ∧ l=0 ∧ w=0 ∧ o=3 ∧ cost p 1 h j l=24*(p+1) := by
  obtain ⟨_,_,hh,hj,hw,hl,hg⟩ := d
  simp only [exceptions,Finset.mem_insert,Finset.mem_singleton] at old
  rcases old with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [lowFractions] at other <;>
    norm_num [conicCase,moving,gap,cost] at hg b ⊢ <;> split_ifs at b <;>
    first | omega | by_cases he : h=0 <;> by_cases hw₀ : w=0 <;> omega

theorem small_caps (d : Deficit p q h j l w)
    (hb : cost p q h j l ≤ budget p q l w*(p+q))
    (lim : q=1 → ordinary p h j l w ∨ conicCase p h j l w o)
    (equal : p=7 → q=1 → h=0 → j=0 → l=0 → w=0 → o=3 → False) :
    q=1 ∧ p ∈ lowFractions := by
  obtain ⟨rfl,old⟩ := necessary d hb
  refine ⟨rfl,?_⟩
  rcases lim rfl with b|b
  · rcases ordinary_only d old b with rfl|rfl|rfl <;> decide
  by_contra hn
  obtain ⟨hp,a,e,t,u,v,_⟩ := last_case d old b hn
  exact equal hp rfl a e t u v

def fourChoices (p : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let r := if p=4 then 4 else if p=12 ∨ p=13 ∨ p=16 then 2 else 3
  let j := if p=14 ∨ p=20 then 1 else 0
  let c := if p=12 then 1 else min 3 r
  (r,j,c,moving p + 6*c)

def fourWorks (p : ℤ) : Prop :=
  let (r,j,c,B) := fourChoices p
  1 ≤ c ∧ c ≤ r ∧ c ≤ 3 ∧ (3 ∣ p → c=1) ∧
    0 < gap p 1 0 j (3-r) 0 ∧ cost p 1 0 j (3-r) < B*(p+1)

/-- The seven constructions at cap four all have strict slack. -/
theorem four_examples (p : ℤ) (hp : p ∈ lowFractions) : fourWorks p := by
  simp only [lowFractions,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [fourWorks,fourChoices,moving,gap,cost, min_def]

end GreenMixing.Screen
