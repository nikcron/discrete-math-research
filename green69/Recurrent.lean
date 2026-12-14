import SmallCaps

/-!
# Recurrent discrepancies for rich ordered pairs

The input is the integer screen from GreenMixing.Screen together with
the improved bound of 33 for odd p when the smaller part is a single
unit. The geometric and torsion arguments establishing the input are
given separately. The integer z measures the excess over the principal
term, multiplied by the denominator.
-/

namespace GreenMixing.Screen

def excess (p h j l w : ℤ) := p*(l+h+j) - (p+1)*h + (p+1)*w

def spectrum (p : ℤ) : Finset ℤ :=
  if p=3 then {-9,-8,-7}
  else if p=4 then {-8,-7,-5,-4,-3}
  else if p=5 then {-5,-1}
  else if p=6 then {-1,0,1}
  else if p=7 ∨ p=8 then {0}
  else if p=10 then {9}
  else {p}

variable {p q h j l w z o : ℤ}

set_option maxHeartbeats 3000000 in
theorem survivors (d : Deficit p q h j l w)
    (hb : cost p q h j l ≤ budget p q l w*(p+q))
    (odd : q=1 → Odd p → cost p 1 h j l ≤ 33*(p+1)) :
    q=1 ∧ p ∈ exceptions ∧ excess p h j l w ∈ spectrum p := by
  obtain ⟨rfl,hp⟩ := necessary d hb
  refine ⟨rfl,hp,?_⟩
  have hi := odd rfl
  obtain ⟨_,_,hh,hj,hw,hl,hg⟩ := d
  simp only [exceptions,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [gap,cost,excess,spectrum,budget,Int.odd_iff] at hi hg hb ⊢ <;>
    split_ifs at hb <;> first | omega | by_cases h₁ : h=0 <;> omega
end GreenMixing.Screen

namespace GreenMixing.Screen

/-- A plan records (h,j,l,w,B). B is the available linear coefficient. -/
abbrev Plan := ℤ × ℤ × ℤ × ℤ × ℤ

def edits : Finset (ℤ × Plan) :=
  {(3,0,0,-4,1,33), (3,1,0,-2,0,27),
   (4,0,0,-2,0,30), (4,0,0,-3,1,36), (4,1,0,-1,0,30),
   (4,0,0,-2,1,36), (5,1,0,0,0,27),
   (6,1,0,0,0,30), (6,0,0,-1,1,36)}

def basePlan (small : Bool) (p : ℤ) : Plan :=
  if small then
    let (r,j,_,B) := fourChoices p
    (0,j,3-r,0,B)
  else
    let (l,h,j,B) := choices p
    (h,j,l,0,B)

def available (small : Bool) (p : ℤ) :=
  if small then p ∈ lowFractions else p ∈ exceptions

def recipes (small : Bool) (p : ℤ) : Finset Plan :=
  insert (basePlan small p)
    ((edits.filter fun r => r.1=p ∧ (small=false ∨ p=4)).image Prod.snd)

def validPlan (p z : ℤ) (r : Plan) : Prop :=
  let (h,j,l,w,B) := r
  excess p h j l w = z ∧ 0 < gap p 1 h j l w ∧
    (cost p 1 h j l < B*(p+1) ∨ (p=3 ∧ z= -9 ∧ cost p 1 h j l = B*(p+1)))

instance (p z : ℤ) (r : Plan) : Decidable (validPlan p z r) := by
  unfold validPlan
  dsimp only
  infer_instance

/-- The extra plans need only the two nodal families with three centers. -/
theorem edit_bounds :
    ∀ r ∈ edits, let (p,h,j,l,w,B) := r
      3 ≤ p ∧ p ≤ 6 ∧ 0 ≤ h ∧ h ≤ 1 ∧ j = 0 ∧ 0 ≤ w ∧ w ≤ 1 ∧
      3+w ≤ 3-l ∧ B = (if Odd p then 27 else 30)+6*w := by
  decide +kernel

/-- Every surviving value has a plan, including the three-to-one case
where the coefficient is tight and the separate constant term is needed. -/
theorem realization {small : Bool} {p z : ℤ} (ha : available small p) (hz : z ∈ spectrum p) :
    ∃ r ∈ recipes small p, validPlan p z r := by
  cases small
  · have all : ∀ a ∈ exceptions, ∀ b ∈ spectrum a,
        ∃ r ∈ recipes false a, validPlan a b r := by decide +kernel
    exact all p ha z hz
  · have all : ∀ a ∈ lowFractions, ∀ b ∈ spectrum a,
        ∃ r ∈ recipes true a, validPlan a b r := by decide +kernel
    exact all p ha z hz

end GreenMixing.Screen

noncomputable section

open Finset Filter

namespace GreenMixing.Screen

variable {small : Bool} {p q b z : ℤ}

def slack (p q z : ℤ) := 2*(p-q)*z-(3*(p-q)-12*q)*(p+q)

/-- Least lattice value above or at the unrounded threshold. -/
def baseline (p q b : ℤ) :=
  (p+q) * (-(slack p q (-p*b) / (2*(p-q)*(p+q)))) - p*b

def lattice (p q b z : ℤ) := p+q ∣ z+p*b

lemma baseline_slot (p q b : ℤ) : lattice p q b (baseline p q b) := by
  unfold lattice baseline
  rw [sub_add_cancel]
  exact dvd_mul_right ..

lemma baseline_le (hq : 0 < q) (hp : q < p) (e : lattice p q b z) :
    baseline p q b ≤ z ↔ 0 ≤ slack p q z := by
  obtain ⟨m,hm⟩ := e
  have t : 0 < p+q := by omega
  have d : 0 < 2*(p-q)*(p+q) := mul_pos (by omega) t
  rw [baseline,sub_le_iff_le_add,hm,mul_le_mul_iff_right₀ t,neg_le,
    Int.le_ediv_iff_mul_le d]
  rw [show z=(p+q)*m-p*b by omega]
  unfold slack
  constructor <;> intro k <;> linarith

instance (s : Bool) (a : ℤ) : Decidable (available s a) := by
  unfold available
  split <;> infer_instance
instance (p q b z : ℤ) : Decidable (lattice p q b z) := by
  unfold lattice
  infer_instance

def entries (small : Bool) (p q b : ℤ) :=
  insert (baseline p q b) ((spectrum p).filter fun z =>
    q=1 ∧ available small p ∧ lattice p q b z)

def answer (small : Bool) (p q b : ℤ) :=
  (entries small p q b).min' (by exact ⟨_,mem_insert_self ..⟩)

theorem answer_le : answer small p q b ≤ baseline p q b :=
  min'_le _ _ (mem_insert_self ..)

/-- Numerical information retained from the geometric bounds for a
strict drop. The last two hypotheses encode the small-cap alternatives
and the eighteen-pair exclusion. -/
def possible (small : Bool) (p q z : ℤ) : Prop :=
  ∃ h j l w o, z=p*(l+h+j)-(p+q)*h+(p+q)*w ∧
    Deficit p q h j l w ∧ cost p q h j l ≤ budget p q l w*(p+q) ∧
    (q=1 → Odd p → cost p 1 h j l ≤ 33*(p+1)) ∧
    (small=true → q=1 → ordinary p h j l w ∨ conicCase p h j l w o) ∧
    (small=true → p=7 → q=1 → h=0 → j=0 → l=0 → w=0 → o=3 → False)

theorem classified (u : possible small p q z) :
    q=1 ∧ available small p ∧ z ∈ spectrum p := by
  obtain ⟨h,j,l,w,o,rfl,D,B,H,C,X⟩ := u
  obtain ⟨rfl,t,v⟩ := survivors D B H
  refine ⟨rfl,?_,v⟩
  cases small
  · exact t
  exact (small_caps D B (C rfl) (X rfl)).2

theorem lower_slot (hq : 0 < q) (hp : q < p) (e : lattice p q b z)
    (u : slack p q z < 0 → possible small p q z) : answer small p q b ≤ z := by
  rcases le_or_gt 0 (slack p q z) with h|h
  · exact answer_le.trans ((baseline_le hq hp e).mpr h)
  obtain ⟨hs,ha,hm⟩ := classified (u h)
  exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hm,hs,ha,e⟩))

def size (p q b : ℤ) (i : ℕ) := (p+q)*i+b
def value (p q b : ℤ) (M : ℕ → ℤ) (i : ℕ) := (p+q)*M i - p*size p q b i

variable {M : ℕ → ℤ}

lemma slot_value {i : ℕ} : lattice p q b (value p q b M i) :=
  ⟨M i-p*i,by unfold value size; ring⟩

/-- M i denotes the least maximum number of marks on a cubic for
size (p+q)i+b. Geometry supplies the two-group reduction, arbitrarily
large baseline examples, and the indicated families from the papers. -/
structure Input (small : Bool) (p q b : ℤ) (M : ℕ → ℤ) : Prop where
  reduction : ∀ᶠ i in atTop, slack p q (value p q b M i) < 0 →
    possible small p q (value p q b M i)
  generic : ∃ᶠ i in atTop, value p q b M i ≤ baseline p q b
  examples : q=1 → available small p → ∀ r ∈ recipes small p,
    ∀ z, lattice p q b z → validPlan p z r → ∃ᶠ i in atTop, value p q b M i ≤ z

theorem eventual (hq : 0 < q) (hp : q < p) (g : Input small p q b M) :
    ∀ᶠ i in atTop, answer small p q b ≤ value p q b M i :=
  g.reduction.mono fun _ h => lower_slot hq hp slot_value h

theorem attained (hq : 0 < q) (hp : q < p) (g : Input small p q b M) :
    ∃ᶠ i in atTop, value p q b M i = answer small p q b := by
  have h : ∃ᶠ i in atTop, value p q b M i ≤ answer small p q b := by
    have e : answer small p q b ∈ entries small p q b := min'_mem ..
    rcases mem_insert.mp e with r|r
    · rw [r]
      exact g.generic
    obtain ⟨hz,t,ha,he⟩ := mem_filter.mp r
    obtain ⟨r,hr,v⟩ := realization ha hz
    exact g.examples t ha _ hr _ he v
  exact (h.and_eventually (eventual hq hp g)).mono fun _ e => le_antisymm e.1 e.2

theorem residue_limit (hq : 0 < q) (hp : q < p) (g : Input small p q b M) :
    liminf (fun i : ℕ => (M i:ℝ)-(p:ℝ)/(p+q)*size p q b i) atTop =
      (answer small p q b:ℝ)/(p+q) := by
  have pos := hq.trans hp
  have u : (0:ℝ) < p+q := by positivity
  have identity (i : ℕ) :
      (M i:ℝ)-(p:ℝ)/(p+q)*size p q b i = (value p q b M i:ℝ)/(p+q) := by
    unfold value
    push_cast
    field_simp
  rw [liminf_eq]
  apply IsGreatest.csSup_eq
  constructor
  · change ∀ᶠ i in atTop,
      (answer small p q b:ℝ)/(p+q) ≤ (M i:ℝ)-(p:ℝ)/(p+q)*size p q b i
    filter_upwards [eventual hq hp g] with i e
    rw [identity]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) u.le
  intro c f
  change ∀ᶠ i in atTop, c ≤ (M i:ℝ)-(p:ℝ)/(p+q)*size p q b i at f
  obtain ⟨i,e,t⟩ := ((attained hq hp g).and_eventually f).exists
  rwa [identity,e] at t

end GreenMixing.Screen
end
