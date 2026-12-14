import CrossingOrders
import LiftedChords

/-!
# Sweeping a lifted chord with repeated abscissae

The pivot p precedes both endpoints in s and h on each chosen
triple. The primary key is 2b+s h+s(p) h. Inside a tie use the two
slopes from p in the (s,h) and (s,u) planes. Explicit orders outside
the region of interest ensure that every comparison changes at most
once, even when arbitrarily many pivots have the same s.
-/
noncomputable section
open scoped Classical
open Finset
namespace GreenCrossing.Chord
open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords GreenChords

abbrev Aux := ℝ ×ₗ (ℝ ×ₗ ℝ)
abbrev Tail := ℕ ×ₗ Aux
abbrev Key := ℝ ×ₗ Tail

structure Data where
  s : ℝ
  h : ℝ
  u : ℝ

def beyond (p x : Data) := p.s < x.s ∧ p.h < x.h
def clock (p : Data) : Aux := toLex (p.s,toLex (p.h,p.u))
def fixed (x : Data) : Aux := toLex (x.h,toLex (-x.s,x.u))
def slopeH (p x : Data) := (x.h-p.h)/(x.s-p.s)
def slopeU (p x : Data) := (x.u-p.u)/(x.s-p.s)

def active (p x : Data) : Aux := toLex (slopeH p x,toLex (slopeU p x,0))
def grade (p x : Data) : Tail :=
  if p.s < x.s then
    if p.h < x.h then toLex (1,active p x) else toLex (0,fixed x)
  else toLex (2,fixed x)
def key (a : ℝ) (p x : Data) : Key := toLex (a+p.s*x.h,grade p x)

variable {p q x y : Data} {a c : ℝ}

lemma graded (h : beyond p x) : grade p x = toLex (1,active p x) := by
  rw [grade,if_pos h.1,if_pos h.2]

lemma calc_diff {x y u v s t : ℝ} (hx : s < x) (hy : s < y) :
    (u-t)/(x-s) < (v-t)/(y-s) ↔ (u-t)*(y-s) < (v-t)*(x-s) :=
  div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)

lemma constant_h (h : x.h = y.h) (st : y.s < x.s ∨ y.s = x.s ∧ x.u < y.u)
    (p : Data) : grade p x < grade p y := by
  have fix : fixed x < fixed y := by
    rw [fixed,fixed,Prod.Lex.toLex_lt_toLex]
    refine Or.inr ⟨h,Prod.Lex.toLex_lt_toLex.mpr ?_⟩
    rcases st with t|⟨t,d⟩
    · exact .inl (neg_lt_neg t)
    exact .inr ⟨congrArg Neg.neg t.symm,d⟩
  have le : y.s ≤ x.s := st.elim le_of_lt (fun t => t.1.le)
  by_cases sy : p.s < y.s
  · have sx := sy.trans_le le
    by_cases hy : p.h < y.h
    · rw [graded ⟨sx,h ▸ hy⟩,graded ⟨sy,hy⟩]
      apply Prod.Lex.toLex_lt_toLex.mpr
      refine Or.inr ⟨rfl,?_⟩
      unfold active
      apply Prod.Lex.toLex_lt_toLex.mpr
      rcases st with t|⟨t,d⟩
      · apply Or.inl
        rw [slopeH,slopeH,h]
        exact div_lt_div_of_pos_left (sub_pos.mpr hy) (sub_pos.mpr sy) (by linarith)
      have e : slopeH p x = slopeH p y := by rw [slopeH,slopeH,h,t]
      refine Or.inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)⟩
      rw [slopeU,slopeU,t]
      exact div_lt_div_of_pos_right (sub_lt_sub_right d _) (sub_pos.mpr sx)
    rw [grade,grade,if_pos sx,if_pos sy,h,if_neg hy,if_neg hy]
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,fix⟩)
  rw [grade,grade,if_neg sy]
  by_cases sx : p.s < x.s
  · rw [if_pos sx]
    split_ifs <;> exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by norm_num))
  rw [if_neg sx]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,fix⟩)

lemma increasing (h : x.h < y.h) (sp : p.s = q.s)
    (inc : p.h < q.h ∨ p.h = q.h ∧ p.u < q.u)
    (p₁ : beyond p x) (p₂ : beyond p y)
    (q₁ : beyond q x) (q₂ : beyond q y)
    (e : grade p x ≤ grade p y) : grade q x < grade q y := by
  rw [graded p₁,graded p₂] at e
  have u : active p x ≤ active p y := by simpa only [Prod.Lex.toLex_le_toLex,lt_self_iff_false,
    false_or,true_and] using e
  have t : slopeH p x ≤ slopeH p y := (Prod.Lex.toLex_le_toLex.mp u).elim le_of_lt
    (fun z => z.1.le)
  rw [graded q₁,graded q₂]
  refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,?_⟩)
  unfold active
  apply Prod.Lex.toLex_lt_toLex.mpr
  by_cases s : x.s < y.s
  swap
  · apply Or.inl
    rw [slopeH,slopeH,calc_diff q₁.1 q₂.1]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (sub_lt_sub_right h q.h) (sub_pos.mpr q₂.1))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (le_of_not_gt s) _) (sub_pos.mpr q₂.2).le)
  rcases inc with g|⟨g,f⟩
  · apply Or.inl
    rw [slopeH,slopeH,calc_diff q₁.1 q₂.1,←sp]
    rw [slopeH,slopeH,div_le_div_iff₀ (sub_pos.mpr p₁.1) (sub_pos.mpr p₂.1)] at t
    linarith only [t,mul_pos (sub_pos.mpr s) (sub_pos.mpr g)]
  have he (z) : slopeH q z = slopeH p z := by rw [slopeH,slopeH,←g,←sp]
  rcases lt_or_eq_of_le t with lt|eq
  · exact .inl ((he x).trans_lt (lt.trans_eq (he y).symm))
  have w : slopeU p x ≤ slopeU p y := by
    unfold active at u
    rw [Prod.Lex.toLex_le_toLex] at u
    rcases u with h'|⟨_,u⟩
    · exact False.elim (eq.not_lt h')
    exact (Prod.Lex.toLex_le_toLex.mp u).elim le_of_lt (fun z => z.1.le)
  refine Or.inr ⟨(he x).trans (eq.trans (he y).symm),Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
  rw [slopeU,slopeU,calc_diff q₁.1 q₂.1,←sp]
  rw [slopeU,slopeU,div_le_div_iff₀ (sub_pos.mpr p₁.1) (sub_pos.mpr p₂.1)] at w
  linarith only [w,mul_pos (sub_pos.mpr s) (sub_pos.mpr f)]
lemma lower (h : x.h < y.h) (sp : p.s = q.s)
    (inc : p.h < q.h ∨ p.h = q.h ∧ p.u < q.u)
    (e : grade p x ≤ grade p y) : grade q x < grade q y := by
  have fix : fixed x < fixed y := Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  by_cases sx : p.s < x.s
  swap
  · have sx' : ¬q.s < x.s := by rwa [←sp]
    rw [grade,if_neg sx] at e
    by_cases sy : p.s < y.s
    · rw [grade,if_pos sy] at e
      split_ifs at e <;> simp only [Prod.Lex.toLex_le_toLex] at e <;> omega
    have sy' : ¬q.s < y.s := by rwa [←sp]
    rw [grade,grade,if_neg sx',if_neg sy']
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,fix⟩)
  have sx' : q.s < x.s := by rwa [←sp]
  by_cases sy : p.s < y.s
  swap
  · have sy' : ¬q.s < y.s := by rwa [←sp]
    rw [grade,grade,if_pos sx',if_neg sy']
    split_ifs <;> exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by norm_num))
  have sy' : q.s < y.s := by rwa [←sp]
  by_cases qx : q.h < x.h
  · have le : p.h ≤ q.h := inc.elim le_of_lt (fun z => z.1.le)
    exact increasing h sp inc ⟨sx,le.trans_lt qx⟩ ⟨sy,le.trans_lt (qx.trans h)⟩
      ⟨sx',qx⟩ ⟨sy',qx.trans h⟩ e
  rw [grade,grade,if_pos sx',if_neg qx,if_pos sy']
  split_ifs
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by norm_num))
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,fix⟩)

lemma moving (h : x.h < y.h) (lt : clock p < clock q)
    (e : key a p x ≤ key c p y) : key a q x < key c q y := by
  unfold clock at lt
  unfold key at *
  rw [Prod.Lex.toLex_lt_toLex] at lt ⊢
  rw [Prod.Lex.toLex_le_toLex] at e
  rcases lt with ls|⟨ls,lt⟩
  · have p₀ : a+p.s*x.h ≤ c+p.s*y.h := e.elim le_of_lt (fun z => z.1.le)
    exact Or.inl (by linarith only [p₀,mul_pos (sub_pos.mpr ls) (sub_pos.mpr h)])
  change p.s = q.s at ls
  rw [←ls]
  rcases e with l|⟨g,f⟩
  · exact Or.inl l
  exact Or.inr ⟨g,lower h ls (Prod.Lex.toLex_lt_toLex.mp lt) f⟩

lemma static (h : x.h = y.h) (ha : a < c ∨ a = c ∧ (y.s < x.s ∨ y.s = x.s ∧ x.u < y.u))
    (p : Data) : key a p x < key c p y := by
  rw [key,key,Prod.Lex.toLex_lt_toLex,h]
  rcases ha with lt|⟨eq,g⟩
  · exact .inl (by linarith)
  exact .inr ⟨by rw [eq],constant_h h g p⟩

lemma preferred (x y : Data) (a c : ℝ) (ne : (x.s,x.u) ≠ (y.s,y.u)) :
    (∀ p q, clock p < clock q → key a p x ≤ key c p y → key a q x < key c q y) ∨
    (∀ p q, clock p < clock q → key c p y ≤ key a p x → key c q y < key a q x) := by
  rcases lt_trichotomy x.h y.h with t|t|t
  · exact .inl fun _ _ g h => moving t g h
  swap
  · exact .inr fun _ _ g h => moving t g h
  rcases lt_trichotomy a c with z|z|z
  · exact .inl fun _ q _ _ => static t (.inl z) q
  swap
  · exact .inr fun _ q _ _ => static t.symm (.inl z) q
  rcases lt_trichotomy y.s x.s with b|b|b
  · exact .inl fun _ q _ _ => static t (.inr ⟨z,.inl b⟩) q
  swap
  · exact .inr fun _ q _ _ => static t.symm (.inr ⟨z.symm,.inl b⟩) q
  rcases lt_trichotomy x.u y.u with w|w|w
  · exact .inl fun _ q _ _ => static t (.inr ⟨z,.inr ⟨b,w⟩⟩) q
  · exact False.elim (ne (Prod.ext b.symm w))
  exact .inr fun _ q _ _ => static t.symm (.inr ⟨z.symm,.inr ⟨b.symm,w⟩⟩) q

def lift (s h u : P → ℝ) (i : P) : Data := ⟨s i,h i,u i⟩
def order (s h u : P → ℝ) (i : P) : Aux := clock (lift s h u i)
def pencilValue (s b h u : P → ℝ) (p i : P) : Key :=
  key (2*b i+s i*h i) (lift s h u p) (lift s h u i)

variable {A B E : Finset P} {T : Finset Triple} {s b h u : P → ℝ}

lemma ordered (d : drawing A T s b h u) (sub : B ⊆ A) :
    Set.InjOn (order s h u) ↑B := by
  intro i hi j hj eq
  have a : s i = s j := congrArg (fun z : Aux => (ofLex z).1) eq
  have b : u i = u j := congrArg (fun z : Aux => (ofLex (ofLex z).2).2) eq
  exact d.1 (sub hi) (sub hj) (Prod.ext a b)

theorem one_change (d : drawing A T s b h u) (sub : E ⊆ A) (B : Finset P) :
    oneChange B E (order s h u) (pencilValue s b h u) := by
  intro i hi j hj ne
  have z : (s i,u i) ≠ (s j,u j) := fun e => ne (d.1 (sub hi) (sub hj) e)
  rcases preferred (lift s h u i) (lift s h u j) (2*b i+s i*h i) (2*b j+s j*h j) z
    with q|q
  · exact .inl (fun _ _ _ _ e v => q _ _ e v)
  exact .inr (fun _ _ _ _ e v => q _ _ e v)

lemma interpolated {i j k : P} (t : linear_at s h i k j) (a : s k < s i) (c : s k < s j) :
    (h i-h k)/(s i-s k) = (h j-h k)/(s j-s k) := by
  apply (div_eq_div_iff (sub_ne_zero.mpr a.ne') (sub_ne_zero.mpr c.ne')).mpr
  unfold linear_at at t
  linear_combination t

def oriented (s h : P → ℝ) (T : Finset Triple) :=
  ∀ t ∈ T, (s t.2.1 < s t.1 ∧ h t.2.1 < h t.1) ∧
    (s t.2.1 < s t.2.2 ∧ h t.2.1 < h t.2.2)

lemma ties (d : drawing A T s b h u) (o : oriented s h T) (t : Triple) (ht : t ∈ T) :
    pencilValue s b h u t.2.1 t.1 = pencilValue s b h u t.2.1 t.2.2 := by
  obtain ⟨i,k,j⟩ := t
  obtain ⟨e,f,g,B,H,U,Z,_⟩ := d.2 _ ht
  obtain ⟨a,c⟩ := o _ ht
  have r := chord_identity g.symm e B.flip H.flip Z.flip
  have w : 2*b i+s i*h i+s k*h i = 2*b j+s j*h j+s k*h j := by
    unfold GreenChords.num at r
    dsimp only at r
    linarith only [r]
  have aa : beyond (lift s h u k) (lift s h u i) := a
  have cc : beyond (lift s h u k) (lift s h u j) := c
  have hh : active (lift s h u k) (lift s h u i) = active (lift s h u k) (lift s h u j) := by
    simp only [active,slopeH,slopeU,lift]
    rw [interpolated H a.1 c.1,interpolated U a.1 c.1]
  change key _ (lift s h u k) (lift s h u i) = key _ (lift s h u k) (lift s h u j)
  rw [key,key,graded aa,graded cc,hh]
  simp only [lift,w]

/-- A direct order proof for the orientation with the pivot first in both
s and h. Slope coincidences across different records are unrestricted. -/
theorem oriented_capture (k C : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ M N : ℕ, 0 < M ∧ ∀ {A B E : Finset P} {T : Finset Triple} {s b h u : P → ℝ},
    N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
    Pairs E B T → E ⊆ A → B ⊆ A → drawing A T s b h u →
    oriented s h T → richCopy T A.card M := by
  obtain ⟨M,N,mp,get⟩ := crossing_capture (α:=Key) (β:=Aux) k C kp cp
  refine ⟨M,N,mp,?_⟩
  intro A B E T s b h u big cap ot num rows le lb d o
  exact get big cap ot num rows le lb (ordered d lb) (one_change d le B) (ties d o)

end GreenCrossing.Chord
end
