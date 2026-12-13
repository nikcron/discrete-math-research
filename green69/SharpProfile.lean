import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-!
# Sharp concentration on several cubics in Green 69

This file deduces the sharp multi-cubic lower bound from qualitative capture.
The geometric input is isolated in GreenProfile.Law, instantiated in
ProfileFromGreen.lean using the exact proof by CongressionalInsights in
https://github.com/lefttosolve2/open-math-agents/pull/286368.

For the known one-component formula and greedy covering argument see
Nempnett Thrubwell, Collinear triples, cubic curves and visibility Ramsey,
Hexagon 2612.01655v1, section 14. For a finite certificate on the failure of
the exact fraction at small sizes see the companion SixtyNine.lean.

New arguments here include the general mass inequality GreenProfile.envelope,
the two competing terms of the sharp guarantee and the transfer after removal
of all shared points of the chosen traces. See Several-cubics.pdf.
-/

/- ## Sharp moment inequalities for a finite collection of masses -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {ι : Type} {s : Finset ι} {f : ι → ℝ} {a x N : ℝ}

def phi (j : ℕ) (N x : ℝ) : ℝ := j*x^2 + (N-j*x)^2

lemma sum_sq_bound (nonneg : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i)^2 ≤ (∑ i ∈ s, f i)^2 := by
  rw [sq,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum nonneg hi) (nonneg i hi)

lemma cap_linear (nonneg : ∀ i ∈ s, 0 ≤ f i) (cap : ∀ i ∈ s, f i ≤ x) :
    ∑ i ∈ s, (f i)^2 ≤ x*(∑ i ∈ s, f i) := by
  rw [mul_sum]
  exact sum_le_sum (fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (cap _ hi) (nonneg _ hi))

/-- The integer j need not be the best choice for x. -/
lemma capped_mass (nonneg : ∀ i ∈ s, 0 ≤ f i) (cap : ∀ i ∈ s, f i ≤ x) (j : ℕ) :
    ∑ i ∈ s, (f i)^2 ≤ phi j (∑ i ∈ s, f i) x := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp only [sum_empty,phi]; positivity
  | @insert i s hi ih =>
    have p := nonneg i (mem_insert_self ..)
    have u := cap i (mem_insert_self ..)
    have b := ih (fun y h => nonneg y (mem_insert_of_mem h))
      (fun y h => cap y (mem_insert_of_mem h))
    rw [sum_insert hi,sum_insert hi]
    rcases j with _|j
    · have h := sum_nonneg (s:=s) (f:=f) (fun y hy => nonneg y (mem_insert_of_mem hy))
      have w := b 0
      simp only [phi,Nat.cast_zero,zero_mul,zero_add,sub_zero] at w ⊢
      nlinarith only [w,mul_nonneg p h]
    by_cases h : (((j+1:ℕ):ℝ)*x ≤ ∑ y ∈ s, f y)
    · apply (add_le_add_right (b (j+1)) ((f i)^2)).trans
      unfold phi
      nlinarith only [mul_nonneg p (sub_nonneg.mpr h)]
    apply (add_le_add_right (b j) ((f i)^2)).trans
    unfold phi
    push_cast at h ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (le_of_not_ge h))]

theorem capped (nonneg : ∀ i ∈ s, 0 ≤ f i) (cap : ∀ i ∈ s, f i ≤ x)
    (hx : 0 ≤ x) (total : ∑ i ∈ s, f i ≤ N) (j : ℕ) :
    ∑ i ∈ s, (f i)^2 ≤ phi j N x := by
  by_cases h : (j:ℝ)*x ≤ ∑ i ∈ s, f i
  · apply (capped_mass nonneg cap j).trans
    unfold phi
    exact add_le_add_right (pow_le_pow_left₀ (sub_nonneg.mpr h)
      (sub_le_sub_right total _) 2) _
  apply (cap_linear nonneg cap).trans
  unfold phi
  nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hx, sq_nonneg (N-j*x)]

end GreenProfile
end

/- ## The two endpoint bounds -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

def top (r S t : ℝ) := (S-(r-1)*t)^2+(r-1)*t^2
def coarse (r N S t : ℝ) := top r S t + (N-S)*t
def fine (r N S t l : ℝ) := top r S t + l*t^2 + (N-S-l*t)^2

variable {r N z S t v x l : ℝ}

lemma coarse_mono (p : 0 ≤ t) (h : r*t ≤ S) (u : S ≤ z) :
    coarse r N S t ≤ coarse r N z t := by
  have a : 0 ≤ z+S-(2*r-1)*t := by nlinarith only [p,h,u]
  unfold coarse top
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) a]

lemma coarse_end (p : 0 ≤ t) (u : t ≤ v) (q : 1 ≤ r) :
    coarse r N z t ≤ max (z^2) (coarse r N z v) := by
  let c (a : ℝ) := N-(2*r-1)*z+r*(r-1)*a
  have e (a) : coarse r N z a = z^2+t*c a+(a-t)*c a := by
    unfold c coarse top
    ring
  have m : c t ≤ c v := by
    unfold c
    exact add_le_add_right (mul_le_mul_of_nonneg_left u (by exact mul_nonneg (by linarith) (by linarith))) _
  rcases le_total (c t) 0 with a|a
  · apply le_max_of_le_left
    rw [e t,sub_self,zero_mul,add_zero]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p a)
  apply le_max_of_le_right
  rw [e t,e v,sub_self,zero_mul,add_zero]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left m p) _).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr u) (a.trans m)))

lemma fine_mono (h : r*t ≤ S) (u : S ≤ z) (v : N-z ≤ (l+1)*t) :
    fine r N S t l ≤ fine r N z t l := by
  have b : 0 ≤ z+S+(l-r+1)*t-N := by nlinarith only [h,v]
  unfold fine top
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) b]

lemma meet (e : N-z = (l+1)*v) : coarse r N z v = fine r N z v l := by
  unfold coarse fine
  rw [e]
  ring

lemma fine_end (x0 : 0 ≤ x-t) (lower : N-r*x ≤ (l+1)*t) (l0 : 0 ≤ l)
    (wide : r*(r-1) ≤ l*(l+1)) :
    fine r N (r*x) t l ≤ (r+l)*x^2+(N-(r+l)*x)^2 := by
  have step : (l+1)*(x-t) ≤ (r+l+1)*x-N := by nlinarith only [lower]
  have c : (l*(l+1)+r*(r-1))*(x-t) ≤ 2*l*((r+l+1)*x-N) := by
    nlinarith only [mul_le_mul_of_nonneg_right wide x0,mul_le_mul_of_nonneg_left step l0]
  unfold fine top
  nlinarith only [mul_le_mul_of_nonneg_left c x0]

lemma two_bounds (r1 : 1 ≤ r) (s0 : 0 ≤ t) (lo : r*t ≤ S) (sz : S ≤ r*x)
    (j : ℕ) {y : ℝ} (a : y ≤ coarse r N S t)
    (b : ∀ l : ℕ, y ≤ fine r N S t l) (nat : ∃ p : ℕ, r = p) :
    y ≤ max ((r*x)^2) (phi j N x) := by
  have rp : 0 < r := by linarith
  have tx : t ≤ x := le_of_mul_le_mul_left (lo.trans sz) rp
  have xp := s0.trans tx
  have maxx : y ≤ max ((r*x)^2) (N*x) := by
    have e : coarse r N (r*x) x = N*x := by unfold coarse top; ring
    rw [← e]
    exact (a.trans (coarse_mono s0 lo sz)).trans (coarse_end s0 tx r1)
  by_cases small : r^2*x ≤ N
  case neg =>
    have large := le_of_not_ge small
    have : N*x ≤ (r*x)^2 := by nlinarith only [mul_le_mul_of_nonneg_right large xp]
    exact (maxx.trans (max_le le_rfl this)).trans (le_max_left ..)
  by_cases mid : N ≤ (j:ℝ)*x
  · have u : N*x ≤ phi j N x := by
      unfold phi
      nlinarith only [mul_le_mul_of_nonneg_right mid xp,sq_nonneg (N-j*x)]
    exact maxx.trans (max_le_max le_rfl u)
  by_cases high : ((j:ℝ)+1)*x ≤ N
  · have u : N*x ≤ phi j N x := by
      unfold phi
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge mid)) (sub_nonneg.mpr high)]
    exact maxx.trans (max_le_max le_rfl u)
  obtain ⟨p,rfl⟩ := nat
  have many : p^2 ≤ j := by
    by_contra! h
    have e : (j:ℝ)+1 ≤ (p:ℝ)^2 := by exact_mod_cast (show j+1 ≤ p^2 from h)
    exact high ((mul_le_mul_of_nonneg_right e xp).trans small)
  have pl : p ≤ j := (Nat.le_self_pow (by decide : 2≠0) _).trans many
  let L := j-p
  have eq : (p:ℝ)+(L:ℝ)=j := by exact_mod_cast Nat.add_sub_of_le pl
  have l0 : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have j2 : (p:ℝ)^2 ≤ j := by exact_mod_cast many
  have wide : (p:ℝ)*(p-1) ≤ L*(L+1:ℝ) := by
    nlinarith only [j2,eq,sq_nonneg (L:ℝ)]
  have finish {u : ℝ} (h : u ≤ x) (q : N-p*x ≤ (L+1:ℝ)*u) :
      fine p N (p*x) u L ≤ phi j N x := by
    unfold phi
    rw [←eq]
    exact fine_end (sub_nonneg.mpr h) q l0 wide
  rcases le_total (N-p*x) ((L+1:ℝ)*t) with c|c
  · exact le_max_of_le_right (((b L).trans (fine_mono lo sz c)).trans (finish tx c))
  let v := (N-p*x)/(L+1:ℝ)
  have pos : 0 < (L+1:ℝ) := by positivity
  have e : N-p*x = (L+1:ℝ)*v := (mul_div_cancel₀ _ pos.ne').symm
  have tv : t ≤ v := by rw [e] at c; exact le_of_mul_le_mul_left c pos
  have vx : v ≤ x := by
    apply le_of_mul_le_mul_left _ pos
    rw [← e]
    nlinarith only [not_le.mp high,congrArg (·*x) eq]
  have last := finish vx e.le
  rw [← meet e] at last
  exact (((a.trans (coarse_mono s0 lo sz)).trans (coarse_end s0 tv r1))).trans
    (max_le_max le_rfl last)

end GreenProfile
end

/- ## How many large components are forced -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {ι : Type} {s u : Finset ι} {f : ι → ℝ} {a x N t : ℝ} {r : ℕ}

lemma head_square (h : ∀ i ∈ u, t ≤ f i) :
    ∑ i ∈ u, (f i)^2 ≤ top u.card (∑ i ∈ u, f i) t := by
  have b := sum_sq_bound (s:=u) (f:=fun i => f i - t)
    (fun i hi => sub_nonneg.mpr (h i hi))
  have eq (i) : (f i-t)^2 = (f i)^2 - (2*t)*f i+t^2 := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at b
  unfold top
  nlinarith only [b]

lemma head_sep (h : r ≤ s.card) (rp : 0 < r) (f : ι → ℝ) :
    ∃ u ⊆ s, u.card=r ∧ ∃ x ∈ u, (∀ i ∈ u, f x ≤ f i) ∧ (∀ i ∈ s \ u, f i ≤ f x) := by
  obtain ⟨u,hu,high⟩ := exists_max_image (powersetCard r s)
    (fun u => ∑ i ∈ u, f i) (powersetCard_nonempty.mpr h)
  obtain ⟨us,ur⟩ := mem_powersetCard.mp hu
  obtain ⟨x,hx,xmin⟩ := exists_min_image u f (card_pos.mp (by omega))
  refine ⟨u,us,ur,x,hx,xmin,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  have ni : i ∉ u.erase x := fun v => b (mem_erase.mp v).2
  have t := high (insert i (u.erase x)) (mem_powersetCard.mpr
    ⟨insert_subset a (erase_subset _ _ |>.trans us),by
      rw [card_insert_of_notMem ni,card_erase_of_mem hx]; omega⟩)
  rw [sum_insert ni,← add_sum_erase u f hx] at t
  exact le_of_add_le_add_right t

/-- If every r masses have sum at most r x, the whole square sum obeys
two competing bounds. The index j may be any nonnegative integer. -/
theorem envelope (nonneg : ∀ i ∈ s, 0 ≤ f i) (total : ∑ i ∈ s, f i ≤ N)
    (rp : 0 < r) (limit : ∀ u ⊆ s, u.card ≤ r → ∑ i ∈ u, f i ≤ (r:ℝ)*x) (j : ℕ) :
    ∑ i ∈ s, (f i)^2 ≤ max (((r:ℝ)*x)^2) (phi j N x) := by
  by_cases a : s.card ≤ r
  · have e := limit s Subset.rfl a
    exact le_max_of_le_left ((sum_sq_bound nonneg).trans
      (pow_le_pow_left₀ (sum_nonneg nonneg) e _))
  obtain ⟨u,us,ur,p,hp,low,high⟩ := head_sep (le_of_not_ge a) rp f
  have t0 := nonneg p (us hp)
  have lower : (r:ℝ)*f p ≤ ∑ i ∈ u, f i := by
    simpa only [sum_const,nsmul_eq_mul,ur] using (sum_le_sum low)
  have big := head_square low
  rw [ur] at big
  have tiny : ∀ i ∈ s \ u, 0 ≤ f i := fun i hi => nonneg i (mem_sdiff.mp hi).1
  have rest : ∑ i ∈ s \ u, f i ≤ N - ∑ i ∈ u, f i :=
    le_sub_iff_add_le.mpr ((sum_sdiff us).le.trans total)
  have split : ∑ i ∈ s \ u, (f i)^2 + ∑ i ∈ u, (f i)^2 = ∑ i ∈ s, (f i)^2 :=
    sum_sdiff us
  refine two_bounds (by exact_mod_cast rp) t0 lower (limit u us ur.le) j ?_ ?_ ⟨r,rfl⟩
  · have q := (cap_linear tiny high).trans (mul_le_mul_of_nonneg_left rest t0)
    rw [←split,add_comm,coarse,mul_comm (N-_)]
    exact add_le_add big q
  intro l
  have q := capped tiny high t0 rest l
  rw [←split,add_comm,fine,add_assoc]
  exact add_le_add big q

theorem find_head (nonneg : ∀ i ∈ s, 0 ≤ f i) (total : ∑ i ∈ s, f i ≤ N)
    (rp : 0 < r) (j : ℕ)
    (surplus : max (((r:ℝ)*x)^2) (phi j N x) < ∑ i ∈ s, (f i)^2) :
    ∃ u ⊆ s, u.card ≤ r ∧ (r:ℝ)*x < ∑ i ∈ u, f i := by
  by_contra! h
  exact surplus.not_ge (envelope nonneg total rp h j)

end GreenProfile
end

/- ## Marks, selected triples and the cost of deleting points -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

abbrev Pt := ℝ × ℝ
abbrev Rec := Pt × Pt × Pt
abbrev Poly := MvPolynomial (Fin 2) ℝ

def Arc (A X : Finset Pt) : Prop :=
  ∃ G : Poly, Irreducible G ∧ G.totalDegree=3 ∧
    X=A.filter fun p => MvPolynomial.eval ![p.1,p.2] G=0

def Col (A : Finset Pt) (t : Rec) : Prop :=
  t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
    t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ,t.1,t.2.1]

def Valid (A : Finset Pt) (T : Finset Rec) := ∀ t ∈ T, Col A t

def marks (A : Finset Pt) (t : Rec) :=
  A.filter fun z => z ∈ line[ℝ,t.1,t.2.1]

/-- Every mark of the ambient set on the line belongs to X. -/
def full (A : Finset Pt) (T : Finset Rec) (X : Finset Pt) :=
  T.filter fun t => marks A t ⊆ X

/-- All the geometric input. The adapter verifies this for every positive k. -/
structure Law (k : ℕ) : Prop where
  overlap : ∀ {A X Y}, Arc A X → Arc A Y → X ≠ Y → (X ∩ Y).card ≤ 9
  three : ∀ {A X t}, Arc A X → Col A t → marks A t ⊆ X → (marks A t).card ≤ 3
  total : ∀ {A T}, Green69.AtMostOnLine k A → Valid A T → T.card ≤ k*A.card^2
  positive : ∀ C : ℕ, 0 < C → ∃ H N : ℕ, 0 < H ∧
    ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T → A.card^2 ≤ C*T.card →
      ∃ X, Arc A X ∧ A.card^2 ≤ H*(full A T X).card

variable {A X Y Z U : Finset Pt} {T R : Finset Rec} {k : ℕ} {t : Rec}

lemma Arc.sub (h : Arc A X) : X ⊆ A := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact filter_subset ..

lemma Col.one (h : Col A t) : t.1 ∈ marks A t :=
  mem_filter.mpr ⟨h.1,left_mem_affineSpan_pair ..⟩

lemma Col.two (h : Col A t) : t.2.1 ∈ marks A t :=
  mem_filter.mpr ⟨h.2.1,right_mem_affineSpan_pair ..⟩

lemma Col.last (h : Col A t) : t.2.2 ∈ marks A t :=
  mem_filter.mpr ⟨h.2.2.1,h.2.2.2.2.2.2⟩

lemma Col.trio (h : Col A t) (u : (marks A t).card ≤ 3) :
    marks A t = {t.1,t.2.1,t.2.2} := by
  have ab := h.2.2.2.1
  have ac := h.2.2.2.2.1
  have bc := h.2.2.2.2.2.1
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset h.one (insert_subset h.two (singleton_subset_iff.mpr h.last))
  simpa [ab,ac,bc] using u

lemma Valid.sub (v : Valid A T) (s : R ⊆ T) : Valid A R := fun t h => v t (s h)

lemma marks_eq {t u : Rec} {x y : Pt} (ne : x ≠ y)
    (a : x ∈ marks A t) (b : y ∈ marks A t) (c : x ∈ marks A u) (d : y ∈ marks A u) :
    marks A t=marks A u := by
  have e := affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp a).2 (mem_filter.mp b).2 ne
  have f := affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp c).2 (mem_filter.mp d).2 ne
  unfold marks
  rw [←e,f]

lemma pointwise (law : Law k) (arc : Arc A X) (v : Valid A T) (s : Z ⊆ X)
    {t} (h : t ∈ full A T Z) : Col A t ∧ marks A t={t.1,t.2.1,t.2.2} ∧ marks A t ⊆ Z := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  have e := v _ a
  exact ⟨e,e.trio (law.three arc e (b.trans s)),b⟩

lemma inj_first (law : Law k) (arc : Arc A X) (v : Valid A T) (s : Z ⊆ X) :
    Set.InjOn (fun t : Rec => (t.1,t.2.1)) ↑(full A T Z) := by
  rintro ⟨a,b,c⟩ p ⟨x,y,z⟩ q e
  obtain ⟨rfl,rfl⟩ := (show a=x ∧ b=y from Prod.mk.inj e)
  obtain ⟨pc,pe,_⟩ := pointwise law arc v s p
  obtain ⟨qc,_,_⟩ := pointwise law arc v s q
  have hit : z ∈ marks A (a,b,c) := qc.last
  rw [pe] at hit
  have ne : a≠z ∧ b≠z := ⟨qc.2.2.2.2.1,qc.2.2.2.2.2.1⟩
  simp only [mem_insert,mem_singleton] at hit
  have : z=c := (hit.resolve_left ne.1.symm).resolve_left ne.2.symm
  rw [this]

lemma inj_last (law : Law k) (arc : Arc A X) (v : Valid A T) (s : Z ⊆ X) :
    Set.InjOn (fun t : Rec => (t.1,t.2.2)) ↑(full A T Z) := by
  rintro ⟨a,b,c⟩ p ⟨x,y,z⟩ q e
  obtain ⟨rfl,rfl⟩ := (show a=x ∧ c=z from Prod.mk.inj e)
  obtain ⟨pc,pe,_⟩ := pointwise law arc v s p
  obtain ⟨qc,_,_⟩ := pointwise law arc v s q
  have eq := marks_eq pc.2.2.2.2.1 pc.one pc.last qc.one qc.last
  have hit : y ∈ marks A (a,b,c) := eq.symm ▸ qc.two
  rw [pe] at hit
  have ne : a≠y ∧ y≠c := ⟨qc.2.2.2.1,qc.2.2.2.2.2.1⟩
  simp only [mem_insert,mem_singleton] at hit
  have : y=b := (hit.resolve_left ne.1.symm).resolve_right ne.2
  rw [this]

lemma full_bound (law : Law k) (arc : Arc A X) (v : Valid A T) (s : Z ⊆ X) :
    (full A T Z).card ≤ Z.card^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn _ _ (inj_first law arc v s)
  intro t ht
  obtain ⟨c,_,b⟩ := pointwise law arc v s ht
  exact mem_product.mpr ⟨b c.one,b c.two⟩

lemma trim_bound (law : Law k) (arc : Arc A X) (v : Valid A T) :
    (full A T X).card ≤ (full A T (X \ U)).card+3*(X ∩ U).card*A.card := by
  let R := full A T X
  let D := X ∩ U
  let H := R.filter fun t => t.1 ∈ D ∨ t.2.1 ∈ D
  let J := R.filter fun t => t.2.2 ∈ D
  have dst : R ⊆ full A T (X \ U) ∪ H ∪ J := by
    intro t ht
    obtain ⟨c,m,b⟩ := pointwise law arc v Subset.rfl ht
    by_cases a : t.1 ∈ D ∨ t.2.1 ∈ D
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,a⟩))
    by_cases d : t.2.2 ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,d⟩)
    apply mem_union_left
    apply mem_union_left
    refine mem_filter.mpr ⟨(mem_filter.mp ht).1,fun p hp => mem_sdiff.mpr ⟨b hp,fun h => ?_⟩⟩
    have e : p ∈ D := mem_inter.mpr ⟨b hp,h⟩
    rw [m] at hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact a (.inl e)
    · exact a (.inr e)
    exact d e
  have co : H.card ≤ (D ×ˢ A ∪ A ×ˢ D).card := by
    apply card_le_card_of_injOn _ _ ((inj_first law arc v (Z:=X) Subset.rfl).mono
      (coe_subset.mpr (filter_subset ..)))
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp (show t ∈ H from ht)
    have c := v t (mem_filter.mp a).1
    rcases b with p|p
    · exact mem_union_left _ (mem_product.mpr ⟨p,c.2.1⟩)
    exact mem_union_right _ (mem_product.mpr ⟨c.1,p⟩)
  have last : J.card ≤ (A ×ˢ D).card := by
    apply card_le_card_of_injOn _ _ ((inj_last law arc v (Z:=X) Subset.rfl).mono
      (coe_subset.mpr (filter_subset ..)))
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp (show t ∈ J from ht)
    exact mem_product.mpr ⟨(v t (mem_filter.mp a).1).1,b⟩
  apply ((card_le_card dst).trans (card_union_le ..)).trans
  apply (Nat.add_le_add (card_union_le ..) last).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_left (co.trans (card_union_le ..)) _) _).trans
  rw [card_product,card_product]
  dsimp only [D]
  exact le_of_eq (by ring)

end GreenProfile
end

/- ## Greedy covering and disjoint supports -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

abbrev Traces := Finset (Finset Pt)

variable {A X : Finset Pt} {T : Finset Rec} {k C H B : ℕ} {Q : Traces}

def uncovered (A : Finset Pt) (T : Finset Rec) (Q : Traces) :=
  T \ Q.biUnion (full A T)

def rest (A : Finset Pt) (T : Finset Rec) (X : Finset Pt) := T \ full A T X

lemma residual (A : Finset Pt) (T : Finset Rec) (X : Finset Pt) (Q : Traces) :
    uncovered A T (insert X Q) ⊆ uncovered A (rest A T X) Q := by
  intro t h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,fun e => b (mem_biUnion.mpr
    ⟨X,mem_insert_self ..,e⟩)⟩,?_⟩
  intro e
  obtain ⟨Y,y,s⟩ := mem_biUnion.mp e
  exact b (mem_biUnion.mpr ⟨Y,mem_insert_of_mem y,mem_filter.mpr ⟨a,(mem_filter.mp s).2⟩⟩)

lemma greedy (A : Finset Pt) (C H : ℕ)
    (step : ∀ R : Finset Rec, Valid A R → A.card^2 ≤ C*R.card →
      ∃ X, Arc A X ∧ A.card^2 ≤ H*(full A R X).card)
    (v : Valid A T) (small : H*T.card < (B+1)*A.card^2) :
    ∃ Q : Traces, Q.card ≤ B ∧ (∀ X ∈ Q, Arc A X) ∧ C*(uncovered A T Q).card < A.card^2 := by
  induction B generalizing T with
  | zero =>
    by_cases h : A.card^2 ≤ C*T.card
    · obtain ⟨X,_,g⟩ := step T v h
      have u := g.trans (Nat.mul_le_mul_left H (card_le_card (filter_subset ..)))
      simp only [zero_add,one_mul] at small
      exact (small.not_ge u).elim
    exact ⟨∅,by simp,by simp,by simpa [uncovered] using lt_of_not_ge h⟩
  | succ B ih =>
    by_cases h : C*T.card < A.card^2
    · exact ⟨∅,by simp,by simp,by simpa [uncovered] using h⟩
    obtain ⟨X,z,g⟩ := step T v (le_of_not_gt h)
    have eq : (rest A T X).card + (full A T X).card = T.card :=
      card_sdiff_add_card_eq_card (filter_subset ..)
    have b : H*(rest A T X).card < (B+1)*A.card^2 := by
      rw [← eq, Nat.mul_add,Nat.add_mul _ 1,one_mul] at small
      omega
    obtain ⟨Q,q,f,w⟩ := ih (v.sub sdiff_subset) b
    refine ⟨insert X Q,(card_insert_le ..).trans (Nat.succ_le_succ q),?_,
      lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card (residual ..))) w⟩
    intro Y hy
    rcases mem_insert.mp hy with rfl|e
    · exact z
    exact f Y e

theorem cover (law : Law k) (C : ℕ) (cp : 0 < C) :
    ∃ B N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      ∃ Q : Traces, Q.card ≤ B ∧ (∀ X ∈ Q, Arc A X) ∧ C*(uncovered A T Q).card < A.card^2 := by
  obtain ⟨H,N,_,h⟩ := law.positive C cp
  refine ⟨H*k,N+1,?_⟩
  intro A T big cap v
  apply greedy A C H (fun R u => h (by omega) cap u) v
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (law.total cap v))
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (by omega) _)

def others (Q : Traces) (X : Finset Pt) := (Q.erase X).biUnion id
def own (Q : Traces) (X : Finset Pt) := X \ others Q X

lemma own_subset (Q : Traces) (X : Finset Pt) : own Q X ⊆ X := sdiff_subset

lemma own_disjoint (Q : Traces) : Set.PairwiseDisjoint ↑Q (own Q) := by
  intro X hx Y hy ne
  exact disjoint_left.mpr fun p a b => (mem_sdiff.mp a).2
    (mem_biUnion.mpr ⟨Y,mem_erase.mpr ⟨ne.symm,hy⟩,own_subset Q Y b⟩)

lemma own_size (arc : ∀ X ∈ Q, Arc A X) : ∑ X ∈ Q, (own Q X).card ≤ A.card := by
  rw [← card_biUnion (own_disjoint Q)]
  exact card_le_card (biUnion_subset.mpr fun X h => (own_subset Q X).trans (arc X h).sub)

lemma other_limit (law : Law k) (arc : ∀ X ∈ Q, Arc A X) (hx : X ∈ Q) :
    (X ∩ others Q X).card ≤ 9*Q.card := by
  have sub : X ∩ others Q X ⊆ (Q.erase X).biUnion (fun Y => X ∩ Y) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    obtain ⟨Y,y,c⟩ := mem_biUnion.mp b
    exact mem_biUnion.mpr ⟨Y,y,mem_inter.mpr ⟨a,c⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply (sum_le_sum (g:=fun _ => 9) (fun Y hy =>
    law.overlap (arc X hx) (arc Y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm)).trans
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card (erase_subset ..))

def inside (A : Finset Pt) (T : Finset Rec) (Q : Traces) (X : Finset Pt) :=
  full A T (own Q X)

lemma sum_cost (law : Law k) (arc : ∀ X ∈ Q, Arc A X) (v : Valid A T) :
    T.card ≤ (∑ X ∈ Q, (inside A T Q X).card) + 27*Q.card^2*A.card +
      (uncovered A T Q).card := by
  have p := card_le_card_sdiff_add_card (s:=T) (t:=Q.biUnion (full A T))
  rw [add_comm] at p
  apply p.trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  have w (X) (hx : X ∈ Q) :
      (full A T X).card ≤ (inside A T Q X).card + 3*(9*Q.card)*A.card :=
    (trim_bound law (arc X hx) (U:=others Q X) v).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (other_limit law arc hx))) _)
  apply (sum_le_sum w).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

theorem packed (law : Law k) (C : ℕ) (cp : 0<C) :
    ∃ B N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      ∃ Q : Traces, Q.card ≤ B ∧ (∀ X ∈ Q, Arc A X) ∧
        C*T.card < C*(∑ X ∈ Q, (inside A T Q X).card) + A.card^2 := by
  obtain ⟨B,N,h⟩ := cover law (2*C) (by positivity)
  refine ⟨B,max N (54*C*B^2),?_⟩
  intro A T big cap v
  obtain ⟨bn,loss⟩ := max_le_iff.mp big
  obtain ⟨Q,q,arc,c⟩ := h bn cap v
  refine ⟨Q,q,arc,?_⟩
  have paid : 2*C*(27*Q.card^2*A.card) ≤ A.card^2 := by
    calc
      _ = 54*C*Q.card^2*A.card := by ring
      _ ≤ 54*C*B^2*A.card := by gcongr
      _ ≤ A.card^2 := by rw [sq A.card]; exact Nat.mul_le_mul_right _ loss
  have p := Nat.mul_le_mul_left (2*C) (sum_cost law arc v)
  nlinarith only [p,c,paid]

def mass (A : Finset Pt) (T : Finset Rec) (Q : Traces) (X : Finset Pt) :=
  Real.sqrt (inside A T Q X).card

lemma mass_bound (law : Law k) (arc : Arc A X) (v : Valid A T) (Q : Traces) :
    mass A T Q X ≤ (own Q X).card := by
  rw [mass, Real.sqrt_le_iff]
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast full_bound law arc v (own_subset Q X)⟩

lemma mass_total (law : Law k) (arc : ∀ X ∈ Q, Arc A X) (v : Valid A T) :
    ∑ X ∈ Q, mass A T Q X ≤ A.card := by
  apply (sum_le_sum (fun X h => mass_bound law (arc X h) v Q)).trans
  exact_mod_cast own_size arc

lemma mass_energy (A : Finset Pt) (T : Finset Rec) (Q : Traces) :
    ∑ X ∈ Q, (mass A T Q X)^2 = ↑(∑ X ∈ Q, (inside A T Q X).card) := by
  simp [mass,Real.sq_sqrt]

end GreenProfile
end

/- ## A uniform guarantee for arbitrary selections -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {A : Finset Pt} {T : Finset Rec} {Q V : Traces} {k r : ℕ} {x δ : ℝ}

/-- Select at most r cubic traces, keeping only points of each that are
absent from all other chosen traces. Count a triple if its entire marked line
is in the retained part. -/
def Attain (A : Finset Pt) (T : Finset Rec) (r : ℕ) (u : ℝ) : Prop :=
  ∃ V : Traces, V.card ≤ r ∧ (∀ X ∈ V, Arc A X) ∧
    u < ∑ X ∈ V, mass A T V X ∧ u < ((V.biUnion id).card:ℝ)

lemma own_mono (X : Finset Pt) (h : V ⊆ Q) : own Q X ⊆ own V X := by
  intro p hp
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  refine mem_sdiff.mpr ⟨a,fun e => b ?_⟩
  obtain ⟨Y,y,k⟩ := mem_biUnion.mp e
  exact mem_biUnion.mpr ⟨Y,mem_erase.mpr ⟨(mem_erase.mp y).1,h (mem_erase.mp y).2⟩,k⟩

lemma mass_mono (X : Finset Pt) (h : V ⊆ Q) :
    mass A T Q X ≤ mass A T V X := by
  apply Real.sqrt_le_sqrt
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨a,b⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨a,b.trans (own_mono X h)⟩

lemma mass_union (law : Law k) (arc : ∀ X ∈ V, Arc A X) (v : Valid A T) :
    ∑ X ∈ V, mass A T V X ≤ (V.biUnion id).card := by
  apply (sum_le_sum (fun X h => mass_bound law (arc X h) v V)).trans
  norm_cast
  rw [← card_biUnion (own_disjoint V)]
  apply card_le_card
  intro p hp
  obtain ⟨X,x,a⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨X,x,own_subset V X a⟩

def threshold (r j : ℕ) (x : ℝ) := max (((r:ℝ)*x)^2) (phi j 1 x)

lemma scale_eq (r j : ℕ) (x n : ℝ) :
    max (((r:ℝ)*(x*n))^2) (phi j n (x*n)) = threshold r j x*n^2 := by
  unfold threshold phi
  rw [max_mul_of_nonneg _ _ (sq_nonneg _)]
  congr 1 <;> ring

lemma capture_head (law : Law k) (arc : ∀ X ∈ Q, Arc A X) (v : Valid A T)
    (rp : 0 < r) (j : ℕ)
    (big : threshold r j x * (A.card:ℝ)^2 < ∑ X ∈ Q, (mass A T Q X)^2) :
    Attain A T r ((r:ℝ)*x*A.card) := by
  rw [← scale_eq] at big
  obtain ⟨V,s,sz,e⟩ := find_head (fun X _ => Real.sqrt_nonneg _)
    (mass_total law arc v) rp j big
  rw [←mul_assoc] at e
  have high := e.trans_le (sum_le_sum (fun X _ => mass_mono X s))
  have small := fun X h => arc X (s h)
  exact ⟨V,sz,small,high,high.trans_le (mass_union law small v)⟩

lemma tolerance (d y : ℝ) (g : y < d) :
    ∃ C : ℕ, 0<C ∧ ∀ n a b : ℕ, C*a < C*b+n^2 → d*(n:ℝ)^2 ≤ a → y*(n:ℝ)^2 < b := by
  obtain ⟨C,c⟩ := exists_nat_gt (1/(d-y))
  have p := sub_pos.mpr g
  have cp : (0:ℝ)<C := lt_trans (by positivity) c
  rw [div_lt_iff₀ p] at c
  refine ⟨C,by exact_mod_cast cp,?_⟩
  intro n a b e hi
  have v : (C:ℝ)*a < C*b+(n:ℝ)^2 := by exact_mod_cast e
  apply lt_of_mul_lt_mul_left _ cp.le
  nlinarith only [mul_le_mul_of_nonneg_left hi cp.le,
    mul_le_mul_of_nonneg_right c.le (sq_nonneg (n:ℝ)),v]

theorem sufficient (law : Law k) (rp : 0 < r) (j : ℕ)
    (g : threshold r j x < δ) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card → Attain A T r ((r:ℝ)*x*A.card) := by
  obtain ⟨C,cp,h⟩ := tolerance _ _ g
  obtain ⟨B,N,w⟩ := packed law C cp
  refine ⟨N,?_⟩
  intro A T large cap v d
  obtain ⟨Q,_,arc,l⟩ := w large cap v
  apply capture_head law arc v rp j
  rw [mass_energy]
  exact h _ _ _ l d

end GreenProfile
end

/- ## The inverse of the sharp piecewise quadratic profile -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {k r j : ℕ} {u x δ c : ℝ}

lemma choose_level (p : 0 < u) : ∃ j : ℕ, phi j 1 u ≤ u := by
  let j := ⌊1/u⌋₊
  have sm : (j:ℝ)*u ≤ 1 := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have big : 1 < ((j:ℝ)+1)*u := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  refine ⟨j,?_⟩
  unfold phi
  nlinarith only [mul_nonneg (sub_nonneg.mpr sm) (sub_nonneg.mpr big.le)]

lemma below_floor (j : ℕ) (x : ℝ) : 1 ≤ ((j:ℝ)+1)*phi j 1 x := by
  unfold phi
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg (((j:ℝ)+1)*x-1))]

lemma inverse_step (pj : 0 < j) (h : phi j 1 x ≤ δ)
    (p : 0<u) (lt : u < x) : ∃ l : ℕ, phi l 1 u < δ := by
  by_cases sm : u < δ
  · obtain ⟨l,e⟩ := choose_level p
    exact ⟨l,e.trans_lt sm⟩
  have t := (below_floor j x).trans (mul_le_mul_of_nonneg_left
    (h.trans (le_of_not_gt sm)) (by positivity))
  have q : (0:ℝ)<j := by exact_mod_cast pj
  have step : 0 < ((j:ℝ)+1)*(x+u)-2 := by
    nlinarith only [t,mul_pos (show (0:ℝ)<j+1 by positivity) (sub_pos.mpr lt)]
  refine ⟨j,lt_of_lt_of_le ?_ h⟩
  unfold phi
  nlinarith only [mul_pos (mul_pos q (sub_pos.mpr lt)) step]

def blocks (δ : ℝ) : ℕ := ⌊1/δ⌋₊

def fraction (δ : ℝ) :=
  let j := (blocks δ:ℝ)
  (j + Real.sqrt (j*((j+1)*δ-1))) / (j*(j+1))

def guarantee (r : ℕ) (δ : ℝ) := min (Real.sqrt δ) ((r:ℝ)*fraction δ)

lemma blocks_bound (p : 0 < δ) (u : δ ≤ 1) :
    0 < blocks δ ∧ (blocks δ:ℝ)*δ ≤ 1 ∧ 1 < ((blocks δ:ℝ)+1)*δ := by
  have b : 1 < ((blocks δ:ℝ)+1)*δ := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have f : (blocks δ:ℝ)*δ ≤ 1 := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  refine ⟨?_,f,b⟩
  by_contra! h
  rw [show blocks δ = 0 by omega] at b
  simp at b
  exact b.not_ge u

lemma fraction_pos (p : 0 < δ) (u : δ ≤ 1) : 0 < fraction δ := by
  have b := (blocks_bound p u).1
  unfold fraction
  dsimp only
  positivity

lemma invert (p : 0 < δ) (u : δ ≤ 1) : phi (blocks δ) 1 (fraction δ) = δ := by
  obtain ⟨a,_,b⟩ := blocks_bound p u
  let j := (blocks δ:ℝ)
  have q : 0 < j := by unfold j; exact_mod_cast a
  let S := Real.sqrt (j*((j+1)*δ-1))
  have eq : S^2 = j*((j+1)*δ-1) := Real.sq_sqrt (mul_nonneg q.le (sub_nonneg.mpr b.le))
  have val : (j*(j+1))*fraction δ = j+S := mul_div_cancel₀ _ (by positivity : j*(j+1)≠0)
  change j*(fraction δ)^2+(1-j*fraction δ)^2=δ
  apply mul_left_cancel₀ (by positivity : j*(j+1)≠0)
  have sq := congrArg (fun z : ℝ => z^2) val
  nlinarith only [sq,congrArg (fun z => 2*j*z) val,eq]

lemma fraction_sq (p : 0 < δ) (u : δ ≤ 1) : fraction δ ^ 2 ≤ δ := by
  have e := invert p u
  unfold phi at e
  have q : (1:ℝ)≤blocks δ := by exact_mod_cast (blocks_bound p u).1
  nlinarith only [e,sq_nonneg (1-blocks δ*fraction δ),
    mul_le_mul_of_nonneg_right q (sq_nonneg (fraction δ))]

theorem sharp (law : Law k) (rp : 0 < r) (p : 0 < δ) (u : δ ≤ 1)
    (cp : 0 < c) (small : c < guarantee r δ) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card → Attain A T r (c*A.card) := by
  have q : (0:ℝ)<r := by exact_mod_cast rp
  obtain ⟨sq,lt⟩ := lt_min_iff.mp small
  have e : c/r < fraction δ := (div_lt_iff₀ q).mpr (by rwa [mul_comm])
  obtain ⟨l,pl⟩ := inverse_step (blocks_bound p u).1 (invert p u).le (by positivity) e
  have hi : threshold r l (c/r) < δ := by
    unfold threshold
    rw [mul_div_cancel₀ _ q.ne']
    exact max_lt ((pow_lt_pow_left₀ sq cp.le (by decide : 2≠0)).trans_eq (Real.sq_sqrt p.le)) pl
  simpa only [mul_div_cancel₀ _ q.ne'] using sufficient law rp l hi

end GreenProfile
end

/- ## Line multiplicities and Green's ordered pairs -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

abbrev Ln := AffineSubspace ℝ Pt

def carrier (t : Rec) : Ln := line[ℝ,t.1,t.2.1]

def firstTwo (t : Rec) : Pt × Pt := (t.1,t.2.1)

def allTriples (A : Finset Pt) := (A ×ˢ A ×ˢ A).filter (Col A)

lemma valid_all (A : Finset Pt) : Valid A (allTriples A) := fun _ h => (mem_filter.mp h).2

lemma mem_all {A : Finset Pt} {t : Rec} (h : Col A t) : t ∈ allTriples A :=
  mem_filter.mpr ⟨mem_product.mpr ⟨h.1,mem_product.mpr ⟨h.2.1,h.2.2.1⟩⟩,h⟩

lemma rich_le (A : Finset Pt) : Green69.numPairsWithThird A ≤ (allTriples A).card := by
  unfold Green69.numPairsWithThird
  apply card_le_card_of_surjOn firstTwo
  rintro ⟨x,y⟩ h
  obtain ⟨a,xy,z,hz,zx,zy,c⟩ := mem_filter.mp h
  obtain ⟨u,v⟩ := mem_product.mp a
  exact ⟨(x,y,z),mem_all ⟨u,v,hz,xy,zx.symm,zy.symm,c⟩,rfl⟩

variable {A : Finset Pt} {T : Finset Rec} {k : ℕ}

lemma line_cap (cap : Green69.AtMostOnLine k A) (p q : Pt) :
    (A.filter fun x => x ∈ line[ℝ,p,q]).card ≤ k := by
  apply cap _ (filter_subset ..)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,q -ᵥ p,?_⟩
  intro u hu
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hu).2
  exact ⟨t,AffineMap.lineMap_apply ..⟩

lemma collection_size (cap : Green69.AtMostOnLine k A) (v : Valid A T) :
    T.card ≤ k*A.card^2 := by
  rw [sq,← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=firstTwo)
    (fun t h => mem_product.mpr ⟨(v _ h).1,(v _ h).2.1⟩)
  rintro ⟨x,y⟩ _
  apply le_trans _ (line_cap cap x y)
  apply card_le_card_of_injOn (fun t => t.2.2)
  · rintro ⟨u,w,z⟩ h
    obtain ⟨a,e⟩ := mem_filter.mp h
    obtain ⟨rfl,rfl⟩ := (show u=x ∧ w=y from Prod.mk.inj e)
    exact (v _ a).last
  intro p hp q hq e
  have b := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  exact Prod.ext (Prod.mk.inj b).1 (Prod.ext (Prod.mk.inj b).2 e)

lemma support_size (cap : Green69.AtMostOnLine k A) (v : Valid A T) :
    T.card ≤ k^3*(T.image carrier).card := by
  apply card_le_mul_card_image
  intro L l
  obtain ⟨s,a,rfl⟩ := mem_image.mp l
  let V := marks A s
  have small : V.card ≤ k := line_cap cap _ _
  have sub : T.filter (fun t => carrier t=carrier s) ⊆ V ×ˢ V ×ˢ V := by
    intro t ht
    obtain ⟨h,e⟩ := mem_filter.mp ht
    have eq : marks A t=V := by change (A.filter fun x => x ∈ carrier t) = _; rw [e]; rfl
    have z := v _ h
    rw [←eq]
    exact mem_product.mpr ⟨z.one,mem_product.mpr ⟨z.two,z.last⟩⟩
  apply (card_le_card sub).trans
  rw [card_product,card_product,← mul_assoc,← sq,← pow_succ]
  exact Nat.pow_le_pow_left small _

lemma attained_union {r : ℕ} {u : ℝ} (h : Attain A T r u) :
    ∃ V : Traces, V.card ≤ r ∧ (∀ X ∈ V, Arc A X) ∧ u < ((V.biUnion id).card:ℝ) := by
  obtain ⟨V,s,arc,_,e⟩ := h
  exact ⟨V,s,arc,e⟩

lemma single_mass {u : ℝ} (h : Attain A T 1 u) (p : 0 ≤ u) :
    ∃ X, Arc A X ∧ u^2 < ((full A T X).card:ℝ) ∧ u < (X.card:ℝ) := by
  obtain ⟨V,s,arc,a,b⟩ := h
  have ne : V.Nonempty := by
    by_contra v
    rw [not_nonempty_iff_eq_empty.mp v,sum_empty] at a
    exact a.not_ge p
  obtain ⟨X,rfl⟩ := card_eq_one.mp (le_antisymm s (card_pos.mpr ne))
  simp [mass,inside,own,others] at a
  simp only [singleton_biUnion,id_eq] at b
  exact ⟨X,arc _ (mem_singleton_self _),
    (pow_lt_pow_left₀ a p (by decide : 2≠0)).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)),b⟩

theorem single_sharp (law : Law k) {δ c : ℝ} (p : 0<δ) (u : δ≤1) (cp : 0<c)
    (small : c < fraction δ) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card →
      ∃ X, Arc A X ∧ (c*A.card)^2 < ((full A T X).card:ℝ) ∧ c*A.card < (X.card:ℝ) := by
  have e : fraction δ ≤ Real.sqrt δ :=
    (Real.le_sqrt (fraction_pos p u).le p.le).mpr (fraction_sq p u)
  have f : c < guarantee 1 δ := by simpa [guarantee,min_eq_right e] using small
  obtain ⟨N,h⟩ := sharp law (by decide : 0<1) p u cp f
  exact ⟨N,fun {_ _} a b v d => single_mass (h a b v d) (by positivity)⟩

theorem green_many (law : Law k) {r : ℕ} (rp : 0<r) {δ c : ℝ} (p : 0<δ) (u : δ≤1)
    (cp : 0<c) (small : c < guarantee r δ) :
    ∃ N : ℕ, ∀ A : Finset Pt, N ≤ A.card → Green69.AtMostOnLine k A →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ V : Traces, V.card ≤ r ∧ (∀ X ∈ V, Arc A X) ∧ c*A.card < ((V.biUnion id).card:ℝ) := by
  obtain ⟨N,h⟩ := sharp law rp p u cp small
  refine ⟨N,?_⟩
  intro A a b d
  exact attained_union (h a b (valid_all A) (d.trans (Nat.cast_le.mpr (rich_le A))))

end GreenProfile
end
