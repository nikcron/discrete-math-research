import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-! # Local ratio lists cannot explain quadratic collinearity in a capped planar set

For every k, L and D there is an explicit threshold beyond which every n-point set with at most k points per line, and every assignment of nontrivial local ratios of total list size at most L n, have fewer than n²/D incidences in those lists. If the Green 69 count is at least n²/D, more than n²/(2D) of its ordered pairs survive after removing every witness triple that has a locally popular ratio in any of the six orientations. Uses fourth moments and an elementary popular-difference argument with Plünnecke and a simultaneous pigeonhole map. These conclusions hold without any assumption about a cubic. -/

open scoped Classical
open Finset
noncomputable section

namespace GreenRatios

abbrev P := ℝ × ℝ
abbrev Hom := ℝ × P

def act (g : Hom) (x : P) := g.1 • x + g.2

def center (g : Hom) : P := (1-g.1)⁻¹ • g.2

def based (S : Finset P) (g : Hom) : Prop :=
  g.1 ≠ 0 ∧ g.1 ≠ 1 ∧ center g ∈ S

def hits (S : Finset P) (g : Hom) := S.filter fun x => act g x ∈ S

def mass (S : Finset P) (g : Hom) := (hits S g).offDiag.card

def inputs (S : Finset P) (g : Hom) := (hits S g).erase (center g)

def outputs (S : Finset P) (g : Hom) := (inputs S g).image (act g)

def deg (S : Finset P) (g : Hom) := (inputs S g).card

lemma act_sub (g : Hom) (x y : P) : act g x - act g y = g.1 • (x-y) := by
  simp only [act,smul_sub,add_sub_add_right_eq_sub]

lemma act_inj {g : Hom} (h : g.1 ≠ 0) : Function.Injective (act g) := fun x y e => by
  have := (act_sub g x y).symm.trans (sub_eq_zero.mpr e)
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left h)

lemma centered {g : Hom} (h : g.1 ≠ 1) : act g (center g) = center g := by
  have a : (1-g.1) • center g = g.2 := smul_inv_smul₀ (sub_ne_zero.mpr h.symm) _
  rw [sub_smul,one_smul] at a
  exact add_eq_of_eq_sub' a.symm

lemma only_center {g : Hom} {x : P} (h : g.1 ≠ 1) (he : act g x=x) : center g=x := by
  have e : (1-g.1) • x = g.2 := by rw [sub_smul,one_smul,sub_eq_iff_eq_add']; exact he.symm
  unfold center
  rw [← e,inv_smul_smul₀ (sub_ne_zero.mpr h.symm)]

lemma hom_ext {g h : Hom} {x : P} (a : g.1=h.1) (b : act g x=act h x) : g=h := by
  unfold act at b
  rw [a] at b
  exact Prod.ext a (add_left_cancel b)

lemma hom_two {g h : Hom} {x y : P} (ne : x ≠ y)
    (a : act g x=act h x) (b : act g y=act h y) : g=h := by
  apply hom_ext _ a
  apply smul_left_injective ℝ (sub_ne_zero.mpr ne)
  change g.1 • (x-y) = h.1 • (x-y)
  rw [← act_sub,← act_sub,a,b]

lemma line_bound {S T : Finset P} {k : ℕ} (h : Green69.AtMostOnLine k S) (ts : T ⊆ S)
    (a v : P) (onLine : ∀ x ∈ T, ∃ t : ℝ, x=t • v+a) : T.card ≤ k := by
  apply h _ ts
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  exact ⟨a,v,onLine⟩

lemma count_flip {ι κ : Type} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : ι → Finset κ) (sub : ∀ i ∈ s, f i ⊆ t) :
    ∑ i ∈ s, (f i).card = ∑ j ∈ t, (s.filter fun i => j ∈ f i).card := by
  classical
  conv_rhs =>
    enter [2,j]
    rw [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_eq_right.mpr (sub i hi)]

lemma mass_deg {S : Finset P} {g : Hom} (h : based S g) :
    deg S g^2 ≤ mass S g := by
  have hc : center g ∈ hits S g := mem_filter.mpr ⟨h.2.2,by rw [centered h.2.1]; exact h.2.2⟩
  have e : (hits S g).card=(inputs S g).card+1 := (card_erase_add_one hc).symm
  rw [deg,mass,offDiag_card,e]
  apply Nat.le_sub_of_add_le
  nlinarith

lemma out_size (S : Finset P) {g : Hom} (h : g.1 ≠ 0) :
    (outputs S g).card = deg S g := card_image_of_injective _ (act_inj h)

lemma weigh_fibers {ι κ : Type} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : ι → κ) (w : κ → ℕ) (h : ∀ i ∈ s, f i ∈ t) :
    ∑ i ∈ s, w (f i) = ∑ z ∈ t, (s.filter (fun i => f i=z)).card*w z := by
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

lemma weigh_le {ι κ : Type} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : ι → κ) (w : κ → ℕ) {k : ℕ} (h : ∀ i ∈ s, f i ∈ t)
    (hcap : ∀ y ∈ t, (s.filter fun i => f i=y).card ≤ k) :
    ∑ i ∈ s, w (f i) ≤ k*∑ y ∈ t, w y := by
  rw [weigh_fibers s t f w h,mul_sum]
  exact sum_le_sum fun y hy => Nat.mul_le_mul_right _ (hcap y hy)

def diff (z : P × P) : P := z.1-z.2

def diffSet (S : Finset P) := (S ×ˢ S).image diff

def copies (S : Finset P) (v : P) := (S ×ˢ S).filter fun z => diff z=v

def energy (S : Finset P) := ∑ d ∈ diffSet S, (copies S d).card^2

lemma count_copies (S : Finset P) (v : P) : (copies S v).card ≤ S.card := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  intro a ha b hb ab
  have e : a.1-a.2=b.1-b.2 := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  rw [ab] at e
  exact Prod.ext ab (by simpa using congrArg (fun z => b.1-z) e)

lemma outside_zero {S : Finset P} {v : P} (h : v ∉ diffSet S) : (copies S v).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro a ha
  exact h (mem_image.mpr ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)

lemma all_copies (S : Finset P) : ∑ d ∈ diffSet S, (copies S d).card = S.card^2 := by
  unfold copies diffSet
  rw [← card_eq_sum_card_fiberwise (s:=S ×ˢ S) (f:=diff) (fun _ hx => mem_image_of_mem diff hx),
    card_product,pow_two]

lemma energy_le (S : Finset P) : energy S ≤ S.card^3 := by
  calc
    _ ≤ ∑ d ∈ diffSet S, (copies S d).card*S.card :=
      sum_le_sum (fun d _ => by rw [pow_two]; exact Nat.mul_le_mul_left _ (count_copies S d))
    _ = _ := by rw [← sum_mul,all_copies]; ring

lemma energy_ge (S : Finset P) : S.card^2 ≤ energy S := by
  rw [← all_copies]
  exact sum_le_sum fun d _ => Nat.le_self_pow (by decide) _

lemma energy_subset (S T : Finset P) : (∑ d ∈ T, (copies S d).card^2) ≤ energy S := by
  calc
    _ = ∑ d ∈ T ∩ diffSet S, (copies S d).card^2 := by
      symm
      exact sum_subset inter_subset_left fun x h hx => by
        rw [outside_zero (by intro h';exact hx (mem_inter.mpr ⟨h,h'⟩))]; simp
    _ ≤ _ := sum_le_sum_of_subset inter_subset_right

lemma energy_slope (S : Finset P) {a : ℝ} (ha : a ≠ 0) :
    (∑ z ∈ S ×ˢ S, (copies S (a • diff z)).card) ≤ energy S := by
  rw [weigh_fibers (S ×ˢ S) (diffSet S) diff (fun d => (copies S (a • d)).card)
    (fun _ hz => mem_image_of_mem diff hz)]
  have he : (∑ d ∈ diffSet S, (copies S (a • d)).card^2) ≤ energy S := by
    refine le_trans ?_ (energy_subset S ((diffSet S).image (fun d => a • d)))
    rw [sum_image (smul_right_injective _ ha).injOn]
  apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
  rw [mul_sum]
  refine le_trans ?_ ((Nat.add_le_add (le_refl (energy S)) he).trans (by omega))
  unfold energy at *
  rw [← sum_add_distrib]
  exact sum_le_sum fun d _ => by
    change 2*((copies S d).card*(copies S (a • d)).card) ≤ _
    zify
    nlinarith [sq_nonneg ((↑(copies S d).card:ℤ)-(copies S (a • d)).card)]

variable {S : Finset P} {G : Finset Hom} {k : ℕ}

lemma input_subset (S : Finset P) (g : Hom) : inputs S g ⊆ S :=
  fun _ h => (mem_filter.mp (mem_erase.mp h).2).1

lemma out_subset (S : Finset P) (g : Hom) : outputs S g ⊆ S := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (mem_erase.mp hy).2).2

lemma mass_count (S : Finset P) (G : Finset Hom) :
    ∑ g ∈ G, mass S g =
    ∑ z ∈ S.offDiag, (G.filter fun g => z ∈ (hits S g).offDiag).card := by
  exact count_flip G S.offDiag (fun g => (hits S g).offDiag) (by
    intro g _ z hz
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hz
    exact mem_offDiag.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,hxy⟩)

lemma slope_mass {a : ℝ} (ha : a ≠ 0) (hG : ∀ g ∈ G, g.1=a) :
    ∑ g ∈ G, mass S g ≤ energy S := by
  rw [mass_count]
  apply le_trans _ (energy_slope S ha)
  have ss : S.offDiag ⊆ S ×ˢ S := fun _ h =>
    mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
  apply le_trans _ (sum_le_sum_of_subset ss)
  apply sum_le_sum
  intro z hz
  apply card_le_card_of_injOn (fun g : Hom => (act g z.1,act g z.2))
  · intro g hg
    obtain ⟨hg',hx⟩ := mem_filter.mp hg
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩,?_⟩
    change act g z.1 - act g z.2=a • (z.1-z.2)
    rw [act_sub,hG g hg']
  · intro g hg h hh e
    exact hom_two (mem_offDiag.mp hz).2.2 (congrArg Prod.fst e) (congrArg Prod.snd e)

lemma total_mass (cap : Green69.AtMostOnLine k S) (G : Finset Hom) :
    ∑ g ∈ G, mass S g ≤ k*S.card^3 := by
  rw [mass_count]
  have size : S.offDiag.card ≤ S.card^2 := by rw [offDiag_card,pow_two]; omega
  calc
    _ ≤ ∑ _ ∈ S.offDiag, S.card*k := by
      apply sum_le_sum
      intro z hz
      let F := G.filter fun g => z ∈ (hits S g).offDiag
      have valid (g : Hom) (hg : g ∈ F) : act g z.1 ∈ S ∧ act g z.2 ∈ S := by
        obtain ⟨a,b,_⟩ := mem_offDiag.mp (mem_filter.mp hg).2
        exact ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩
      change F.card ≤ S.card*k
      rw [card_eq_sum_card_fiberwise (s:=F) (t:=S) (f:=fun g => act g z.2)
        (fun g hg => (valid g hg).2)]
      apply sum_le_card_nsmul
      intro y _
      let B := F.filter fun g => act g z.2=y
      let T := B.image fun g => act g z.1
      have inj : Set.InjOn (fun g => act g z.1) (↑B) := fun g hg h hh e =>
        hom_two (mem_offDiag.mp hz).2.2 e ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
      rw [← card_image_of_injOn inj]
      apply line_bound cap _ y (z.1-z.2)
      · intro w hw
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
        refine ⟨g.1,?_⟩
        rw [← act_sub,← (mem_filter.mp hg).2,sub_add_cancel]
      · intro w hw
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
        exact (valid g (mem_filter.mp hg).1).1
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ size).trans (by ring_nf; exact le_rfl)

lemma center_mass (cap : Green69.AtMostOnLine k S) {p : P}
    (hG : ∀ g ∈ G, based S g) (hp : ∀ g ∈ G, center g=p) :
    ∑ g ∈ G, deg S g^2 ≤ k*S.card^2 := by
  have one : ∑ g ∈ G, deg S g ≤ S.card*k := by
    unfold deg
    rw [count_flip _ S (inputs S) (fun g _ => input_subset S g)]
    apply sum_le_card_nsmul
    intro x _
    let B := G.filter fun g => x ∈ inputs S g
    have fixes (g) (hg : g ∈ B) : act g p=p := by
      have h := (mem_filter.mp hg).1
      rw [← hp g h,centered (hG g h).2.1]
    have inj : Set.InjOn (fun g => act g x) (↑B) := by
      intro g hg h hh e
      have ne : x ≠ p := by
        rw [← hp g (mem_filter.mp hg).1]
        exact (mem_erase.mp (mem_filter.mp hg).2).1
      exact hom_two ne e ((fixes _ hg).trans (fixes _ hh).symm)
    rw [← card_image_of_injOn inj]
    apply line_bound cap _ p (x-p)
    · intro w hw
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
      exact ⟨g.1,by rw [← act_sub,fixes g hg,sub_add_cancel]⟩
    · intro w hw
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
      exact (mem_filter.mp (mem_erase.mp (mem_filter.mp hg).2).2).2
  calc
    _ ≤ ∑ g ∈ G, deg S g*S.card := sum_le_sum (fun g _ => by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (card_le_card (input_subset S g)))
    _ ≤ _ := by
      rw [← sum_mul]
      exact (Nat.mul_le_mul_right _ one).trans (by ring_nf; exact le_rfl)

-- The idea of using the two quotients simultaneously comes from
-- PencilHomothety.concentrated_slope. Here we retain their multiplicities
-- and recover both maps from just one center.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R3.H3.R1.H2.lean#L2257-L2480 (via LTS Wiki)
def leftQ (g h : Hom) : Hom := (g.1/h.1,h.1⁻¹ • (g.2-h.2))

def rightQ (g h : Hom) : Hom := (g.1/h.1,g.2-(g.1/h.1) • h.2)

def lab (w : Hom × Hom) := (leftQ w.1 w.2,rightQ w.1 w.2)

def good (w : Hom × Hom) : Prop := w.1.1 ≠ w.2.1 ∧ center w.1 ≠ center w.2

lemma left_act (g h : Hom) (hh : h.1 ≠ 0) (x : P) :
    act h (act (leftQ g h) x) = act g x := by
  simp only [act,leftQ,smul_add,smul_smul,mul_div_cancel₀ _ hh,mul_inv_cancel₀ hh,
    one_smul]
  abel

lemma right_act (g h : Hom) (hh : h.1 ≠ 0) (x : P) :
    act (rightQ g h) (act h x) = act g x := by
  simp only [act,rightQ,smul_add,smul_smul,div_mul_cancel₀ _ hh]
  abel

lemma center_on {g : Hom} {x y : P} (hg : g.1 ≠ 1) (e : act g x=y) :
    center g=(1-g.1)⁻¹ • (y-x) + x := by
  have t : y-x=g.2-(1-g.1) • x := by rw [← e,act,sub_smul,one_smul]; abel
  rw [t,smul_sub,inv_smul_smul₀ (sub_ne_zero.mpr hg.symm),sub_add_cancel]
  rfl

variable {G : Finset Hom} {S : Finset P} {k : ℕ}

lemma joint {g h : Hom} (hg : based S g) (hh : based S h) (w : good (g,h)) :
    let x := center (leftQ g h)
    let y := center (rightQ g h)
    act g x = y ∧ act h x = y ∧ x ≠ y := by
  let x := center (leftQ g h)
  let y := center (rightQ g h)
  change act g x = y ∧ act h x = y ∧ x ≠ y
  have hr : g.1/h.1 ≠ 1 := fun e => w.1 ((div_eq_one_iff_eq hh.1).mp e)
  have he : act h x=act g x := by
    have := left_act g h hh.1 x
    rw [show act (leftQ g h) x=x from centered hr] at this
    exact this
  have eh : act h x=y := by
    symm
    apply only_center hr
    rw [right_act g h hh.1,he]
  refine ⟨he.symm.trans eh,eh,?_⟩
  intro xy
  have ef := eh.trans xy.symm
  exact w.2 ((only_center hg.2.1 (he.symm.trans ef)).trans (only_center hh.2.1 ef).symm)

lemma joint_fiber (cap : Green69.AtMostOnLine k S) (hG : ∀ g ∈ G, based S g)
    (u v : Hom) :
    (((G ×ˢ G).filter good).filter fun w => lab w=(u,v)).card ≤ k := by
  let B := ((G ×ˢ G).filter good).filter fun w => lab w=(u,v)
  have left (a : Hom × Hom) (ha : a ∈ B) : based S a.1 :=
    hG _ (mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have right (a : Hom × Hom) (ha : a ∈ B) : based S a.2 :=
    hG _ (mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
  have maps (a : Hom × Hom) (ha : a ∈ B) :
      act a.1 (center u)=center v ∧ act a.2 (center u)=center v ∧ center u ≠ center v := by
    have e : leftQ a.1 a.2=u ∧ rightQ a.1 a.2=v := Prod.mk.inj (mem_filter.mp ha).2
    rw [← e.1,← e.2]
    exact joint (left a ha) (right a ha) (mem_filter.mp (mem_filter.mp ha).1).2
  have inj : Set.InjOn (fun a : Hom × Hom => center a.1) (↑B) := by
    intro a ha b hb eq
    change center a.1=center b.1 at eq
    have ne : center u ≠ center a.1 := by
      intro hx
      exact (maps a ha).2.2 (by rw [← (maps a ha).1,hx,centered (left a ha).2.1])
    have first : a.1=b.1 := hom_two ne
      ((maps a ha).1.trans (maps b hb).1.symm) (by
        rw [centered (left a ha).2.1,eq,centered (left b hb).2.1])
    have same : leftQ a.1 a.2=leftQ b.1 b.2 :=
      congrArg Prod.fst ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [first] at same
    have e : b.1.1/a.2.1=b.1.1/b.2.1 := congrArg Prod.fst same
    rw [div_eq_mul_inv,div_eq_mul_inv] at e
    have scale : a.2.1=b.2.1 := inv_injective (mul_left_cancel₀ (left b hb).1 e)
    exact Prod.ext first (hom_ext scale ((maps a ha).2.1.trans (maps b hb).2.1.symm))
  change B.card ≤ k
  rw [← card_image_of_injOn inj]
  refine line_bound cap ?_ (center u) (center v-center u) ?_
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact (left a ha).2.2
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact ⟨_,center_on (left a ha).2.1 (maps a ha).1⟩

variable {S : Finset P} {G : Finset Hom} {k : ℕ}

lemma label_budget (cap : Green69.AtMostOnLine k S) (hG : ∀ g ∈ G, based S g) :
    (∑ z ∈ (G ×ˢ G).filter good, mass S (leftQ z.1 z.2)*mass S (rightQ z.1 z.2))
      ≤ k^2*S.card^3*energy S := by
  let T := (G ×ˢ G).filter good
  let U := T.image fun z => leftQ z.1 z.2
  let V := T.image fun z => rightQ z.1 z.2
  let E := (U ×ˢ V).filter fun z => z.1.1=z.2.1
  let W := fun z : Hom × Hom => mass S z.1 * mass S z.2
  have labE (z) (hz : z ∈ T) : lab z ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,rfl⟩
  have small : (∑ z ∈ E, W z) ≤ (k*S.card^3)*energy S := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (total_mass cap U))
    unfold E W
    rw [sum_filter,sum_product,sum_mul]
    apply sum_le_sum
    intro u hu
    have hu0 : u.1 ≠ 0 := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      obtain ⟨hg,hh⟩ := mem_product.mp (mem_filter.mp hz).1
      exact div_ne_zero (hG _ hg).1 (hG _ hh).1
    change (∑ v ∈ V, if u.1=v.1 then mass S u * mass S v else 0) ≤ _
    rw [← sum_filter,← mul_sum]
    exact Nat.mul_le_mul_left _ (slope_mass hu0 (fun _ hv => (mem_filter.mp hv).2.symm))
  calc
    _ = ∑ z ∈ T, W (lab z) := rfl
    _ ≤ k * ∑ z ∈ E, W z := weigh_le _ _ _ _ labE (fun w _ => joint_fiber cap hG w.1 w.2)
    _ ≤ k * (k*S.card^3*energy S) := Nat.mul_le_mul_left _ small
    _ = _ := by ring

lemma common_inputs {g h : Hom} (S : Finset P) (hh : h.1 ≠ 0) :
    (inputs S g ∩ inputs S h).card ≤ (hits S (rightQ g h)).card := by
  apply card_le_card_of_injOn (act h) _ (act_inj hh).injOn
  intro x hx
  obtain ⟨hg,hy⟩ := mem_inter.mp hx
  apply mem_filter.mpr
  rw [right_act g h hh]
  exact ⟨(mem_filter.mp (mem_erase.mp hy).2).2,(mem_filter.mp (mem_erase.mp hg).2).2⟩

lemma common_outputs {g h : Hom} (S : Finset P) (hh : h.1 ≠ 0) :
    (outputs S g ∩ outputs S h).card ≤ (hits S (leftQ g h)).card := by
  refine le_trans ?_ (card_image_le (s:=hits S (leftQ g h)) (f:=act g))
  apply card_le_card
  intro y hy
  obtain ⟨a,b⟩ := mem_inter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp a
  obtain ⟨v,hv,he⟩ := mem_image.mp b
  have eq : act (leftQ g h) x = v := act_inj hh ((left_act g h hh x).trans he.symm)
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨input_subset S g hx, by rw [eq]; exact input_subset S h hv⟩,rfl⟩

lemma rectangles {ι κ : Type} [DecidableEq κ] (G : Finset ι) (T : Finset κ)
    (R : ι → Finset κ) (w : ι → ℕ) (sub : ∀ i ∈ G, R i ⊆ T) :
    (∑ i ∈ G, w i * (R i).card)^2 ≤
      T.card * ∑ z ∈ G ×ˢ G, w z.1*w z.2 * (R z.1 ∩ R z.2).card := by
  let L (i : ι) (x : κ) := if x ∈ R i then w i else 0
  have sm (i : ι) (hi : i ∈ G) : ∑ x ∈ T, L i x=w i*(R i).card := by
    unfold L
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i hi),sum_const,smul_eq_mul,mul_comm]
  have dot (z : ι × ι) (hz : z ∈ G ×ˢ G) :
      ∑ x ∈ T, L z.1 x*L z.2 x=w z.1*w z.2*(R z.1 ∩ R z.2).card := by
    have e : T.filter (fun x => x ∈ R z.1 ∩ R z.2)=R z.1 ∩ R z.2 :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr
        (inter_subset_left.trans (sub z.1 (mem_product.mp hz).1)))
    calc
      _ = ∑ x ∈ T, if x ∈ R z.1 ∩ R z.2 then w z.1*w z.2 else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ R z.1 <;> by_cases hy : x ∈ R z.2 <;> simp [L,hx,hy]
      _ = _ := by rw [← sum_filter,e,sum_const,smul_eq_mul,mul_comm]
  have a : ∑ x ∈ T, ∑ i ∈ G, L i x = ∑ i ∈ G, w i*(R i).card :=
    sum_comm.trans (sum_congr rfl sm)
  have b : ∑ x ∈ T, (∑ i ∈ G, L i x)^2 =
      ∑ z ∈ G ×ˢ G, w z.1*w z.2 * (R z.1 ∩ R z.2).card := by
    rw [← sum_congr (rfl : G ×ˢ G = G ×ˢ G) dot,sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_product,sq,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => 1) (fun x => ∑ i ∈ G, L i x)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,a,b] at cs
  exact cs

def overlap (S : Finset P) (w : Hom × Hom) :=
  (inputs S w.1 ∩ inputs S w.2).card * (outputs S w.1 ∩ outputs S w.2).card

def fourth (S : Finset P) (G : Finset Hom) := ∑ g ∈ G, (deg S g)^4

lemma load_bound {S : Finset P} {G : Finset Hom} (hG : ∀ g ∈ G, based S g) :
    (fourth S G)^2 ≤ S.card^2 *
      ∑ z ∈ G ×ˢ G, deg S z.1^2 * deg S z.2^2 * overlap S z := by
  let R (g : Hom) := inputs S g ×ˢ outputs S g
  have hs : ∀ g ∈ G, R g ⊆ S ×ˢ S := fun g _ =>
    product_subset_product (input_subset S g) (out_subset S g)
  have a : fourth S G = ∑ i ∈ G, deg S i^2 * (R i).card := by
    apply sum_congr rfl
    intro g hg
    unfold R
    rw [card_product,out_size S (hG _ hg).1,show (inputs S g).card=deg S g by rfl]
    ring
  rw [a,show S.card^2=(S ×ˢ S).card by rw [card_product,sq]]
  refine (rectangles G _ R (fun g => deg S g^2) hs).trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro z _
  have E : R z.1 ∩ R z.2 =
      (inputs S z.1 ∩ inputs S z.2) ×ˢ (outputs S z.1 ∩ outputs S z.2) := by
    ext x
    simp only [R,mem_inter,mem_product]
    tauto
  rw [E,card_product,overlap]

variable {S : Finset P} {G : Finset Hom} {k : ℕ}

lemma equal_class {ι : Type} [DecidableEq ι] (S : Finset P) (G : Finset Hom)
    (f : Hom → ι) (B : ℕ) (h : ∀ i ∈ G, (∑ j ∈ G with f j=f i, deg S j^2) ≤ B) :
    (∑ z ∈ G ×ˢ G, if f z.2=f z.1 then deg S z.1^3*deg S z.2^3 else 0)
      ≤ fourth S G * B := by
  let L (i j : Hom) := if f j=f i then deg S i^4*deg S j^2 else 0
  have one : (∑ i ∈ G, ∑ j ∈ G, L i j) ≤ fourth S G*B := by
    rw [fourth,sum_mul]
    apply sum_le_sum
    intro i hi
    unfold L
    rw [← sum_filter,← mul_sum]
    exact Nat.mul_le_mul_left _ (h i hi)
  have both : (∑ z ∈ G ×ˢ G, (L z.1 z.2+L z.2 z.1)) ≤ 2*(fourth S G*B) := by
    rw [sum_add_distrib,sum_product,sum_product,two_mul]
    exact Nat.add_le_add one (sum_comm.trans_le one)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
  rw [mul_sum]
  apply le_trans _ both
  apply sum_le_sum
  intro z _
  by_cases e : f z.2=f z.1
  · simp only [L,if_pos e,if_pos e.symm]
    have aux (a b : ℕ) : 2*(a^3*b^3) ≤ a^4*b^2+b^4*a^2 := by
      zify
      nlinarith [sq_nonneg ((a:ℤ)^2*b-(a:ℤ)*b^2)]
    exact aux _ _
  · simp only [if_neg e,mul_zero,Nat.zero_le]

lemma same_slope (S : Finset P) (G : Finset Hom) (hG : ∀ g ∈ G, based S g) :
    (∑ z ∈ G ×ˢ G, if z.2.1=z.1.1 then deg S z.1^3*deg S z.2^3 else 0)
      ≤ fourth S G * energy S := by
  refine equal_class S G Prod.fst _ ?_
  intro i hi
  refine le_trans ?_ (slope_mass (hG i hi).1
    (G:=G.filter (fun j => j.1=i.1)) (fun _ hj => (mem_filter.mp hj).2))
  exact sum_le_sum fun j hj => mass_deg (hG j (mem_filter.mp hj).1)

lemma same_center (cap : Green69.AtMostOnLine k S) (hG : ∀ g ∈ G, based S g) :
    (∑ z ∈ G ×ˢ G, if center z.2=center z.1 then deg S z.1^3*deg S z.2^3 else 0)
      ≤ fourth S G * (k*S.card^2) := by
  refine equal_class S G center _ ?_
  intro i _
  exact center_mass cap (p:=center i) (fun _ h => hG _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)

lemma pairs_sq {a b n L R : ℕ}
    (hl : a ≤ L) (hr : b ≤ R) (ha : a ≤ n) (hb : b ≤ n) :
    (a*b-n)^2 ≤ 4*((L*L-L)*(R*R-R)) := by
  by_cases lo : a*b ≤ n
  · simp [Nat.sub_eq_zero_of_le lo]
  have aa : 2 ≤ a := by
    by_contra! h
    exact lo ((Nat.mul_le_mul_right b (show a ≤ 1 by omega)).trans (by simpa using hb))
  have bb : 2 ≤ b := by
    by_contra! h
    exact lo ((Nat.mul_le_mul_left a (show b ≤ 1 by omega)).trans (by simpa using ha))
  have cut {x z : ℕ} (h : 2 ≤ x) (q : x ≤ z) : x^2 ≤ 2*(z*z-z) := by
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    nlinarith
  calc
    _ ≤ (a*b)^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul (cut aa hl) (cut bb hr)
    _ = _ := by ring

lemma bound_excess (cap : Green69.AtMostOnLine k S) (hG : ∀ g ∈ G, based S g) :
    ∑ z ∈ (G ×ˢ G).filter good, (overlap S z-S.card)^2 ≤
        4*(k^2*S.card^3*energy S) := by
  apply le_trans _ (Nat.mul_le_mul_left 4 (label_budget cap hG))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  have hb := (hG z.2 (mem_product.mp (mem_filter.mp hz).1).2).1
  rw [overlap,mass,mass,offDiag_card,offDiag_card,mul_comm
    ((hits S (leftQ z.1 z.2)).card * _ - _)]
  exact pairs_sq (common_inputs S hb) (common_outputs S hb)
    (card_le_card (inter_subset_left.trans (input_subset S z.1)))
    (card_le_card (inter_subset_left.trans (out_subset S z.1)))

lemma finish_bound {q n k e b : ℕ} (hk : 1 ≤ k)
    (lo : n^2 ≤ e) (hi : e ≤ n^3)
    (load : q^2 ≤ n^2 * (n*(k*n^3)^2 + q*e + q*(k*n^2) + b))
    (small : b^2 ≤ q^2*(4*(k^2*n^3*e))) :
    q^2 ≤ 25*k^2*n^7*e := by
  by_contra! h
  have pq : 0 < q^2 := lt_of_le_of_lt (by positivity) h
  have h1 : 25*(k^2*n^9) < q^2 := by
    refine lt_of_le_of_lt ?_ h
    calc
      _ = 25*k^2*n^7*n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  have h2 : 5*(n^2*q*e) < q^2 := by
    have H : (5*(n^2*q*e))^2 < (q^2)^2 := by
      calc
        _ = 25*1*n^4*e*q^2*e := by ring
        _ ≤ 25*k^2*n^4*n^3*q^2*e := by gcongr; nlinarith
        _ = (25*k^2*n^7*e)*q^2 := by ring
        _ < (q^2)^2 := by rw [sq (q^2)]; exact Nat.mul_lt_mul_of_pos_right h pq
    exact lt_of_not_ge fun c => H.not_ge (Nat.pow_le_pow_left c 2)
  have h3 : 5*(k*n^4*q) < q^2 := by
    have H : (5*(k*n^4*q))^2 < (q^2)^2 := by
      calc
        _ = 25*k^2*n^8*q^2 := by ring
        _ ≤ 25*k^2*n^9*q^2 := by
          by_cases hn : n=0
          · simp [hn]
          gcongr <;> omega
        _ < (q^2)^2 := by
          rw [sq (q^2)]
          exact Nat.mul_lt_mul_of_pos_right (by convert h1 using 1;ring) pq
    exact lt_of_not_ge fun c => H.not_ge (Nat.pow_le_pow_left c 2)
  have h4 : 5*(n^2*b) < 2*q^2 := by
    have H : (5*(n^2*b))^2 < (2*q^2)^2 := by
      calc
        _ = 25*n^4*b^2 := by ring
        _ ≤ 25*n^4*(q^2*(4*(k^2*n^3*e))) := Nat.mul_le_mul_left _ small
        _ = 4*q^2*(25*k^2*n^7*e) := by ring
        _ < 4*q^2*q^2 := Nat.mul_lt_mul_of_pos_left h (by positivity)
        _ = _ := by ring
    exact lt_of_not_ge fun c => H.not_ge (Nat.pow_le_pow_left c 2)
  linarith only [h1,h2,h3,h4,load,pq]

variable {S : Finset P} {G : Finset Hom} {k : ℕ}

def wt (S : Finset P) (z : Hom × Hom) := deg S z.1^2 * deg S z.2^2

def excess (S : Finset P) (G : Finset Hom) :=
  ∑ z ∈ (G ×ˢ G).filter good, wt S z * (overlap S z-S.card)

lemma sum_grid {ι : Type} (G : Finset ι) (f : ι → ℕ) :
    (∑ z ∈ G ×ˢ G, f z.1*f z.2) = (∑ g ∈ G, f g)^2 := by
  rw [sum_product,sq,sum_mul]
  exact sum_congr rfl fun i _ => (mul_sum G f (f i)).symm

lemma excess_sq (cap : Green69.AtMostOnLine k S) (hG : ∀ g ∈ G, based S g) :
    excess S G^2 ≤ fourth S G^2 * (4*(k^2*S.card^3*energy S)) := by
  have one : ∑ z ∈ (G ×ˢ G).filter good, wt S z^2 ≤ fourth S G^2 := by
    refine le_trans (sum_le_sum_of_subset (filter_subset _ _)) ?_
    unfold fourth
    rw [← sum_grid]
    exact sum_le_sum fun z _ => by unfold wt; ring_nf; exact le_rfl
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (Nat.mul_le_mul one (bound_excess cap hG))

lemma dominate {z : Hom × Hom} (hb : based S z.2) :
    wt S z * overlap S z ≤
      S.card * wt S z +
      (if z.2.1=z.1.1 then deg S z.1^3*deg S z.2^3 else 0) +
      (if center z.2=center z.1 then deg S z.1^3*deg S z.2^3 else 0) +
      (if good z then wt S z * (overlap S z-S.card) else 0) := by
  have bound : wt S z * overlap S z ≤ deg S z.1^3 * deg S z.2^3 := by
    have d1 : (inputs S z.1 ∩ inputs S z.2).card ≤ deg S z.1 :=
      card_le_card inter_subset_left
    have d2 : (outputs S z.1 ∩ outputs S z.2).card ≤ deg S z.2 :=
      (card_le_card inter_subset_right).trans_eq (out_size S hb.1)
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul d1 d2)).trans (by unfold wt; ring_nf; exact le_rfl)
  by_cases h : good z
  · rw [if_pos h,mul_comm S.card]
    have := Nat.mul_le_mul_left (wt S z) (show overlap S z ≤ S.card+(overlap S z-S.card) by omega)
    rw [mul_add] at this
    omega
  · unfold good at h
    by_cases h1 : z.2.1=z.1.1
    · rw [if_pos h1]
      omega
    · have h2 : center z.2=center z.1 := by by_contra ht; exact h ⟨Ne.symm h1,Ne.symm ht⟩
      rw [if_pos h2]
      omega

lemma divide_bound (cap : Green69.AtMostOnLine k S) (hG : ∀ g ∈ G, based S g) :
    fourth S G^2 ≤ S.card^2 * (S.card*(k*S.card^3)^2 +
      fourth S G*energy S + fourth S G*(k*S.card^2) + excess S G) := by
  have B : (∑ z ∈ G ×ˢ G, S.card * wt S z) ≤ S.card*(k*S.card^3)^2 := by
    unfold wt
    rw [← mul_sum,sum_grid G (fun g => deg S g^2)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((sum_le_sum fun g hg => mass_deg (hG g hg)).trans (total_mass cap G)) 2)
  apply (load_bound hG).trans
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum fun z hz => dominate (z:=z) (hG _ (mem_product.mp hz).2))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,excess,sum_filter]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add B (same_slope _ _ hG))
    (same_center cap hG)) le_rfl

variable {S : Finset P} {G : Finset Hom} {k : ℕ}

/-- A uniform fourth moment for arbitrary finite families of ratios based
at any subset of the marked points. There is no cap on the number of slopes
attached to a center. -/
theorem fourth_bound (hk : 1 ≤ k) (cap : Green69.AtMostOnLine k S)
    (hG : ∀ g ∈ G, based S g) :
    (fourth S G)^2 ≤ 25*k^2*S.card^7*energy S :=
  finish_bound hk (energy_ge S) (energy_le S) (divide_bound cap hG) (excess_sq cap hG)

lemma power_two {ι : Type} (G : Finset ι) (d : ι → ℕ) :
    (∑ i ∈ G, d i)^2 ≤ G.card * ∑ i ∈ G, (d i)^2 := by
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq G (fun _ => 1) d

lemma power_four {ι : Type} (G : Finset ι) (d : ι → ℕ) :
    (∑ i ∈ G, d i)^4 ≤ G.card^3 * ∑ i ∈ G, (d i)^4 := by
  calc
    _ = ((∑ i ∈ G, d i)^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (power_two G d) 2
    _ = G.card^2 * (∑ i ∈ G, d i^2)^2 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (power_two G (fun i => d i^2))
    _ = _ := by
      simp only [← pow_mul]
      ring

def dilate (p : P) (r : ℝ) : Hom := (r,(1-r) • p)

lemma act_dilate (p x : P) (r : ℝ) : act (dilate p r) x = r • (x-p) + p := by
  simp only [dilate,act,sub_smul,one_smul,smul_sub]
  abel

lemma center_dilate (p : P) {r : ℝ} (h : r ≠ 1) : center (dilate p r) = p :=
  inv_smul_smul₀ (sub_ne_zero.mpr h.symm) _

def degreeAt (S : Finset P) (p : P) (r : ℝ) :=
  ((S.erase p).filter (fun x => r • (x-p)+p ∈ S)).card

lemma degree_eq (S : Finset P) (p : P) {r : ℝ} (h : r ≠ 1) :
    deg S (dilate p r) = degreeAt S p r := by
  unfold deg inputs hits degreeAt
  rw [center_dilate p h]
  congr 1
  ext x
  simp only [mem_erase,mem_filter,act_dilate,and_assoc]

def maps (S : Finset P) (R : P → Finset ℝ) :=
  S.biUnion fun p => (R p).image (dilate p)

def genuine (S : Finset P) (R : P → Finset ℝ) :=
  ∀ p ∈ S, ∀ r ∈ R p, r ≠ 0 ∧ r ≠ 1

def incidence (S : Finset P) (R : P → Finset ℝ) :=
  ∑ p ∈ S, ∑ r ∈ R p, degreeAt S p r

lemma maps_based {R : P → Finset ℝ} (h : genuine S R) : ∀ g ∈ maps S R, based S g := by
  intro g hg
  obtain ⟨p,hp,hg⟩ := mem_biUnion.mp hg
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
  have t := h p hp r hr
  exact ⟨t.1,t.2,by rwa [center_dilate p t.2]⟩

lemma degree_total {R : P → Finset ℝ} (h : genuine S R) (f : ℕ → ℕ) :
    ∑ g ∈ maps S R, f (deg S g) = ∑ p ∈ S, ∑ r ∈ R p, f (degreeAt S p r) := by
  unfold maps
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro p hp
    rw [sum_image (show Function.Injective (dilate p) from fun i j he => congrArg Prod.fst he).injOn]
    exact sum_congr rfl fun r hr => congrArg f (degree_eq S p (h p hp r hr).2)
  · intro p hp q hq pq
    change Disjoint ((R p).image (dilate p)) ((R q).image (dilate q))
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
    obtain ⟨s,hs,eq⟩ := mem_image.mp hg'
    apply pq
    rw [← center_dilate p (h p hp r hr).2,← eq,center_dilate q (h q hq s hs).2]

theorem local_fourth (hk : 1 ≤ k) (cap : Green69.AtMostOnLine k S)
    {R : P → Finset ℝ} (h : genuine S R) :
    (∑ p ∈ S, ∑ r ∈ R p, degreeAt S p r^4)^2 ≤ 25*k^2*S.card^7*energy S := by
  rw [← degree_total h (fun a => a^4)]
  exact fourth_bound hk cap (maps_based h)

theorem local_lists (hk : 1 ≤ k) (cap : Green69.AtMostOnLine k S)
    {R : P → Finset ℝ} (h : genuine S R) :
    incidence S R^8 ≤ 25*k^2*(∑ p ∈ S, (R p).card)^6*S.card^7*energy S := by
  have count : (maps S R).card=∑ p ∈ S, (R p).card := by
    simpa using degree_total h (fun _ => 1)
  have he : incidence S R = ∑ g ∈ maps S R, deg S g :=
    (degree_total h (fun d => d)).symm
  rw [he,← count]
  calc
    _ = ((∑ g ∈ maps S R, deg S g)^4)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (power_four (maps S R) (deg S)) 2
    _ = (maps S R).card^6 * (fourth S (maps S R))^2 := by unfold fourth; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (fourth_bound hk cap (maps_based h))
    _ = _ := by ring

open scoped Pointwise

lemma bounded_growth {B : Finset P} {K : ℕ} (hB : B.Nonempty)
    (small : (B-B).card ≤ K*B.card) (m : ℕ) :
    (m • B).card ≤ K^m*B.card := by
  have h : ((B-B).card:ℚ≥0) / B.card ≤ K := by
    apply (div_le_iff₀ (by exact_mod_cast hB.card_pos : 0 < (B.card:ℚ≥0))).mpr
    exact_mod_cast small
  have := (pluennecke_ruzsa_inequality_nsmul_sub hB B m).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h m) (by positivity))
  exact_mod_cast this

lemma bounded_three {B : Finset P} {K : ℕ} (hB : B.Nonempty)
    (small : (B-B).card ≤ K*B.card) :
    (2 • B - B).card ≤ K^3*B.card := by
  have h : ((B-B).card:ℚ≥0) / B.card ≤ K := by
    apply (div_le_iff₀ (by exact_mod_cast hB.card_pos : 0 < (B.card:ℚ≥0))).mpr
    exact_mod_cast small
  have e := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 2 1
  rw [one_smul] at e
  have := e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3) (by positivity))
  exact_mod_cast this

/-- A collision of the simultaneous maps (x,a_i) ↦ (i x+a_i) puts many
successive multiples of one nonzero vector in the difference set. -/
lemma multiples {B : Finset P} {K m : ℕ} (hk : 1 ≤ K)
    (small : (B-B).card ≤ K*B.card) (big : K^(m*m) < B.card) :
    ∃ v : P, v ≠ 0 ∧ ∀ i : Fin m, i.val • v ∈ B-B := by
  have hb : 0 < B.card := by omega
  let X := B ×ˢ Fintype.piFinset (fun _ : Fin m => B)
  let Y := Fintype.piFinset (fun i : Fin m => (i.val+1) • B)
  have size : Y.card < X.card := by
    unfold X Y
    rw [card_product,Fintype.card_piFinset_const,Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : Fin m, K^m*B.card := by
        apply prod_le_prod (by intros; omega)
        intro i _
        exact (bounded_growth (card_pos.mp hb) small _).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) i.isLt))
      _ = K^(m*m)*B.card^m := by rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← pow_mul]
      _ < _ := Nat.mul_lt_mul_of_pos_right big (pow_pos hb _)
  let f (z : P × (Fin m → P)) (i : Fin m) := i.val • z.1 + z.2 i
  have maps : Set.MapsTo f (↑X) (↑Y) := by
    intro z hz
    obtain ⟨hx,ha⟩ := mem_product.mp hz
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [add_smul,one_smul]
    exact add_mem_add (nsmul_mem_nsmul hx) (Fintype.mem_piFinset.mp ha i)
  obtain ⟨z,hz,w,hw,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size maps
  have nz : z.1-w.1 ≠ 0 := by
    intro e
    have q := sub_eq_zero.mp e
    apply ne
    refine Prod.ext q (funext fun i => ?_)
    have t : i.val • z.1+z.2 i=i.val • w.1+w.2 i := congrFun eq i
    rw [q] at t
    exact add_left_cancel t
  refine ⟨_,nz,fun i => ?_⟩
  have t : i.val • z.1+z.2 i=i.val • w.1+w.2 i := congrFun eq i
  have e : i.val • (z.1-w.1)=w.2 i-z.2 i := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [t,add_comm])
  rw [e]
  exact sub_mem_sub (Fintype.mem_piFinset.mp (mem_product.mp hw).2 i)
    (Fintype.mem_piFinset.mp (mem_product.mp hz).2 i)

open scoped Pointwise

lemma pack_tube {B : Finset P} {k m : ℕ} (cap : Green69.AtMostOnLine k B)
    {v : P} (hv : v ≠ 0) (hm : ∀ i : Fin m, i.val • v ∈ B-B) :
    B.card*m ≤ (2 • B-B).card*k := by
  let X := B ×ˢ (univ : Finset (Fin m))
  let f (z : P × Fin m) := z.1 + z.2.val • v
  have maps : Set.MapsTo f (↑X) (↑(2 • B-B)) := by
    intro z hz
    obtain ⟨a,ha,b,hb,e⟩ := mem_sub.mp (hm z.2)
    unfold f
    rw [← e,← add_sub_assoc,two_nsmul]
    exact sub_mem_sub (add_mem_add (mem_product.mp hz).1 ha) hb
  have size : X.card=B.card*m := by simp [X]
  rw [← size,card_eq_sum_card_fiberwise maps]
  apply sum_le_card_nsmul
  intro y _
  let Y := X.filter fun z => f z=y
  have step (z : P × Fin m) (hz : z ∈ Y) : z.1+z.2.val • v = y := (mem_filter.mp hz).2
  have inj : Set.InjOn Prod.fst (↑Y : Set (P × Fin m)) := by
    intro z hz w hw h
    change z.1=w.1 at h
    have e := (step z hz).trans (step w hw).symm
    rw [h] at e
    have a : (z.2.val:ℝ) • v=(w.2.val:ℝ) • v := by
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
      exact add_left_cancel e
    exact Prod.ext h (Fin.ext (by exact_mod_cast smul_left_injective ℝ hv a))
  change Y.card ≤ k
  rw [← card_image_of_injOn inj]
  refine line_bound cap ?_ y v ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine ⟨-(z.2.val:ℝ),?_⟩
    rw [neg_smul,Nat.cast_smul_eq_nsmul,← step z hz]
    abel

theorem small_difference_cap {B : Finset P} {k K : ℕ}
    (cap : Green69.AtMostOnLine k B) (hk : 1 ≤ K)
    (small : (B-B).card ≤ K*B.card) :
    B.card ≤ K^((k*K^3+1)^2) := by
  by_contra! h
  rw [sq] at h
  obtain ⟨v,hv,m⟩ := multiples hk small h
  have pos : 0 < B.card := by omega
  have a := (pack_tube cap hv m).trans
    (Nat.mul_le_mul_right k (bounded_three (card_pos.mp pos) small))
  linarith

def frequent (S : Finset P) (n K : ℕ) :=
  (diffSet S).filter fun d => n ≤ K*(copies S d).card

lemma frequent_iff {S : Finset P} {n K : ℕ} (hn : 0 < n) {d : P} :
    d ∈ frequent S n K ↔ n ≤ K*(copies S d).card := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  by_contra hd
  rw [outside_zero hd,mul_zero] at h
  omega

lemma frequent_le (S : Finset P) (n K : ℕ) :
    n*(frequent S n K).card ≤ K*S.card^2 := by
  calc
    _ = ∑ _ ∈ frequent S n K, n := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ d ∈ frequent S n K, K*(copies S d).card := sum_le_sum fun d hd => (mem_filter.mp hd).2
    _ ≤ _ := by
      rw [← mul_sum,← all_copies S]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))

lemma frequent_transfer {S : Finset P} {n K L : ℕ} (hn : 0 < n) (h : S.card ≤ L*n) :
    (frequent S n K).card ≤ K*L^2*n := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ _ := frequent_le S n K
    _ ≤ K*(L*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

def neighbors (S D : Finset P) (u : P) := S.filter fun x => x-u ∈ D

lemma edge_total (S D : Finset P) :
    ∑ u ∈ S, (neighbors S D u).card = ∑ d ∈ D, (copies S d).card := by
  unfold copies
  rw [sum_card_fiberwise_eq_card_filter,card_eq_sum_ones,sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro u _
  unfold neighbors
  rw [card_eq_sum_ones,sum_filter]
  rfl

lemma popular_edges {S : Finset P} {K : ℕ} (hn : 0 < S.card)
    (many : S.card^3 ≤ K*energy S) :
    S.card^2 ≤ 2*K*∑ u ∈ S, (neighbors S (frequent S S.card (2*K)) u).card := by
  let D := frequent S S.card (2*K)
  have both : 2*K*energy S ≤ S.card*S.card^2 + 2*K*S.card*∑ d ∈ D, (copies S d).card := by
    unfold energy
    rw [← all_copies S, mul_sum,mul_sum,mul_sum]
    unfold D frequent
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases h : S.card ≤ 2*K*(copies S d).card
    · rw [if_pos h]
      have := count_copies S d
      calc
        _ ≤ 2*K*(S.card*(copies S d).card) := by
          rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
        _ ≤ _ := by rw [← mul_assoc]; omega
    · rw [if_neg h]
      rw [sq,← mul_assoc,add_zero]
      exact Nat.mul_le_mul_right _ (le_of_not_ge h)
  rw [edge_total]
  apply Nat.le_of_mul_le_mul_left _ hn
  change _ ≤ S.card * (2*K * ∑ d ∈ D, (copies S d).card)
  linarith only [both,many]

def bad (T W : Finset P) := (T ×ˢ T).filter fun z => diff z ∉ W

lemma bad_total {S : Finset P} (D : Finset P) {L : ℕ} (hn : 0 < S.card) :
    L*(∑ u ∈ S, (bad (neighbors S D u) (frequent D S.card L)).card) ≤ S.card^3 := by
  let W := frequent D S.card L
  let F (u : P) := bad (neighbors S D u) W
  have sub : ∀ u ∈ S, F u ⊆ S ×ˢ S := fun u _ => (filter_subset _ _).trans
    (product_subset_product (filter_subset _ _) (filter_subset _ _))
  change L*(∑ u ∈ S, (F u).card) ≤ _
  rw [count_flip S (S ×ˢ S) F sub,mul_sum]
  calc
    _ ≤ ∑ _ ∈ S ×ˢ S, S.card := by
      apply sum_le_sum
      intro z _
      let B := S.filter fun u => z ∈ F u
      change L*B.card ≤ S.card
      by_cases h : B.Nonempty
      · obtain ⟨p,hp⟩ := h
        have ne : diff z ∉ W := (mem_filter.mp (mem_filter.mp hp).2).2
        have few : L*(copies D (diff z)).card < S.card :=
          lt_of_not_ge (fun e => ne ((frequent_iff hn).mpr e))
        refine le_trans (Nat.mul_le_mul_left _ ?_) few.le
        apply card_le_card_of_injOn (fun u => (z.1-u,z.2-u))
        · intro u hu
          obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hu).2).1
          refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩,?_⟩
          simp [diff]
        · intro u _ v _ e
          have a : z.1-u=z.1-v := congrArg Prod.fst e
          simpa using congrArg (fun w => z.1-w) a
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
        omega
    _ = _ := by rw [sum_const,card_product,smul_eq_mul]; ring

/-- Average over one pivot. Bad ordered pairs are counted before any
vertices are deleted. -/
lemma pick_pivot {S : Finset P} {R : ℕ} (D : Finset P)
    (hn : 0 < S.card)
    (edges : S.card^2 ≤ R*∑ u ∈ S, (neighbors S D u).card) :
    ∃ A ⊆ S, S.card < 2*R*A.card ∧
        16*(bad A (frequent D S.card (64*R^2))).card < A.card^2 := by
  let W := frequent D S.card (64*R^2)
  let N := neighbors S D
  have rich : S.card^3 ≤ R^2*∑ u ∈ S, (N u).card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = (S.card^2)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left edges 2
      _ = R^2*(∑ u ∈ S, (N u).card)^2 := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (power_two S (fun u => (N u).card))
      _ = _ := by ring
  have few : 64*R^2*∑ u ∈ S, (bad (N u) W).card ≤ S.card^3 := bad_total D hn
  have gap : ∑ u ∈ S, (S.card^2+64*R^2*(bad (N u) W).card) <
      ∑ u ∈ S, 4*R^2*(N u).card^2 := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum]
    have pos : 0 < S.card^3 := by positivity
    linarith only [pos,rich,few]
  obtain ⟨u,_,hu⟩ := exists_lt_of_sum_lt gap
  refine ⟨N u,filter_subset _ _,?_,?_⟩
  · have a : S.card^2 < (2*R*(N u).card)^2 := by
      apply lt_of_le_of_lt (Nat.le_add_right _ (64*R^2*(bad (N u) W).card))
      convert hu using 1
      ring
    exact lt_of_not_ge fun e => a.not_ge (Nat.pow_le_pow_left e 2)
  · apply Nat.lt_of_mul_lt_mul_left (show 4*R^2*(16*(bad (N u) W).card) < 4*R^2*(N u).card^2 from ?_)
    exact lt_of_le_of_lt (by ring_nf;omega) hu

open scoped Pointwise

def fan (A W : Finset P) (x : P) := A.filter fun z => x-z ∈ W

def clean (A W : Finset P) :=
  A.filter fun x => 3*A.card ≤ 4*(fan A W x).card

lemma clean_size {A W : Finset P} (few : 16*(bad A W).card < A.card^2) :
    A.card ≤ 2*(clean A W).card := by
  let L := A.filter fun x => ¬ 3*A.card ≤ 4*(fan A W x).card
  have split : (clean A W).card+L.card=A.card := card_filter_add_card_filter_not ..
  have h : L.card*A.card ≤ 4*(bad A W).card := by
    have count : (bad A W).card = ∑ x ∈ A, (A.filter fun z => x-z ∉ W).card := by
      unfold bad
      rw [card_eq_sum_ones,sum_filter,sum_product]
      apply sum_congr rfl
      intro x _
      rw [card_eq_sum_ones,sum_filter]
      rfl
    rw [count]
    calc
      _ = ∑ _ ∈ L, A.card := by simp
      _ ≤ ∑ x ∈ L, 4*(A.filter fun z => x-z ∉ W).card := by
        apply sum_le_sum
        intro x hx
        have hx := (mem_filter.mp hx).2
        have v : (fan A W x).card + (A.filter fun z => x-z ∉ W).card = A.card :=
          card_filter_add_card_filter_not ..
        omega
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  have small : 2*L.card ≤ A.card := by
    have p : 0 < A.card := by
      by_contra! h
      rw [show A.card=0 by omega] at few
      simp at few
    apply Nat.le_of_mul_le_mul_right _ p
    linarith
  omega

lemma many_diff {A W : Finset P} {x y : P} (hx : x ∈ clean A W) (hy : y ∈ clean A W) :
    A.card ≤ 2*(copies W (x-y)).card := by
  have lx := (mem_filter.mp hx).2
  have ly := (mem_filter.mp hy).2
  have size := card_union_add_card_inter (fan A W x) (fan A W y)
  have incl : fan A W x ∪ fan A W y ⊆ A :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have b : A.card ≤ 2*(fan A W x ∩ fan A W y).card := by
    have := card_le_card incl
    omega
  apply b.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun z => (x-z,y-z))
  · intro z hz
    obtain ⟨xz,yz⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp xz).2,(mem_filter.mp yz).2⟩,
      by simp [diff]⟩
  · intro z _ w _ h
    have e : x-z=x-w := congrArg Prod.fst h
    simpa using congrArg (fun t => x-t) e

lemma difference_size {A W : Finset P} {R n : ℕ} (hn : 0 < n) (ha : n ≤ 2*R*A.card) :
    clean A W - clean A W ⊆ frequent W n (4*R) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
  apply (frequent_iff hn).mpr
  calc
    _ ≤ _ := ha
    _ ≤ _ := Nat.mul_le_mul_left _ (many_diff hx hy)
    _ = _ := by ring

/-- A direct quantitative energy-to-small-difference argument.
Two popular-difference thresholds suffice. -/
theorem subset_difference {S : Finset P} {K : ℕ} (hn : 0 < S.card)
    (many : S.card^3 ≤ K*energy S) :
    ∃ B ⊆ S, S.card ≤ 8*K*B.card ∧
      (B-B).card ≤ (65536*(2*K)^10)*B.card := by
  let R := 2*K
  let L := 64*R^2
  let D := frequent S S.card R
  let W := frequent D S.card L
  have sizeD : D.card ≤ R*S.card := by
    exact Nat.le_of_mul_le_mul_left ((frequent_le S S.card R).trans (by ring_nf;exact le_rfl)) hn
  have sizeW : W.card ≤ L*R^2*S.card := frequent_transfer hn sizeD
  obtain ⟨A,hA,big,few⟩ := pick_pivot D hn (popular_edges hn many)
  have b : S.card ≤ 4*R*(clean A W).card := by
    have a : A.card ≤ 2*(clean A W).card := clean_size few
    calc
      _ ≤ 2*R*A.card := big.le
      _ ≤ 2*R*(2*(clean A W).card) := Nat.mul_le_mul_left (2*R) a
      _ = _ := by ring
  refine ⟨clean A W,(filter_subset _ _).trans hA,?_,?_⟩
  · convert b using 1
    unfold R
    ring
  · have sub := difference_size (W:=W) hn big.le
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := frequent_transfer hn sizeW
      _ ≤ _ := Nat.mul_le_mul_left _ b
      _ = _ := by unfold L R;ring

open scoped Pointwise

/-- An explicit finite threshold for sparse additive energy under a line cap. -/
def cutoff (k K : ℕ) :=
  let L := 65536*(2*K)^10
  8*K*L^((k*L^3+1)^2)

theorem sparse_energy {S : Finset P} {k K : ℕ} (hK : 1 ≤ K)
    (cap : Green69.AtMostOnLine k S) (large : cutoff k K < S.card) :
    K*energy S < S.card^3 := by
  by_contra! h
  have hn : 0 < S.card := by omega
  obtain ⟨B,hB,b,small⟩ := subset_difference hn h
  have kB : Green69.AtMostOnLine k B := fun T sub => cap T (sub.trans hB)
  have lh : 1 ≤ 65536*(2*K)^10 := by
    have := Nat.pow_le_pow_left (show 1 ≤ 2*K by omega) 10
    norm_num at this
    omega
  have le := small_difference_cap kB lh small
  exact large.not_ge (b.trans (Nat.mul_le_mul_left _ le))

theorem sparse_moment {S : Finset P} {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (cap : Green69.AtMostOnLine k S)
    (large : cutoff k (25*k^2*K^2) < S.card)
    {R : P → Finset ℝ} (h : genuine S R) :
    K*(∑ p ∈ S, ∑ r ∈ R p, degreeAt S p r^4) < S.card^5 := by
  have hn : 0 < S.card := by omega
  have e := sparse_energy (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) cap large
  apply lt_of_not_ge
  intro wrong
  have hh := Nat.pow_le_pow_left wrong 2
  rw [mul_pow] at hh
  have u := hh.trans (Nat.mul_le_mul_left _ (local_fourth hk cap h))
  have stronger := Nat.mul_lt_mul_of_pos_right e (pow_pos hn 7)
  linarith only [u,stronger]

/-- At every center allow any list of nontrivial local ratios. If the total
number of entries is at most linear in n, the number of triples is o(n²),
uniformly over the choices of points and ratios. -/
theorem sparse_lists (k L D : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) (hD : 1 ≤ D) :
    ∃ N : ℕ, ∀ S : Finset P, N < S.card → Green69.AtMostOnLine k S →
      ∀ R : P → Finset ℝ, genuine S R → (∑ p ∈ S, (R p).card) ≤ L*S.card →
      D*incidence S R < S.card^2 := by
  let K := 25*k^2*L^6*D^8
  refine ⟨cutoff k K,fun S large cap R h size => ?_⟩
  have hn : 0 < S.card := by omega
  have hp : 1 ≤ K := by
    unfold K
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e := sparse_energy hp cap large
  apply lt_of_not_ge
  intro wrong
  have hh := Nat.pow_le_pow_left wrong 8
  rw [mul_pow] at hh
  have b : incidence S R^8 ≤ 25*k^2*(L*S.card)^6*S.card^7*energy S := by
    exact (local_lists hk cap h).trans (by gcongr)
  have u := hh.trans (Nat.mul_le_mul_left _ b)
  have v := Nat.mul_lt_mul_of_pos_right e (pow_pos hn 13)
  unfold K at v
  linarith only [u,v]

def tile (a b c : P) : Finset (P × P) :=
  {(a,b),(b,a),(a,c),(c,a),(b,c),(c,b)}

lemma tile_le (a b c : P) : (tile a b c).card ≤ 6 := by
  unfold tile
  repeat' refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
  simp

def board (S : Finset P) (R : P → Finset ℝ) :=
  S.biUnion fun p => (R p).biUnion fun r =>
    ((S.erase p).filter fun x => r • (x-p)+p ∈ S).biUnion fun x =>
      tile p x (r • (x-p)+p)

lemma board_cost (S : Finset P) (R : P → Finset ℝ) :
    (board S R).card ≤ 6*incidence S R := by
  rw [incidence,mul_sum]
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro p _
  rw [mul_sum]
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro r _
  apply le_trans card_biUnion_le
  rw [mul_comm]
  exact sum_le_card_nsmul _ _ 6 fun x _ => tile_le _ _ _

def richPairs (S : Finset P) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧
    ∃ z ∈ S, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]

lemma richPairs_card (S : Finset P) : (richPairs S).card=Green69.numPairsWithThird S := rfl

theorem many_avoid (k L D : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) (hD : 1 ≤ D) :
    ∃ N : ℕ, ∀ S : Finset P, N < S.card → Green69.AtMostOnLine k S →
      S.card^2 ≤ D*Green69.numPairsWithThird S →
      ∀ R : P → Finset ℝ, genuine S R → (∑ p ∈ S, (R p).card) ≤ L*S.card →
      S.card^2 < 2*D*(richPairs S \ board S R).card := by
  obtain ⟨N,h⟩ := sparse_lists k L (12*D) hk hL (by omega)
  refine ⟨N,fun S big cap dense R valid size => ?_⟩
  have b := h S big cap R valid size
  have e := Nat.mul_le_mul_left (2*D) (board_cost S R)
  have f := card_le_card (show richPairs S ⊆ richPairs S \ board S R ∪ board S R from
    fun x hx => by by_cases hm : x ∈ board S R <;> simp [hx,hm])
  rw [← richPairs_card] at dense
  have g := Nat.mul_le_mul_left D (f.trans (card_union_le _ _))
  linarith

lemma avoids {S : Finset P} {R : P → Finset ℝ} {a b c : P} {w : P × P}
    (hw : w ∈ richPairs S \ board S R) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hba : b ≠ a) (ht : w ∈ tile a b c)
    {r : ℝ} (hr : r ∈ R a) : r • (b-a)+a ≠ c := by
  rintro rfl
  exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
    ⟨r,hr,mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨hba,hb⟩,hc⟩,ht⟩⟩⟩)

def ratio (a b c : P) :=
  if h : ∃ t : ℝ, t • (b-a)+a=c then Classical.choose h else 0

lemma ratio_unique {a b c : P} (h : b ≠ a) {r : ℝ} (e : r • (b-a)+a=c) :
    ratio a b c=r := by
  have t : ∃ t : ℝ, t • (b-a)+a=c := ⟨r,e⟩
  rw [ratio,dif_pos t]
  exact smul_left_injective ℝ (sub_ne_zero.mpr h)
    (add_right_cancel ((Classical.choose_spec t).trans e.symm))

def hot (S : Finset P) (M : ℕ) (p : P) : Finset ℝ :=
  ((S ×ˢ S).image fun t => ratio p t.1 t.2).filter fun r =>
    r ≠ 0 ∧ r ≠ 1 ∧ S.card ≤ M*degreeAt S p r

lemma hot_genuine (S : Finset P) (M : ℕ) : genuine S (hot S M) := fun _ _ _ h =>
  ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩

lemma degree_sum {S : Finset P} {k : ℕ} (cap : Green69.AtMostOnLine k S)
    (p : P) (R : Finset ℝ) :
    (∑ r ∈ R, degreeAt S p r) ≤ S.card*k := by
  let F (r : ℝ) := (S.erase p).filter fun x => r • (x-p)+p ∈ S
  have sub : ∀ r ∈ R, F r ⊆ S := fun _ _ => (filter_subset _ _).trans (erase_subset _ _)
  unfold degreeAt
  rw [count_flip R S F sub]
  apply sum_le_card_nsmul
  intro x _
  let B := R.filter fun r => x ∈ F r
  let f (r : ℝ) := r • (x-p)+p
  have inj : Set.InjOn f (↑B) := by
    intro r hr s _ e
    have ne := (mem_erase.mp (mem_filter.mp (mem_filter.mp hr).2).1).1
    exact smul_left_injective ℝ (sub_ne_zero.mpr ne) (add_right_cancel e)
  change B.card ≤ k
  rw [← card_image_of_injOn inj]
  refine line_bound cap ?_ p (x-p) ?_
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (mem_filter.mp hr).2).2
  · intro y hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp hy
    exact ⟨r,rfl⟩

lemma hot_size {S : Finset P} {k : ℕ} (cap : Green69.AtMostOnLine k S) (M : ℕ) :
    ∑ p ∈ S, (hot S M p).card ≤ (M*k)*S.card := by
  rw [mul_comm]
  apply sum_le_card_nsmul
  intro p hp
  have t : 0 < S.card := card_pos.mpr ⟨_,hp⟩
  apply Nat.le_of_mul_le_mul_right _ t
  calc
    _ = ∑ _ ∈ hot S M p, S.card := by simp
    _ ≤ ∑ r ∈ hot S M p, M*degreeAt S p r := sum_le_sum fun r hr => (mem_filter.mp hr).2.2.2
    _ ≤ _ := by
      rw [← mul_sum]
      exact (Nat.mul_le_mul_left M (degree_sum cap p _)).trans (by ring_nf;exact le_rfl)

/-- In an arbitrary dense capped configuration at least half the required
number of rich pairs survive after removing every witness triangle having
a popular division parameter in any orientation. -/
theorem diffuse_pairs (k M D : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ M) (hd : 1 ≤ D) :
    ∃ N : ℕ, ∀ S : Finset P, N < S.card → Green69.AtMostOnLine k S →
      S.card^2 ≤ D*Green69.numPairsWithThird S →
      ∃ T ⊆ richPairs S, S.card^2 < 2*D*T.card ∧
        ∀ w ∈ T, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b ≠ a → c ≠ a → c ≠ b →
          w ∈ tile a b c → ∀ r : ℝ, r • (b-a)+a=c → M*degreeAt S a r < S.card := by
  obtain ⟨N,h⟩ := many_avoid k (M*k) D hk (Nat.one_le_iff_ne_zero.mpr (by positivity)) hd
  refine ⟨N,fun S large cap dense =>
    ⟨_,sdiff_subset,h S large cap dense _ (hot_genuine S M) (hot_size cap M),?_⟩⟩
  intro w hw a ha b hb c hc hba hca hcb ht r e
  have nr : r ≠ 0 := by
    rintro rfl
    simp at e
    exact hca e.symm
  have ns : r ≠ 1 := by
    rintro rfl
    simp at e
    exact hcb e.symm
  by_contra! hbig
  apply avoids hw ha hb hc hba ht _ e
  exact mem_filter.mpr ⟨mem_image.mpr
    ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,ratio_unique hba e⟩,nr,ns,hbig⟩

end GreenRatios
end
