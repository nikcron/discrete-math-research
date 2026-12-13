import RowTraces

/-! # Green 69 at high density

For each fixed line cap k there is a positive gap below density one
throughout which Green's conclusion holds, with the same constant c
for all densities in that interval. More generally, fix a positive
integer L. If the gap is small enough in terms of k and L then all
but fewer than n/L of the marks lie on a single irreducible real cubic
of degree three once n is large enough.

See GreenNear.Scene.green_69_near_one, stability, almost, linear_cubic
and angular_test. All earlier credits in the dependency chain apply.
In particular the proof uses the earlier GreenGrowth square-root test,
the scalar label theorem, and the GreenRecords uniform removal theorem.
The argument from the affine arrangement uses finite orders and does
not assume any external theorem about ordinary lines. The stronger
coset claim in the accompanying note is outside the Lean verification.
-/

/- # Charging losses at the two ends of each visible row -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}
variable {U : Finset (Ext P)}

attribute [local instance] chartDec

/-- A flag whose record is visible in a small cell, but fails the
local cubic threshold despite a nearby trace. -/
def spill (X : Scene) (h r t : ℕ) (U : Finset (Ext P)) :=
  (X.echoes h (GreenGrowth.cutoff r t)).filter fun d => X.record d ∈ X.chart.remaining r t U

lemma spilling (a : d ∈ X.spill h r t U) :
    X.repeats h (GreenGrowth.cutoff r t) d ∧ X.lit U d ∧
    (X.chart.points U (X.record d)).card ≤ 16*sizeAt t ∧
    X.record d ∉ X.chart.localRich r t U := by
  obtain ⟨p,q⟩ := mem_filter.mp a
  obtain ⟨b,w⟩ := mem_sdiff.mp q
  exact ⟨is_echo.mp p,(mem_filter.mp b).1,(mem_filter.mp b).2,w⟩

lemma no_middle (u : U ⊆ X.chart.pool)
    (a : d ∈ X.spill h r t U) (b : e ∈ X.spill h r t U) (c : f ∈ X.spill h r t U)
    (m : e.p=d.p) (n : f.p=d.p) (z : X.nameAt U d=X.nameAt U e) (w : X.nameAt U d=X.nameAt U f)
    (l : X.tick d+h ≤ X.tick e) (r' : X.tick e+h ≤ X.tick f) : False := by
  obtain ⟨sa,p,_⟩ := spilling a
  obtain ⟨sc,q,_⟩ := spilling c
  obtain ⟨⟨_,G,g,y,v⟩,le,sz,no⟩ := spilling b
  apply no
  refine mem_filter.mpr ⟨le,sz,G,g,y,v.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨_,⟨o,jp,ij,ji⟩,hit⟩ := mem_filter.mp hj
  obtain ⟨s,t⟩ := convex_cell sa.1 o sc.1 (jp.trans m) n (by omega) (by omega) u p q w
  have eq : X.chart.label U (X.record j)=X.chart.label U (X.record e) := t.symm.trans z
  have here : X.record j ∈ X.chart.localEvents U (X.record e) := mem_filter.mpr ⟨s,eq⟩
  exact mem_filter.mpr ⟨(support_self _ _ here).2.2,hit.2.2⟩

lemma per_line {S : Finset Flag} (u : U ⊆ X.chart.pool) (a : S ⊆ X.spill h r t U)
    (p : ∀ d ∈ S, ∀ e ∈ S, d.p=e.p) (q : ∀ d ∈ S, ∀ e ∈ S, X.nameAt U d=X.nameAt U e) :
    S.card ≤ 4*h := by
  by_cases ne : S.Nonempty
  · obtain ⟨l,x,mn⟩ := exists_min_image S X.tick ne
    obtain ⟨v,y,mx⟩ := exists_max_image S X.tick ne
    let V := Ico (X.tick l) (X.tick l+h) ∪ Ico (X.tick v+1-h) (X.tick v+1)
    have small : V.card ≤ 2*h := by
      apply (card_union_le ..).trans
      rw [Nat.card_Ico,Nat.card_Ico]
      omega
    have mem (d : Flag) (hd : d ∈ S) : X.tick d ∈ V := by
      have i := mn d hd
      have j := mx d hd
      by_cases ll : X.tick l+h ≤ X.tick d
      · have rr : ¬ X.tick d+h ≤ X.tick v := no_middle u (a x) (a hd) (a y)
          (p d hd l x) (p v y l x) (q l x d hd) (q l x v y) ll
        exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩)
      exact mem_union_left _ (mem_Ico.mpr ⟨i,lt_of_not_ge ll⟩)
    have b : S.card ≤ (V ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (fun d => (X.tick d,d.fwd))
      · exact fun _ t => mem_product.mpr ⟨mem _ t,mem_univ _⟩
      intro d g e k l
      obtain ⟨s,t⟩ := Prod.mk.inj l
      have z := p d g e k
      exact Flag.ext (tick_unique (spilling (a g)).1.1.1 (spilling (a k)).1.1.1 z s) z t
    rw [card_product,card_univ,Fintype.card_bool] at b
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

end Scene

end GreenNear
end

/- # Bounding the total loss over all labels of a sample -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}
variable {U : Finset (Ext P)}

attribute [local instance] chartDec

lemma per_label (u : U ⊆ X.chart.pool) (a : d ∈ X.spill h r t U) :
    (part (X.spill h r t U) (X.nameAt U) (X.nameAt U d)).card ≤ 16*sizeAt t*(4*h) := by
  let S := part (X.spill h r t U) (X.nameAt U) (X.nameAt U d)
  have f : S ⊆ X.spill h r t U := filter_subset ..
  have m : (S.image Flag.p) ⊆ X.chart.points U (X.record d) := by
    intro x g
    obtain ⟨e,b,rfl⟩ := mem_image.mp g
    have q := (spilling (f b)).2.1
    have y : X.record e ∈ X.chart.localEvents U (X.record d) :=
      mem_filter.mpr ⟨q,(mem_filter.mp b).2⟩
    exact (support_self _ _ y).1
  apply le_trans _ (Nat.mul_le_mul_right _ ((card_le_card m).trans (spilling a).2.2.1))
  apply part_le_image
  intro i _
  apply per_line u ((filter_subset ..).trans f)
  · exact fun _ v _ w => (mem_filter.mp v).2.trans (mem_filter.mp w).2.symm
  exact fun _ v _ w => (mem_filter.mp (mem_filter.mp v).1).2.trans
    (mem_filter.mp (mem_filter.mp w).1).2.symm

lemma labels_cost {α β : Type} [LinearOrder β] [Nonempty α] {D : Layout Triple α β}
    {L : Latin} {A : Finset P} {S : Finset Flag} {j : Flag → Triple} {V : Finset α}
    (c : D.Realized A L) (big : sizeAt t ≤ A.card)
    (v : V ∈ powersetCard (countAt A.card t) D.pool)
    (a : ∀ d ∈ S, j d ∈ D.active V) :
    sizeAt t^2*(S.image fun d => D.label V (j d)).card ≤ 24*A.card^2 := by
  obtain ⟨u,n⟩ := mem_powersetCard.mp v
  have g : (S.image fun d => D.label V (j d)) ⊆ codes (V ∪ D.ends) := by
    intro x hx
    obtain ⟨d,b,rfl⟩ := mem_image.mp hx
    exact Layout.label_mem u (a d b)
  apply (Nat.mul_le_mul_left _ (card_le_card g)).trans
  rw [← c.size] at n big ⊢
  exact codes_bound D.height (by rw [n];exact Nat.mul_div_le ..) big

lemma spill_cost (l : r*h ≤ sizeAt t) (big : sizeAt t ≤ X.A.card)
    (v : U ∈ powersetCard (countAt X.A.card t) X.chart.pool) :
    r*(X.spill h r t U).card ≤ 1536*X.A.card^2 := by
  have b := labels_cost (S:=X.spill h r t U) (j:=X.record) X.chart_ok big v
    (fun _ a => (spilling a).2.1)
  have i := part_le_image (S:=X.spill h r t U) (f:=X.nameAt U) (fun _ q => per_label (mem_powersetCard.mp v).1 q)
  let N := ((X.spill h r t U).image (X.nameAt U)).card
  change sizeAt t^2*N ≤ 24*X.A.card^2 at b
  apply (Nat.mul_le_mul_left r i).trans
  calc
    _ = 64*sizeAt t*N*(r*h) := by change r*(N*_) = _;ring
    _ ≤ 64*sizeAt t*N*sizeAt t := Nat.mul_le_mul_left _ l
    _ = 64*(sizeAt t^2*N) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ b).trans_eq (by ring)

end Scene

end GreenNear
end

/- # The upper and lower means for sampled repeated flags -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}
variable {U : Finset (Ext P)}

attribute [local instance] chartDec

/-- The sampling estimate holds also on an arbitrary counted family of flags. -/
lemma half_sample {α β : Type} [LinearOrder β] [Nonempty α] {D : Layout Triple α β}
    {L : Latin} {A : Finset P} {S : Finset Flag} {j : Flag → Triple}
    (p : D.Realized A L) (tp : 0 < t)
    (low : D.bound ≤ sizeAt t) (high : sizeAt t ≤ A.card) (v : ∀ i ∈ S, j i ∈ D.events) :
    let Q := powersetCard (countAt A.card t) D.pool
    Q.card*S.card ≤ 2*∑ U ∈ Q, (S.filter fun i => j i ∈ D.small t U).card := by
  let Q := powersetCard (countAt A.card t) D.pool
  let selected (U : Finset α) (i : Flag) :=
    GreenSweep.safe D.sweep D.pool D.ends (sizeAt t) (D.site (j i)) U
  have f (i) (hi : i ∈ S) : Q.card ≤ 2*(Q.filter fun U => selected U i).card := by
    have d := D.prepared (j i) (v i hi)
    have pos : 0 < sizeAt t := pow_pos tp _
    exact GreenSweep.half D.sweep D.ends _ _ d.forbidden (d.few.trans low) pos
      (high.trans_eq p.size.symm) (p.size.trans_le (count_bound tp))
      ((Nat.mul_div_le ..).trans_eq p.size.symm)
  have sw : (∑ i ∈ S, (Q.filter fun U => selected U i).card) =
      ∑ U ∈ Q, (S.filter (selected U)).card := by simp only [card_filter];exact sum_comm
  have g (U) (w : U ∈ Q) : (S.filter (selected U)).card ≤
      (S.filter fun i => j i ∈ D.small t U).card := by
    apply card_le_card
    intro i hi
    obtain ⟨a,z,h⟩ := mem_filter.mp hi
    have m : j i ∈ D.active U := mem_filter.mpr ⟨v i a,z⟩
    exact mem_filter.mpr ⟨a,mem_filter.mpr ⟨m,(p.zone_bound (mem_powersetCard.mp w).1 m).trans h⟩⟩
  have a := sum_le_sum f
  rw [sum_const,smul_eq_mul,← mul_sum,sw,mul_comm _ Q.card] at a
  exact a.trans (Nat.mul_le_mul_left _ (sum_le_sum g))

def picks (X : Scene) (h r t : ℕ) (U : Finset (Ext P)) :=
  (X.echoes h (GreenGrowth.cutoff r t)).filter fun d => X.record d ∈ X.chart.small t U

lemma half_picks (X : Scene) (h r : ℕ) (tp : 0<t)
    (low : 12 ≤ sizeAt t) (high : sizeAt t ≤ X.A.card) :
    let Q := powersetCard (countAt X.A.card t) X.chart.pool
    Q.card*(X.echoes h (GreenGrowth.cutoff r t)).card ≤ 2*∑ U ∈ Q, (X.picks h r t U).card := by
  exact half_sample (j:=X.record) (S:=X.echoes h (GreenGrowth.cutoff r t))
    X.chart_ok tp low high (fun _ q => (is_echo.mp q).1.mem)

lemma picks_le (X : Scene) (h r t : ℕ) (U : Finset (Ext P)) :
    (X.picks h r t U).card ≤ (X.spill h r t U).card+2*(X.chart.localRich r t U).card := by
  have l : (X.picks h r t U \ X.spill h r t U).card ≤
      ((univ : Finset Bool) ×ˢ X.chart.localRich r t U).card := by
    apply card_le_card_of_injOn (fun d => (d.fwd,X.record d))
    · intro d q
      obtain ⟨p,v⟩ := mem_sdiff.mp q
      obtain ⟨a,b⟩ := mem_filter.mp p
      refine mem_product.mpr ⟨mem_univ _,?_⟩
      exact of_not_not fun n => v (mem_filter.mpr ⟨a,mem_sdiff.mpr ⟨b,n⟩⟩)
    intro d a e b l
    obtain ⟨s,t⟩ := Prod.mk.inj l
    have i := (is_echo.mp (mem_filter.mp (mem_sdiff.mp a).1).1).1
    have j := (is_echo.mp (mem_filter.mp (mem_sdiff.mp b).1).1).1
    obtain ⟨p,q⟩ := i.record_eq j t
    exact Flag.ext q p s
  rw [card_product,card_univ,Fintype.card_bool] at l
  have q := le_card_sdiff (X.spill h r t U) (X.picks h r t U)
  omega

lemma picks_mean (hp : 0<t) (cp : 0<C) (big : sizeAt t ≤ X.A.card)
    (lh : Layout.parameter (4*C)*h ≤ sizeAt t)
    (small : ∀ F, trueCubic F → 16*(4*C)*(zerosIn X.A F).card ≤ X.A.card) :
    let r := Layout.parameter (4*C)
    Below (powersetCard (countAt X.A.card t) X.chart.pool)
      (fun U => r*(X.picks h r t U).card) (3584*X.A.card^2) := by
  let r := Layout.parameter (4*C)
  have p := Layout.scaled_upper X.chart_ok hp (show 0<4*C by positivity) small
  have q : Below (powersetCard (countAt X.A.card t) X.chart.pool)
      (fun U => r*(X.spill h r t U).card) (1536*X.A.card^2) :=
    Below.fixed fun _ t => spill_cost lh big t
  apply ((q.add (p.scale 2)).reduce (show 1536*X.A.card^2+2*(1024*X.A.card^2) ≤
    3584*X.A.card^2 by omega)).mono
  intro U _
  exact (Nat.mul_le_mul_left r (X.picks_le h r t U)).trans_eq (by change r*_=r*_+2*(r*_);ring)

end Scene

end GreenNear
end

/- # The inverse orchard bound on a full interval below density one -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}
variable {U : Finset (Ext P)}

attribute [local instance] chartDec

lemma clash (hp : 0<t) (cp : 0<C) (low : 12 ≤ sizeAt t) (big : sizeAt t ≤ X.A.card)
    (lh : Layout.parameter (4*C)*h ≤ sizeAt t)
    (dense : X.A.card^2 ≤ C*(X.echoes h (GreenGrowth.cutoff (Layout.parameter (4*C)) t)).card)
    (small : ∀ F, trueCubic F → 16*(4*C)*(zerosIn X.A F).card ≤ X.A.card) : False := by
  let r := Layout.parameter (4*C)
  let Q := powersetCard (countAt X.A.card t) X.chart.pool
  let E := X.echoes h (GreenGrowth.cutoff r t)
  have f : 0<Q.card := card_pos.mpr (powersetCard_nonempty.mpr
    ((Nat.div_le_self ..).trans_eq X.chart_ok.size.symm))
  have a : Q.card*E.card ≤ 2*∑ U ∈ Q, (X.picks h r t U).card :=
    X.half_picks h r hp low big
  have b : (∑ U ∈ Q, r*(X.picks h r t U).card) ≤ 3584*X.A.card^2*Q.card :=
    picks_mean hp cp big lh small
  rw [← mul_sum] at b
  have bound : r*E.card ≤ 7168*X.A.card^2 := by
    apply Nat.le_of_mul_le_mul_right _ f
    linarith only [b,Nat.mul_le_mul_left r a]
  have z : 0<X.A.card := by omega
  have y : X.A.card^2 ≤ C*E.card := dense
  change 4096*(4*C)*E.card ≤ 7168*X.A.card^2 at bound
  linarith only [pow_pos z 2,y,bound]

theorem angular_test (hp : 0<t) (cp : 0<C) (low : 12 ≤ sizeAt t) (big : sizeAt t ≤ X.A.card)
    (lh : Layout.parameter (4*C)*h ≤ sizeAt t)
    (dense : X.A.card^2 ≤ C*(X.echoes h (GreenGrowth.cutoff (Layout.parameter (4*C)) t)).card) :
    ∃ G, trueCubic G ∧ X.A.card < 64*C*(zerosIn X.A G).card := by
  by_contra! p
  apply clash hp cp low big lh dense
  intro F g
  rw [← mul_assoc,show 16*4=64 by decide]
  exact p F g

lemma parameters (B C n : ℕ) :
    ∃ h t : ℕ, 0<t ∧ 12 ≤ sizeAt t ∧ n ≤ h ∧ Layout.parameter (4*C)*h ≤ sizeAt t ∧
      2*B*GreenGrowth.cutoff (Layout.parameter (4*C)) t ≤ h := by
  let r := Layout.parameter (4*C)
  let t := 12+n+r+2*B*r^8
  have a : 0<t := by unfold t;omega
  have b : 12 ≤ t := by unfold t;omega
  have l : n ≤ t := by unfold t;omega
  have j : r ≤ t := by unfold t;omega
  have q : 2*B*r^8 ≤ t := by unfold t;omega
  refine ⟨t^9,t,a,b.trans (Nat.le_self_pow (by decide) _),l.trans (Nat.le_self_pow (by decide) _),?_,?_⟩
  · apply (Nat.mul_le_mul_right (t^9) j).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right a (by decide : 10 ≤ 12)
  unfold GreenGrowth.cutoff
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right (t^6) q).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right a (by decide : 7 ≤ 9)

/-- The inverse orchard conclusion on a fixed positive interval of
densities near one, expressed in terms of actual ordinary lines. -/
theorem linear_cubic (k : ℕ) (kp : 0<k) :
    ∃ M D N : ℕ, 0<M ∧ 0<D ∧ ∀ {X : Scene},
      Green69.AtMostOnLine k X.A → N ≤ X.A.card → D*X.doubles.card ≤ X.A.card^2 →
      ∃ G, trueCubic G ∧ X.A.card < M*(zerosIn X.A G).card := by
  obtain ⟨B,C,n,_,cp,g⟩ := near_density k kp
  obtain ⟨h,t,hp,l,u,v,w⟩ := parameters B C n
  refine ⟨64*C,4*toll k h,sizeAt t+4*toll k h,by positivity,by unfold toll;positivity,?_⟩
  intro X cap big few
  exact angular_test hp cp l (by omega) v (g cap u w (by omega) few)

end Scene

end GreenNear
end

/- # Counting pairs that leave one fixed cubic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}

/-- Ordered triples with unrestricted third mark. -/
def allTriples (A : Finset P) := (A ×ˢ (A ×ˢ A)).filter fun t : Triple =>
  t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 ∧ t.2.2 ∈ line[ℝ,t.1,t.2.1]

lemma all_valid (A : Finset P) : triples A (allTriples A) := by
  intro t h
  obtain ⟨p,q⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_product.mp p
  exact ⟨a,(mem_product.mp b).1,(mem_product.mp b).2,q⟩

def outPairs (X : Scene) (G : Curve) :=
  X.rich ∩ (zerosIn X.A G ×ˢ (X.A \ zerosIn X.A G))

lemma out_bound (X : Scene) (G : Curve) :
    (X.outPairs G).card ≤ (incident (allTriples X.A) (zerosIn X.A G) \
      GreenRecords.hits (allTriples X.A) G).card := by
  let V := incident (allTriples X.A) (zerosIn X.A G) \ GreenRecords.hits (allTriples X.A) G
  have g : X.outPairs G ⊆ V.image (fun i => (i.1,i.2.1)) := by
    intro w h
    obtain ⟨p,q⟩ := mem_inter.mp h
    obtain ⟨a,l,z,c,u,v,eq⟩ := mem_filter.mp p
    obtain ⟨x,y⟩ := mem_product.mp a
    obtain ⟨m,n⟩ := mem_product.mp q
    have t : (w.1,w.2,z) ∈ allTriples X.A :=
      mem_filter.mpr ⟨mem_product.mpr ⟨x,mem_product.mpr ⟨y,c⟩⟩,l,u.symm,v.symm,eq⟩
    refine mem_image.mpr ⟨(w.1,w.2,z),mem_sdiff.mpr ⟨mem_filter.mpr ⟨t,Or.inl m⟩,?_⟩,rfl⟩
    intro b
    exact (mem_sdiff.mp n).2 (mem_filter.mpr ⟨y,(mem_filter.mp b).2.2.1⟩)
  exact (card_le_card g).trans card_image_le

def deficit (A : Finset P) := A.card^2 - Green69.numPairsWithThird A

lemma across_cut (X : Scene) (G : Curve) :
    (zerosIn X.A G).card*(X.A \ zerosIn X.A G).card ≤ deficit X.A + (X.outPairs G).card := by
  let W := zerosIn X.A G ×ˢ (X.A \ zerosIn X.A G)
  have f : W ⊆ X.A ×ˢ X.A := product_subset_product (filter_subset ..) sdiff_subset
  have l : X.rich ⊆ X.A ×ˢ X.A := filter_subset ..
  have s := card_le_card (union_subset l f)
  rw [card_product,← sq] at s
  have z := card_union_add_card_inter X.rich W
  rw [show W.card=(zerosIn X.A G).card*(X.A \ zerosIn X.A G).card from card_product ..] at z
  unfold deficit
  rw [← X.rich_card]
  change _ ≤ _ + (X.rich ∩ W).card
  omega

theorem uniform_cut (k L : ℕ) (kp : 0<k) (lp : 0<L) :
    ∃ N : ℕ, ∀ {X : Scene} {G : Curve}, Green69.AtMostOnLine k X.A →
    N ≤ X.A.card → trueCubic G → L*(X.outPairs G).card < X.A.card^2 := by
  obtain ⟨N,w⟩ := few_exits k L 3 kp lp
  refine ⟨N,?_⟩
  intro X G cap big g
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (out_bound X G))
    (w big cap (all_valid X.A) g.1.ne_zero g.2.le)

end Scene

end GreenNear
end

/- # From a linear cubic to an arbitrarily small fraction of exceptions -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}

lemma enlarge {D M L n u v b : ℕ} (linear : n < M*u) (loss : u*v ≤ D+b)
    (few : 2*M*L*D ≤ n^2) (small : 2*M*L*b < n^2) : L*v < n := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
  have f : n*(L*v) ≤ M*L*(u*v) :=
    (Nat.mul_le_mul_right (L*v) linear.le).trans_eq (by ring)
  linarith only [f,Nat.mul_le_mul_left (M*L) loss,few,small]

/-- At fixed cap, a sufficiently small fixed pair deficit forces a
single true cubic to miss fewer than a prescribed fraction of the marks. -/
theorem almost (k L : ℕ) (lp : 0<L) :
    ∃ D N : ℕ, 0<D ∧ 0<N ∧ ∀ {A : Finset P},
      Green69.AtMostOnLine k A → N ≤ A.card → D*deficit A ≤ A.card^2 →
      ∃ G, trueCubic G ∧ L*(A \ zerosIn A G).card < A.card := by
  obtain ⟨M,D,N,mp,dp,v⟩ := linear_cubic (k+1) (Nat.succ_pos _)
  obtain ⟨R,t⟩ := uniform_cut (k+1) (2*M*L) (Nat.succ_pos _) (by positivity)
  refine ⟨D+2*M*L,N+R+1,by positivity,by positivity,?_⟩
  intro A cap big few
  obtain ⟨θ,sep⟩ := general_view A
  let X : Scene := ⟨A,θ,sep⟩
  have b : X.A=A := rfl
  have c : Green69.AtMostOnLine (k+1) X.A :=
    fun S e p => (cap S e p).trans (Nat.le_succ k)
  have q : X.doubles.card ≤ deficit A := by
    have d := X.double_bound
    rw [b] at d
    unfold deficit
    omega
  have f : D*X.doubles.card ≤ X.A.card^2 :=
    (Nat.mul_le_mul (Nat.le_add_right ..) q).trans few
  have n : N ≤ X.A.card := by rw [b];omega
  have r : R ≤ X.A.card := by rw [b];omega
  obtain ⟨G,g,y⟩ := v c n f
  refine ⟨G,g,enlarge (n:=A.card) y (across_cut X G) ?_ (t c r g)⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans few

end Scene

end GreenNear
end

/- # Green 69 for an interval of fixed positive length at density one -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
open GreenRect GreenChanges GreenFreeze
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}
variable {G : Curve} {B r t : ℕ} {a b : ℕ × ℕ}

lemma gap_to_nat {A : Finset P} {δ : ℝ} {D : ℕ} (_u : 0<D)
    (l : 1-1/(D+1:ℝ) ≤ δ) (p : δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A) :
    D*deficit A ≤ A.card^2 := by
  let n := A.card
  let b := Green69.numPairsWithThird A
  change D*(n^2-b) ≤ n^2
  by_cases t : b ≤ n^2
  · have f : (D+1:ℝ) * ((n:ℝ)^2-b) ≤ (n:ℝ)^2 := by
      have g := (mul_le_mul_of_nonneg_right l (sq_nonneg (n:ℝ))).trans p
      have y := mul_le_mul_of_nonneg_left g (show 0 ≤ (D+1:ℝ) by positivity)
      change (D+1:ℝ)*((1-1/(D+1:ℝ))*(n:ℝ)^2) ≤ (D+1:ℝ)*b at y
      have z : (D+1:ℝ)*(1-1/(D+1:ℝ)) = D := by
        field_simp
        ring
      rw [← mul_assoc,z] at y
      linarith
    have q : (((D+1)*(n^2-b) : ℕ) : ℝ) ≤ (↑(n^2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub t]
      exact f
    exact (Nat.mul_le_mul_right _ (Nat.le_succ D)).trans (by exact_mod_cast q)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge t),mul_zero]
  exact Nat.zero_le _

/-- Uniform real-density form, for arbitrarily small allowed loss. -/
theorem stability (k L : ℕ) (lp : 0<L) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧ ∃ N : ℕ, ∀ {A : Finset P} {δ : ℝ},
      1-ε ≤ δ → Green69.AtMostOnLine k A → N ≤ A.card →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ G, trueCubic G ∧ L*(A \ zerosIn A G).card < A.card := by
  obtain ⟨D,N,u,_,q⟩ := almost k L lp
  refine ⟨1/(D+1:ℝ),by positivity,?_,N,?_⟩
  · exact (div_lt_one (by positivity)).mpr (by simp [u])
  intro A δ h cap big p
  exact q cap big (gap_to_nat u h p)

/-- A positive interval of densities for Green 69, with a single
choice of c for all densities in the interval. -/
theorem green_69_near_one (k : ℕ) :
    ∃ ε c : ℝ, 0<ε ∧ ε<1 ∧ 0<c ∧ ∀ (δ : ℝ), 1-ε ≤ δ → ∀ A : Finset (ℝ × ℝ),
      Green69.AtMostOnLine k A →
      δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ S ⊆ A, c*A.card ≤ S.card ∧ Green69.OnCubic S := by
  obtain ⟨ε,ep,el,N,g⟩ := stability k 2 (by decide)
  refine ⟨ε,1/(↑(N+2 : ℕ) : ℝ),ep,el,by positivity,?_⟩
  intro δ den A cap p
  have cmp (b : ℕ) (l : A.card ≤ (N+2)*b) : 1/(↑(N+2 : ℕ) : ℝ)*A.card ≤ b := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast l
  by_cases big : N ≤ A.card
  · obtain ⟨G,y,w⟩ := g den cap big p
    have s : zerosIn A G ⊆ A := filter_subset ..
    have q := card_sdiff_add_card_eq_card s
    refine ⟨_,s,cmp _ ?_,G,y.1.ne_zero,y.2.le,fun _ hz => (mem_filter.mp hz).2⟩
    exact le_trans (show A.card ≤ 2*(zerosIn A G).card by omega)
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  apply small_capture
  simpa only [Nat.cast_one] using cmp 1 (by omega)

end Scene

end GreenNear
end
