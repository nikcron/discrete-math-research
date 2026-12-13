import AxisCover

/-! # From a short projection to two algebraic endpoints

Given n real points with distinct abscissae in an integer interval
of length at most C n, a fixed line cap and at least n²/C collinear
triples, take a model on at most n points, still with a dense triple
family, in which the first two marks of every record lie on one real
curve. The degree is at most n^(1/E) for any prescribed positive
integer E once n is large. The density cost is independent of E.
The second coordinates of the original set can be arbitrary reals.

GreenAxis.algebraic_ends gives the precise statement. A graph of
degree at most three through four or more model marks yields a cubic
through just as many marks of the original set.
-/

/- # Elementary bookkeeping for bounded powers of a bit scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {b c a i s u v k C m n r H N W d j : ℕ}

def SmallBits (s u a : ℕ) := a ≤ 2^(s^u)

lemma SmallBits.inflate (a1 : SmallBits s u a) (sp : 1 ≤ s) (h : u ≤ v) :
    SmallBits s v a := Nat.le_trans a1 (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right sp h))

lemma SmallBits.one (s u : ℕ) : SmallBits s u 1 := Nat.one_le_pow _ _ (by decide)

lemma SmallBits.nat (a1 : a ≤ s^u) : SmallBits s u a :=
  a1.trans Nat.lt_two_pow_self.le

lemma SmallBits.double (sp : 2 ≤ s) (u : ℕ) :
    2^(s^u)*2^(s^u) ≤ 2^(s^(u+1)) := by
  rw [← pow_add,pow_succ s,← mul_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ sp)

lemma SmallBits.times (a1 : SmallBits s u a) (b1 : SmallBits s v b) (sp : 2 ≤ s) :
    SmallBits s (max u v+1) (a*b) := by
  have p : 1 ≤ s := by omega
  exact (Nat.mul_le_mul (a1.inflate p (le_max_left u v))
    (b1.inflate p (le_max_right u v))).trans (SmallBits.double sp _)

lemma SmallBits.plus (a1 : SmallBits s u a) (b1 : SmallBits s v b) (sp : 2 ≤ s) :
    SmallBits s (max u v+1) (a+b) := by
  have p : 1 ≤ s := by omega
  have l := Nat.add_le_add (a1.inflate p (le_max_left u v)) (b1.inflate p (le_max_right u v))
  rw [← mul_two] at l
  exact (l.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow
    (by positivity : s^(max u v) ≠ 0) 2))).trans (SmallBits.double sp _)

lemma SmallBits.pow (a1 : SmallBits s u a) (b1 : b ≤ s^v) :
    SmallBits s (u+v) (a^b) := by
  unfold SmallBits
  rw [pow_add s,pow_mul]
  exact (Nat.pow_le_pow_left a1 b).trans (Nat.pow_le_pow_right (by positivity) b1)

lemma bit_limit (sp : 2 ≤ s) (mb : m ≤ s^u) (h : SmallBits s v H) :
    SmallBits s (max (u+u) (v+u)+1) (limit m H) := by
  have t := (SmallBits.nat mb).pow mb
  have f : SmallBits s (u+u) m.factorial := Nat.le_trans (Nat.factorial_le_pow _) t
  exact f.times (h.pow mb) sp

lemma bit_max (sp : 2 ≤ s) (mb : m ≤ s^u) (h : SmallBits s u H) :
    SmallBits s (4*u+4) (maxCoord m H) := by
  have l := bit_limit sp mb h
  have t := (l.plus (SmallBits.one s 0) sp).pow mb
  have p := bit_limit sp mb (h.plus t sp)
  exact p.inflate (by omega) (by omega)

lemma SmallBits.log (a1 : SmallBits s u a) : Nat.clog 2 a ≤ s^u :=
  Nat.clog_le_of_le_pow a1

end GreenAxis
end

/- # Bit lengths of the lifted chart and its separating tests -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {b c a i s u v k C m n r H N W d j : ℕ}

lemma two_bits (s : ℕ) : SmallBits s 0 2 := by simp [SmallBits]

lemma lift_bits (sp : 2 ≤ s) (h : N ≤ 2^s) (a : r ≤ 2^s) :
    Nat.clog 2 (liftBound N r s+1) ≤ s^10 := by
  have x : SmallBits s 1 N := by simpa [SmallBits] using h
  have y : SmallBits s 1 r := by simpa [SmallBits] using a
  have z : SmallBits s 5 (2^(s^5)) := le_rfl
  have b := z.times ((y.times y sp).plus y sp) sp
  have t := ((x.times y sp).plus b sp).plus y sp
  have u := SmallBits.one s 0
  exact ((t.plus u sp).plus u sp).log

lemma val_bits (sp : 2 ≤ s) (h : Nat.clog 2 (H+1) ≤ s^10) :
    Nat.clog 2 (valBound H (s^12)) ≤ s^102 := by
  have a : SmallBits s 10 (H+1) := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) h)
  have f : 2*s^12 ≤ s^13 := by
    rw [show (13:ℕ)=12+1 by decide,pow_succ,mul_comm 2]
    exact Nat.mul_le_mul_left _ sp
  have g : SmallBits s 24 (amp H (s^12)) :=
    (a.pow f).inflate (by omega) (by decide)
  have b : (s^12)^2 ≤ s^24 := by rw [← pow_mul]
  exact ((SmallBits.nat b).times (g.times (bit_max sp b g) sp) sp).log

lemma small_quotient {a : ℕ} (u : a ≤ W+1) (v : a ≤ N) : a*(N/(W+1)+1) ≤ 2*N := by
  rw [mul_add,mul_one,two_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_right _ u).trans (Nat.mul_div_le ..)) v

lemma layer_pay (sp : 2 ≤ s) (h : Nat.clog 2 (H+1) ≤ s^10)
    (n : s^134 ≤ N) (w : s^134 ≤ W) :
    s*s^30*crossCost H N W (s^12) ≤ N := by
  let m := s*s^30*Nat.clog 2 (valBound H (s^12))
  have b : 2*m ≤ s^134 := by
    apply (Nat.mul_le_mul sp (Nat.mul_le_mul_left (s*s^30) (val_bits sp h))).trans
    exact le_of_eq (by ring)
  have g := small_quotient ((b.trans w).trans (Nat.le_succ W)) (b.trans n)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  unfold crossCost
  simpa only [m,mul_assoc] using g

lemma sample_pay (sp : 2 ≤ s) (n : s^134 ≤ N) (w : s^134 ≤ W) :
    s*GreenGrid.loss ((s^12)^2) (N/(W+1)+1) (N/s^30) ≤ 3*N := by
  have hs : 1 ≤ s := by omega
  have a : s^25*(N/s^30) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by decide : 25 ≤ 30))).trans
      (Nat.mul_div_le ..)
  have f := Nat.pow_le_pow_right hs (by decide : 97 ≤ 134)
  have b := small_quotient ((f.trans w).trans (Nat.le_succ W)) (f.trans n)
  unfold GreenGrid.loss
  linarith only [a,b]

theorem light (sp : 2 ≤ s) (h : Nat.clog 2 (H+1) ≤ s^10)
    (n : s^134 ≤ N) (w : s^134 ≤ W) : Light H N W (s^12) (N/s^30) (s^30) s := by
  have a : 1 ≤ s := by omega
  refine ⟨sp.trans (Nat.le_self_pow (by decide) _),?_,sample_pay sp n w,?_,layer_pay sp h n w⟩
  · have f := Nat.lt_mul_div_succ N (by positivity : 0 < s^30)
    apply f.trans_le
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact GreenLattice.bits_scaled (A:=1) a (by rwa [one_mul])

end GreenAxis
end

/- # The isolated integer model fits the sieve scale -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {b c a i s u v k C m n r H N W d j : ℕ}
open Filter Topology

lemma model_bits (p : 5 ≤ b) (h : SmallBits b 14 N) (t : j+1 ≤ b^14) :
    SmallBits b 150 (modelBox N j) := by
  have sp : 2 ≤ b := by omega
  have f (i : ℕ) (u : i ≤ 5) : i ≤ b^1 := by rw [pow_one];omega
  have a : SmallBits b 30 (capHeight N j) := ((two_bits b).times h sp).times
    ((h.pow ((Nat.le_succ j).trans t)).pow (f 2 (by decide))) sp
  have e : SmallBits b 18 (tests N) :=
    (bit_limit sp (f 4 (by decide)) (h.pow (f 3 (by decide)))).plus h sp
  have g : SmallBits b 34 (testSize (capHeight N j) (tests N)) :=
    (SmallBits.nat (f 5 le_rfl)).times ((e.times (a.pow (f 5 le_rfl)) sp).times a sp) sp
  have u := bit_max sp (t.trans (Nat.pow_le_pow_right (by omega) (by decide : 14 ≤ 34))) g
  have r := ((SmallBits.nat t).times (a.times u sp) sp).plus a sp
  exact r.inflate (by omega) (by decide)

lemma model_rounds (sp : 5 ≤ b) (c : 6*stage k C ≤ b)
    (n1 : n ≤ N) (h : SmallBits b 11 N) (v : j ≤ rounds (stage k C) n) :
    j+1 ≤ b^14 := by
  have a : 1 ≤ b^11 := Nat.one_le_pow _ _ (by omega)
  have u := (Nat.clog_mono_right 2 n1).trans h.log
  have t := v.trans (Nat.mul_le_mul c (Nat.add_le_add_right u 1))
  have p := Nat.pow_le_pow_right (by omega : 1 ≤ b) (by decide : 1 ≤ 12)
  have f := Nat.mul_le_mul_right (b^12) ((by decide : 3 ≤ 5).trans sp)
  rw [pow_one] at p
  have e := Nat.pow_le_pow_right (by omega : 1 ≤ b) (by decide : 13 ≤ 14)
  linarith only [t,p,f,e,sp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/mo-376929.lean#L3391-L3423 (via LTS Wiki)
lemma eventually_mul_poly_le_two_pow (c C : ℕ) : ∃ L0, ∀ ℓ ≥ L0, c * (ℓ + 1) ^ C + c ≤ 2 ^ ℓ := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)) ^ C / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have ht1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ C / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hcpos : (0 : ℝ) < 1 / (4 * ((c : ℝ) + 1)) := by positivity
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hcpos))
  refine ⟨max L1 (2 * c + 2), fun ℓ hℓ => ?_⟩
  have h1 := hL1 ℓ (le_trans (le_max_left _ _) hℓ)
  have hℓc : 2 * c + 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  rw [div_lt_iff₀ hpos] at h1
  -- c (ℓ+1)^C ≤ 2^ℓ / 2
  have hA : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / 2 := by
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have : ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
      rw [pow_succ] at h1
      have e : 1 / (4 * ((c : ℝ) + 1)) * ((2 : ℝ) ^ ℓ * 2) = (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
        field_simp; ring
      linarith
    calc (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (c : ℝ) * ((2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left this hc0
      _ ≤ (2 : ℝ) ^ ℓ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
  -- c ≤ 2^ℓ / 2
  have hB : (c : ℝ) ≤ (2 : ℝ) ^ ℓ / 2 := by
    have h2 : 2 * c + 2 ≤ 2 ^ ℓ := le_trans hℓc (Nat.lt_two_pow_self).le
    have : ((2 * c + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h2
    push_cast at this; linarith
  have : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C + c ≤ (2 : ℝ) ^ ℓ := by linarith
  exact_mod_cast this

lemma model_scale (k C t : ℕ) :
    ∃ B, ∀ i ≥ B, ∀ N < GreenLattice.start k (t*(i+1)), ∀ n ≤ N,
      ∀ j ≤ rounds (stage k C) n, N ≤ 2^(2^i) ∧ modelBox N j < 2^(2^i) := by
  obtain ⟨L,h⟩ := eventually_mul_poly_le_two_pow 1 150
  refine ⟨L+5+6*stage k C+GreenLattice.factor k*t^10,?_⟩
  intro i hi N hn n le j r
  let b := i+1
  have a : GreenLattice.factor k*t^10 ≤ b := by unfold b;omega
  have z : SmallBits b 11 N := by
    apply hn.le.trans
    unfold GreenLattice.start
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_pow,← mul_assoc,show (11:ℕ)=10+1 by decide,pow_succ b 10,mul_comm (b^10)]
    exact Nat.mul_le_mul_right _ a
  have p : 5 ≤ b := by unfold b;omega
  have v := model_rounds p (by unfold b;omega : 6*stage k C ≤ b) le z r
  have u : b^150 < 2^i := by simpa [b] using h i (by omega)
  have g := Nat.pow_lt_pow_right (by decide : 1 < 2) u
  exact ⟨Nat.le_trans (z.inflate (by omega) (by decide : 11 ≤ 150)) g.le,
    lt_of_le_of_lt (model_bits p (z.inflate (by omega) (by decide)) v) g⟩

end GreenAxis
end

/- # Choosing a chart scale with arbitrarily slow power growth -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
variable {b c a i s u v k C m n r H N W d j : ℕ}
open GreenLattice (start start_lower)
variable {t E R L : ℕ}

lemma scale_band (p : 0 < t) (big : start k (t*i) ≤ N) :
    ∃ j ≥ i, start k (t*j) ≤ N ∧ N < start k (t*(j+1)) := by
  have b (x) (h : start k (t*x) ≤ N) : x ≤ N := by
    have le : 2^(t*x) ≤ (2^(t*x))^200 :=
      Nat.le_self_pow (by decide) _
    exact (Nat.le_mul_of_pos_left _ p).trans
      (Nat.lt_two_pow_self.le.trans (le.trans ((start_lower k _).trans h)))
  let good (j : ℕ) := start k (t*j) ≤ N
  let m := Nat.findGreatest good N
  refine ⟨m,Nat.le_findGreatest (P:=good) (b i big) big,
    Nat.findGreatest_spec (P:=good) (b i big) big,?_⟩
  by_contra! h
  exact Nat.findGreatest_is_greatest (P:=good) (Nat.lt_succ_self m) (b _ h) h

structure Band (k C n N L E r j s : ℕ) : Prop where
  scale : 2 ≤ s
  lower : L ≤ s
  upper : s ≤ 2^j
  pos : 0 < j
  large : start k j ≤ N
  slow : (s^43)^E ≤ n
  side : N ≤ 2^s
  model : modelBox N r < 2^s
  prime : s^134 ≤ (2^j)^100
  room : s^134 ≤ N

lemma Band.light (h : Band k C n N L E r j s) :
    Light (liftBound N (modelBox N r) s) N ((2^j)^100) (s^12) (N/s^30) (s^30) s :=
  GreenAxis.light h.scale (lift_bits h.scale h.side h.model.le) h.room h.prime

theorem bands (k C L E : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ N, n ≤ N → N ≤ C*n → ∀ r ≤ rounds (stage k C) n,
      ∃ j s, Band k C n N L E r j s := by
  let t := 43*E+2
  obtain ⟨B,h⟩ := model_scale k C t
  let i := B+L+C+2
  refine ⟨start k (t*i),?_⟩
  intro n big N lo hi r rc
  have tp : 0 < t := by unfold t;omega
  obtain ⟨m,a,p,q⟩ := scale_band tp (big.trans lo)
  obtain ⟨x,y⟩ := h m (by unfold i at a;omega) N q n lo r rc
  let s := 2^m
  have lt : m < s := Nat.lt_two_pow_self
  have sp : 2 ≤ s := by unfold i at a;omega
  have mp : 0 < m := by unfold i at a;omega
  have e : 2^(t*m) = s^t := by unfold s;rw [← pow_mul,mul_comm m]
  have u : s ≤ 2^(t*m) := by rw [e];exact Nat.le_self_pow tp.ne' _
  have g : s^t ≤ N := e.symm.le.trans
    ((Nat.le_self_pow (by decide : 200 ≠ 0) _).trans ((start_lower k _).trans p))
  have small : (s^43)^E ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s)
    have b : C ≤ s := by unfold i at a;omega
    apply le_trans _ (hi.trans (Nat.mul_le_mul_right _ b))
    rw [← pow_mul,← pow_succ']
    exact (Nat.pow_le_pow_right (by omega : 0 < s) (by unfold t;omega : 43*E+1 ≤ t)).trans g
  refine ⟨t*m,s,sp,by unfold i at a;omega,u,Nat.mul_pos tp mp,p,small,x,y,?_,?_⟩
  · rw [e,← pow_mul s t 100]
    exact Nat.pow_le_pow_right (by omega : 0 < s) (by unfold t;omega : 134 ≤ t*100)
  apply le_trans _ ((start_lower k _).trans p)
  exact (Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 134 ≤ 200)).trans
    (Nat.pow_le_pow_left u _)

end GreenAxis
end

/- # Keeping a dense family with both first marks on a single curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

open GreenHeight (readPt Ray)
variable {L₀ E r s : ℕ} {V : Finset Ray} {F : Curve}

lemma circulate (g : triples A T) : triples A (spin T) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨x,y,z,xy,xz,yz,col⟩ := g _ hu
  refine ⟨y,z,x,yz,xy.symm,xz.symm,?_⟩
  change u.1 ∈ line[ℝ,u.2.1,u.2.2]
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) col yz]
  exact left_mem_affineSpan_pair ..

def firstTwo (B : Finset P) (t : Triple) := t.1 ∈ B ∧ t.2.1 ∈ B

def covered (T : Finset Triple) (B : Finset P) :=
  ((T ∪ spin T) ∪ spin (spin T)).filter (firstTwo B)

lemma covered_valid (g : triples A T) (B : Finset P) : triples A (covered T B) := by
  intro t ht
  rcases mem_union.mp (mem_filter.mp ht).1 with e|e
  · rcases mem_union.mp e with v|v
    · exact g _ v
    exact circulate g _ v
  exact circulate (circulate g) _ e

lemma covered_count (T : Finset Triple) (B : Finset P) :
    T.card ≤ (T.filter (few B)).card+3*(covered T B).card := by
  let G := covered T B
  have a : T ⊆ T.filter (few B) ∪ ((G ∪ spin G) ∪ spin (spin G)) := by
    intro t ht
    by_cases v : firstTwo B t
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ ht),v⟩)))
    by_cases w : firstTwo B (turn t)
    · have h : turn t ∈ G := mem_filter.mpr ⟨mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ ht)),w⟩
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem turn (mem_image_of_mem turn h)))
    by_cases y : firstTwo B (turn (turn t))
    · have h : turn (turn t) ∈ G := mem_filter.mpr
        ⟨mem_union_right _ (mem_image_of_mem turn (mem_image_of_mem turn ht)),y⟩
      exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem turn h)))
    exact mem_union_left _ (mem_filter.mpr ⟨ht,v,w,y⟩)
  apply ((card_le_card a).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  apply (card_union_le ..).trans
  rw [spin_card,spin_card]
  apply (Nat.add_le_add_right (card_union_le ..) _).trans
  rw [spin_card]
  exact le_of_eq (by unfold G;ring)

def threshold (k C D : ℕ) := C*D*extraction k+1+2*D*sieveCost k*C

lemma enough (np : 0 < n) (b : m ≤ n) (x : N ≤ C*n) (l : threshold k C D ≤ s)
    (u : n^2 ≤ D*(extraction k*m^2)) : N < s*m := by
  have a : n ≤ D*extraction k*m := by
    apply Nat.le_of_mul_le_mul_right _ np
    rw [← sq]
    exact u.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (show m^2 ≤ m*n by rw [sq];exact Nat.mul_le_mul_left _ b))).trans (le_of_eq (by ring)))
  have mp : 0 < m := Nat.pos_of_mul_pos_left (np.trans_le a)
  have f : C*D*extraction k < s := by unfold threshold at l;omega
  apply x.trans_lt
  exact (Nat.mul_le_mul_left C a).trans_lt (by
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right f mp)

lemma keep_density (l : threshold k C D ≤ s) (x : N ≤ C*n) (b : m ≤ n)
    (t : n^2 ≤ D*T.card) (e : s*(T.filter (few B)).card ≤ sieveCost k*N*m) :
    n^2 ≤ 6*D*(covered T B).card := by
  have a : 2*D*sieveCost k*C ≤ s := by unfold threshold at l;omega
  have f := (Nat.mul_le_mul_left D (covered_count T B))
  have p := Nat.mul_le_mul_left (sieveCost k) (Nat.mul_le_mul x b)
  have sp : 0 < s := by unfold threshold at l;omega
  apply Nat.le_of_mul_le_mul_left _ sp
  linarith only [Nat.mul_le_mul_left s (t.trans f),Nat.mul_le_mul_left (2*D) (e.trans
    ((show sieveCost k*N*m = sieveCost k*(N*m) from by ring).le.trans p)),
    Nat.mul_le_mul_right (n^2) a]

end GreenAxis
end

/- # One short projection gives algebraic endpoints of arbitrarily small power degree -/

noncomputable section
open scoped Classical
open Finset

namespace GreenAxis

open Real
open OrchardRoots OrchardRoots.Motion
open OrchardRoots.Web (Latin Triple)
open OrchardRoots.Energy (Planar mark)
open GreenBlocks GreenFreeze GreenRecords
variable {A B S X Y : Finset P} {T U : Finset Triple} {L : Latin}
  {k C D N n m l j h H : ℕ} {u w x y z : P} {t v : Triple} {i a b : Fin 3}
variable {f : P → ℕ} {G : P → ℝ} {a₁ a₂ a₃ : ℤ}
open GreenHeight (orient orient_collinear axis_zero)

open GreenHeight (readPt Ray)
variable {L₀ E r s : ℕ} {V : Finset Ray} {F : Curve}

structure Endpoints (A B : Finset P) (T : Finset Triple) (F : Curve) (k C N E : ℕ) : Prop where
  smaller : B.card ≤ A.card
  columns : Columns B N indexX
  cap : Green69.AtMostOnLine k B
  valid : triples B T
  dense : A.card^2 ≤ C*T.card
  transfer : returns A B
  nz : F ≠ 0
  degree : F.totalDegree^E ≤ A.card
  ends : ∀ t ∈ T, value F t.1=0 ∧ value F t.2.1=0

lemma projection_finish (hk : 0 < k) (p : 0 < A.card) (x : N ≤ C*A.card)
    (b : Band k C A.card N (threshold k C D) E r j s)
    (h : AxisChart V (liftBound N (modelBox N r) s) k N s)
    (small : V.card ≤ A.card) (g : triples (V.image readPt) T)
    (dense : A.card^2 ≤ D*T.card) (ret : returns A (V.image readPt)) :
    ∃ B U F, Endpoints A B U F k (6*D) N E := by
  have eq := card_image_of_injOn h.inj
  have a := g.bound h.cap
  rw [eq] at a
  have n := enough p small x b.lower (dense.trans (Nat.mul_le_mul_left _ a))
  have sp := b.scale
  obtain ⟨F,u,d,e⟩ := h.cover hk b.pos (by omega) b.upper b.large
    (n.trans_le (Nat.mul_le_mul_right _ b.upper)) b.light
  let B := V.image readPt
  refine ⟨B,covered T (surface B F),F,eq.le.trans small,h.col,h.cap,
    covered_valid g _,keep_density b.lower x small dense (e T g),ret,u,?_,?_⟩
  · have l : F.totalDegree ≤ s^43 := d.trans
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sp)).trans (le_of_eq (by ring)))
    exact (Nat.pow_le_pow_left l E).trans b.slow
  intro t ht
  obtain ⟨v,w⟩ := (mem_filter.mp ht).2
  exact ⟨(mem_filter.mp v).2,(mem_filter.mp w).2⟩

lemma Columns.card (h : Columns A N f) : A.card ≤ N := by
  rw [← card_range N]
  exact card_le_card_of_injOn f (fun _ q => mem_range.mpr (h.bound _ q)) h.inj

/-- Let E be any fixed positive integer. With a short integer projection and
arbitrary real ordinates, a dense set of triples yields a dense model whose
first two marks are on one real curve of degree at most the E-th root of the
original size. The loss of density is independent of E. The model still
transfers cubic graphs to the original set. -/
theorem algebraic_ends (k C E : ℕ) (hk : 0 < k) (cp : 0 < C) :
    ∃ n₀, ∀ {A : Finset P} {N : ℕ} {f : P → ℕ} {T : Finset Triple},
      n₀ ≤ A.card → Columns A N f → N ≤ C*A.card → Green69.AtMostOnLine k A →
      triples A T → A.card^2 ≤ C*T.card →
      ∃ B U F, Endpoints A B U F k (6*factor k C) N E := by
  obtain ⟨n₀,v⟩ := bands k C (threshold k C (factor k C)) E
  refine ⟨n₀+1,?_⟩
  intro A N f T a h x cap g t
  have p : 0 < A.card := by omega
  obtain ⟨r,y,S,U,sa,col,u,m,z,w,ret⟩ := rational_model h cap g t
    (card_pos.mp p) (p.trans_le h.card) hk cp
  obtain ⟨j,s,b⟩ := v A.card (by omega) N h.card x r y
  obtain ⟨V,Y,l,bb,e,Q,R⟩ := clear_model col u hk z ret b.model m
  rw [← e] at w
  exact projection_finish hk p x b l (bb.le.trans sa) Q w R

end GreenAxis
end
