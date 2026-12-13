import SmoothDivisor

/-! # Arithmetic height with the full additive-energy exponent

For n marks with at most k on a line in a grid of side N, the number
of ordered collinear triples is at most a constant depending on k
times N n exp(−c_k (log N)^(1/5)). For signed rational representatives
with arbitrary denominators and homogeneous height below H, the estimate
is H² n exp(−c_k (log H)^(1/5)) with another constant depending on k.

This improves the previous 1/10 by applying the interpolation determinant
on subsets and restricting to small congruence classes at each step.
The other classes are handled by counting distinct primes on a pair.
See PrimeClasses, PrimeDescent, InsideClasses and SmoothDivisor. The
short-relation argument uses AlmostPeriods and the same seven changes
of chart as RationalHeight.

Theorems grid_pairs and rational_pairs apply to the exact rich-pair
count from Green 69. Theorems grid_decay and rational_decay state
the explicit stretched exponential bound in real arithmetic.
-/

/- # Larger height ranges with fifth powers in the threshold -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {k N H j l m i d U M L B n : ℕ}
open GreenGrid (grid pt pt_inj Cell)
open GreenHeight (Ray Chart readPt)
open OrchardRoots GreenBlocks OrchardRoots.Web OrchardRoots.Motion GreenRecords
variable {S : Finset Cell} {V : Finset Ray} {T : Finset Triple} {A : Finset P}

/-- Explicit threshold for the fifth power of the logarithmic gain. -/
def factor (k : ℕ) := 520*(GreenLattice.width k *1024)^5 + 640001
def start (k j : ℕ) := 2^(factor k * j^5)
def bits (k j : ℕ) := 2^1024+2*factor k*(j+1)^5
def logFactor (k : ℕ) := 2*(2^1024+2*factor k)
def rate (k : ℕ) := 412+8*factor k+4*feeCap (logFactor k)

lemma height_mono (h : i ≤ j) (k : ℕ) : start k i ≤ start k j :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

lemma big_med (k j : ℕ) : (2^(depth j))^5000 ≤ start k j := by
  rw [← pow_mul,start,depth]
  apply Nat.pow_le_pow_right (by decide)
  have f : 640000 ≤ factor k := by unfold factor;omega
  apply le_trans _ (Nat.mul_le_mul f (Nat.le_self_pow (by decide : 5 ≠ 0) j))
  exact le_of_eq (by ring)

lemma big_prime (k j : ℕ) : (2^j)^200 ≤ start k j := by
  apply le_trans _ (big_med k j)
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) (depth_ge j)) _).trans
    (Nat.pow_le_pow_right (by positivity) (by decide))

lemma choose_band (h : start k j ≤ N) : ∃ m ≥ j, start k m ≤ N ∧ N < start k (m+1) := by
  have b (x) (hx : start k x ≤ N) : x ≤ N :=
    ((Nat.lt_two_pow_self (n:=x)).le.trans (Nat.le_self_pow (by decide : 200 ≠ 0) _)).trans
      ((big_prime k x).trans hx)
  let good (i : ℕ) := start k i ≤ N
  let m := Nat.findGreatest good N
  refine ⟨m,Nat.le_findGreatest (P:=good) (b j h) h,
    Nat.findGreatest_spec (P:=good) (b j h) h,?_⟩
  by_contra! e
  exact Nat.findGreatest_is_greatest (P:=good) (Nat.lt_succ_self m) (b _ e) e

lemma bits_low (k j : ℕ) : 2^1024 ≤ bits k j := Nat.le_add_right ..

lemma bits_pos (k j : ℕ) : 0 < bits k j := lt_of_lt_of_le (by positivity) (bits_low k j)

lemma bits_rate (k j : ℕ) : 2*bits k j ≤ logFactor k*(j+1)^5 := by
  have z := Nat.mul_le_mul_left (2^1024) (Nat.one_le_pow 5 (j+1) (Nat.succ_pos j))
  unfold bits logFactor
  linarith only [z]

lemma bits_prime (small : N < start k (j+1)) :
    Nat.clog 2 (N+1) ≤ factor k*(2^j)^10 :=
  (Nat.clog_le_of_le_pow (show N+1 ≤ 2^(factor k * (j+1)^5) from small)).trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=j)) _).trans
      (Nat.pow_le_pow_right (by positivity) (by decide))))

lemma bits_height (small : N < start k (j+1)) :
    Nat.clog 2 (N^2+1) ≤ bits k j := by
  apply le_trans _ (Nat.le_add_left _ (2^1024))
  apply Nat.clog_le_of_le_pow
  rw [mul_assoc, mul_comm 2, pow_mul]
  have lt : N^2 < start k (j+1)^2 := Nat.pow_lt_pow_left small (by decide)
  exact lt

lemma bits_grid (small : N < start k (j+1)) :
    Nat.clog 2 (N+1) ≤ bits k j :=
  (Nat.clog_mono_right _ (Nat.add_le_add_right (Nat.le_self_pow (by decide : 2 ≠ 0) N) 1)).trans
    (bits_height small)

end GreenContent
end

/- # A fifth-power budget for large contents in either arithmetic setting -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {k N H j l m i d U M L B n : ℕ}
open GreenGrid (grid pt pt_inj Cell)
open GreenHeight (Ray Chart readPt)
open OrchardRoots GreenBlocks OrchardRoots.Web OrchardRoots.Motion GreenRecords
variable {S : Finset Cell} {V : Finset Ray} {T : Finset Triple} {A : Finset P}

lemma two_lower (hj : 0 < j) : 2 ≤ 2^j := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j from hj)

lemma grid_prime (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt))
    (hk : 1 ≤ k) (hj : 0 < j) (big : start k j ≤ N) (small : N < start k (j+1)) :
    2^j*(GreenGrid.primePairs S ((2^j)^100)).card ≤ (408+8*factor k)*k*N*S.card := by
  have b := two_lower hj
  have d : 2 ≤ (2^j)^12 := b.trans (Nat.le_self_pow (by decide) _)
  have f := GreenSmooth.prime_real s (capped_of_green cap)
    (by positivity : 0 < (2^j)^50) d ((2^j)^100)
  have q := GreenLattice.prime_scaled hk ((by decide : 1 ≤ 2).trans b)
    ((big_prime k j).trans big) (bits_prime small) (GreenLattice.column_bound s cap)
  exact_mod_cast (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) (2^j))).trans q

theorem grid_rate (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt))
    (hk : 1 ≤ k) (hj : 0 < j) (big : start k j ≤ N) (small : N < start k (j+1)) :
    2^j*(GreenSmooth.bigPairs S (log (cutoff j+1:ℝ))).card ≤ rate k*k*N*S.card := by
  have c := capped_of_green cap
  have f := three_cost (P:=GreenGrid.primePairs S ((2^j)^100)) hj
    (fun _ q => GreenSmooth.pairs_nz q) (GreenSmooth.grid_domination s c)
    (bits_pos k j) (bits_rate k j) (fun _ a b => GreenSmooth.smooth_residual a b)
  have u := grid_prime s cap hk hj big small
  have w := (Nat.mul_le_mul_left _ (selected_pairs S GreenSmooth.content (bits k j)
    (depth j))).trans (grid_medium s c hk ((big_med k j).trans big)
      (bits_grid small) (bits_low k j))
  apply f.trans
  apply (Nat.add_le_add_right (Nat.add_le_add u w) _).trans
  unfold rate GreenSmooth.scaleCost
  linarith only [Nat.zero_le (k*N*S.card*feeCap (logFactor k))]

theorem ray_rate (s : Chart V H k) (hk : 1 ≤ k) (hj : 0 < j)
    (big : start k j ≤ H) (small : H < start k (j+1)) :
    2^j*(GreenHeight.bigPairs V (log (cutoff j+1:ℝ))).card ≤ rate k*k*H^2*V.card := by
  have f := three_cost (P:=GreenHeight.primePairs V ((2^j)^100)) hj
    (fun _ q => s.pairs_nz q) s.domination
    (bits_pos k j) (bits_rate k j) (fun _ a b => GreenHeight.smooth_residual a b)
  have u := s.prime_rate hk (two_lower hj) ((big_prime k j).trans big) (bits_prime small)
  have w := (Nat.mul_le_mul_left _ (selected_pairs V GreenHeight.content (bits k j)
    (depth j))).trans (ray_medium s hk ((big_med k j).trans big)
      (bits_height small) (bits_low k j))
  apply f.trans
  apply (Nat.add_le_add_right (Nat.add_le_add u w) _).trans
  unfold rate GreenHeight.budget
  exact le_of_eq (by ring)

end GreenContent
end

/- # Paying for all short relations with the additive energy saving -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {k N H j l m i d U M L B n : ℕ}
open GreenGrid (grid pt pt_inj Cell)
open GreenHeight (Ray Chart readPt)
open OrchardRoots GreenBlocks OrchardRoots.Web OrchardRoots.Motion GreenRecords
variable {S : Finset Cell} {V : Finset Ray} {T : Finset Triple} {A : Finset P}

def saving (j : ℕ) := 5000*1024*j

lemma steps_le (k : ℕ) (hj : 0 < j) : GreenPeriods.steps k (saving j) ≤
    GreenLattice.width k *1024*j := by
  have b := Nat.mul_le_mul_left (Nat.clog 2 k) (show 1 ≤ j from hj)
  unfold GreenPeriods.steps saving GreenLattice.width
  linarith only [b,hj,Nat.zero_le (Nat.clog 2 k)]

lemma energy_le (k j : ℕ) :
    2^j * 2^(520*(GreenLattice.width k *1024*j)^5) ≤ start k j := by
  rw [← pow_add,start]
  apply Nat.pow_le_pow_right (by decide)
  unfold factor
  linarith only [Nat.le_self_pow (by decide : 5 ≠ 0) j,Nat.zero_le (j^5)]

lemma energy (hj : 0 < j) (cap : Green69.AtMostOnLine k A) (big : start k j ≤ N)
    (many : N < 2^j*A.card) :
    2^saving j*GreenRatios.energy A ≤ A.card^3 := by
  have c := (energy_le k j).trans_lt (big.trans_lt many)
  exact (GreenPeriods.energy_drop cap (steps_le k hj) (Nat.lt_of_mul_lt_mul_left c)).le

lemma menu (hj : 0 < j) :
    (2^j)^8*25*((2*cutoff j+1)*(cutoff j+1))^6 ≤ 2^saving j := by
  have h : 0 < cutoff j := pow_pos (roof_pos _) _
  have small : (2*cutoff j+1)*(cutoff j+1) ≤ 6*(cutoff j)^2 := by
    exact (Nat.mul_le_mul (show 2*cutoff j+1 ≤ 3*cutoff j by omega)
      (show cutoff j+1 ≤ 2*cutoff j by omega)).trans (le_of_eq (by ring))
  calc
    _ ≤ (2^j)^8*25*(6*cutoff j^2)^6 := by gcongr
    _ = (2^j)^8*(25*6^6)*(cutoff j)^12 := by ring
    _ ≤ (2^j)^8*(2^21)*(cutoff j)^12 := by gcongr;decide
    _ ≤ _ := by
      unfold cutoff roof depth saving
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega

lemma ray_short {w : P} (s : Chart V H k) (h : GreenHeight.generic V w)
    (hk : 1 ≤ k) (hj : 0 < j) (big : start k j ≤ H) (many : H < 2^j*V.card) :
    2^j*(GreenHeight.small V w (cutoff j)).card ≤ V.card^2 := by
  have q := energy hj (h.cap s hk) big (by rwa [card_image_of_injOn (h.inj s)])
  rw [card_image_of_injOn (h.inj s)] at q
  have m : (2^j)^2*(2*cutoff j+1)^6 ≤ 2^saving j := by
    apply le_trans _ (menu hj)
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by positivity : 0 < 2^j)
      (by decide : 2 ≤ 8)).trans (Nat.le_mul_of_pos_right _ (by decide)))
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (GreenHeight.small_mass V w (cutoff j))).trans
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ m).trans
  linarith only [Nat.mul_le_mul_left V.card q]

end GreenContent
end

/- # A fifth-root saving in the capped grid and positive projective chart -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {k N H j l m i d U M L B n : ℕ}
open GreenGrid (grid pt pt_inj Cell)
open GreenHeight (Ray Chart readPt)
open OrchardRoots GreenBlocks OrchardRoots.Web OrchardRoots.Motion GreenRecords
variable {S : Finset Cell} {V : Finset Ray} {T : Finset Triple} {A : Finset P}

def charge (k : ℕ) := extraction k + k^2 + k + rate k*k^4

lemma grid_band (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt))
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples (S.image pt) T)
    (big : start k j ≤ N) (sm : N < start k (j+1)) :
    2^j*T.card ≤ charge k*N*S.card := by
  by_cases a : 2^j*S.card ≤ N
  · have u := g.bound cap
    rw [card_image_of_injective _ pt_inj] at u
    calc
      _ ≤ 2^j * (extraction k*S.card^2) := Nat.mul_le_mul_left _ u
      _ = extraction k*(2^j*S.card)*S.card := by ring
      _ ≤ charge k*N*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (by unfold charge;omega) a)
  have f := energy hj cap big (by rw [card_image_of_injective _ pt_inj];exact lt_of_not_ge a)
  rw [card_image_of_injective _ pt_inj] at f
  have short := GreenLattice.scaled_low hk cap f (menu hj)
  have tail := grid_rate s cap hk hj big sm
  apply (Nat.mul_le_mul_left _ (GreenSmooth.grid_split cap g (cutoff j))).trans
  unfold charge
  linarith only [short,Nat.mul_le_mul_right (k*S.card) (GreenLattice.column_bound s cap),
    Nat.mul_le_mul_right (k^3) tail,Nat.zero_le (extraction k*N*S.card),Nat.zero_le (k*N*S.card)]

lemma positive_band (s : Chart V H k) (hk : 1 ≤ k) (hj : 0 < j)
    (g : triples (V.image readPt) T) (big : start k j ≤ H) (sm : H < start k (j+1)) :
    2^j*T.card ≤ charge k*H^2*V.card := by
  by_cases a : 2^j*V.card ≤ H
  · have u := g.bound s.cap
    rw [card_image_of_injOn s.inj] at u
    calc
      _ ≤ 2^j * (extraction k*V.card^2) := Nat.mul_le_mul_left _ u
      _ = extraction k*(2^j*V.card)*V.card := by ring
      _ ≤ charge k*H^2*V.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (by unfold charge;omega) (a.trans (Nat.le_self_pow (by decide) _)))
  obtain ⟨v,h⟩ := GreenHeight.choose_generic V
  have short := ray_short s h hk hj big (lt_of_not_ge a)
  have tail := ray_rate s hk hj big sm
  apply (Nat.mul_le_mul_left _ (h.split s g (cutoff j))).trans
  unfold charge
  linarith only [short,Nat.mul_le_mul_right V.card s.card,Nat.mul_le_mul_right (k^3) tail,
    Nat.zero_le (extraction k*H^2*V.card),Nat.zero_le (k^2*H^2*V.card)]

theorem grid_triples (sub : A ⊆ grid N) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples A T) (big : start k j ≤ N) :
    2^j*T.card ≤ charge k*N*A.card := by
  obtain ⟨S,s,rfl⟩ := GreenLattice.grid_source sub
  rw [card_image_of_injective _ pt_inj]
  obtain ⟨m,le,e,f⟩ := choose_band big
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)).trans
    (grid_band s cap hk (hj.trans_le le) g e f)

theorem positive_triples (h : ∀ x ∈ A, GreenHeight.possible H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples A T) (big : start k j ≤ H) :
    2^j*T.card ≤ charge k*H^2*A.card := by
  obtain ⟨V,s,rfl⟩ := GreenHeight.realize h cap
  rw [card_image_of_injOn s.inj]
  obtain ⟨m,le,e,f⟩ := choose_band big
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)).trans
    (positive_band s hk (hj.trans_le le) g e f)

end GreenContent
end

/- # All signed projective points and the original rich-pair counts -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {k N H j l m i d U M L B n : ℕ}
open GreenGrid (grid pt pt_inj Cell)
open GreenHeight (Ray Chart readPt)
open OrchardRoots GreenBlocks OrchardRoots.Web OrchardRoots.Motion GreenRecords
variable {S : Finset Cell} {V : Finset Ray} {T : Finset Triple} {A : Finset P}
open GreenHeight (move region visible visible_triples visible_inj to_positive
  region_cap rational possible cover)
open GreenLattice (records)

-- Apply the seven changes of chart from RationalHeight.
lemma visible_bound (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples A T) (big : start k j ≤ H) (hi : i ∈ range 7) :
    2^j*(visible T i).card ≤ charge k*(2600*H)^2*A.card := by
  have p (x) (hx : x ∈ (region A i).image (move i)) : possible (2600*H) x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨t,u⟩ := mem_filter.mp ha
    exact to_positive hi (h _ t) u
  have b := positive_triples p (region_cap cap hk i) hk hj (visible_triples g i)
    (big.trans (Nat.le_mul_of_pos_left H (by decide)))
  rw [card_image_of_injOn (visible_inj T i)] at b
  exact b.trans (Nat.mul_le_mul_left _ (card_image_le.trans (card_filter_le ..)))

def signedCost (k : ℕ) := 7*2600^2*charge k

/-- All signed rational points of height strictly below H are allowed,
with arbitrary denominators. The cap applies to ordinary real lines. -/
theorem rational_triples (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (g : triples A T) (big : start k j ≤ H) :
    2^j*T.card ≤ signedCost k*H^2*A.card := by
  apply (Nat.mul_le_mul_left _ (cover T)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun i hi => visible_bound h cap hk hj g big hi)).trans
  rw [sum_const,card_range,smul_eq_mul]
  unfold signedCost
  exact le_of_eq (by ring)

theorem rational_pairs (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (big : start k j ≤ H) :
    2^j*Green69.numPairsWithThird A ≤ signedCost k*H^2*A.card := by
  obtain ⟨T,g,e⟩ := records A
  rw [← e]
  exact rational_triples h cap hk hj g big

theorem rational_lower (h : ∀ x ∈ A, rational H x) (cap : Green69.AtMostOnLine k A)
    (hk : 1 ≤ k) (hj : 0 < j) (big : start k j ≤ H)
    {D : ℕ} (many : A.card^2 ≤ D*Green69.numPairsWithThird A) :
    2^j*A.card ≤ D*signedCost k*H^2 := by
  by_cases ne : A.Nonempty
  · have g := rational_pairs h cap hk hj big
    apply Nat.le_of_mul_le_mul_right _ ne.card_pos
    linarith only [Nat.mul_le_mul_left (2^j) many,Nat.mul_le_mul_left D g]
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem grid_pairs (hj : 0 < j) (hk : 1 ≤ k)
    (sub : A ⊆ grid N) (cap : Green69.AtMostOnLine k A) (big : start k j ≤ N) :
    2^j*Green69.numPairsWithThird A ≤ charge k*N*A.card := by
  obtain ⟨T,g,e⟩ := records A
  rw [← e]
  exact grid_triples sub cap hk hj g big

lemma grid_lower (hj : 0 < j) (hk : 1 ≤ k)
    (sub : A ⊆ grid N) (cap : Green69.AtMostOnLine k A) (big : start k j ≤ N)
    {D : ℕ} (many : A.card^2 ≤ D*Green69.numPairsWithThird A) :
    2^j*A.card ≤ D*charge k*N := by
  by_cases ne : A.Nonempty
  · have g := grid_pairs hj hk sub cap big
    apply Nat.le_of_mul_le_mul_right _ ne.card_pos
    linarith only [Nat.mul_le_mul_left (2^j) many,Nat.mul_le_mul_left D g]
  simp [not_nonempty_iff_eq_empty.mp ne]

end GreenContent
end

/- # Explicit stretched exponential estimates for every height at least one -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {k N H j l m i d U M L B n : ℕ}
open GreenGrid (grid pt pt_inj Cell)
open GreenHeight (Ray Chart readPt)
open OrchardRoots GreenBlocks OrchardRoots.Web OrchardRoots.Motion GreenRecords
variable {S : Finset Cell} {V : Finset Ray} {T : Finset Triple} {A : Finset P}

def root (k N : ℕ) := (log (N:ℝ)/(factor k:ℝ))^((5:ℝ)⁻¹)
def decay (k N : ℕ) := exp (-(root k N/2))

lemma root_le (hn : 1 ≤ N) (small : N < start k (j+1)) :
    root k N ≤ (j:ℝ)+1 := by
  have fp : 0 < (factor k:ℝ) := Nat.cast_pos.mpr (by unfold factor;omega)
  have lg : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast hn)
  have f := log_le_log (by exact_mod_cast (show 0<N from hn) : (0:ℝ)<N)
    (show (N:ℝ) ≤ start k (j+1) by exact_mod_cast small.le)
  unfold start at f
  push_cast at f
  rw [Real.log_pow] at f
  push_cast at f
  unfold root
  have t := div_nonneg lg fp.le
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg t _) (add_nonneg (Nat.cast_nonneg j) zero_le_one) (by decide : 5 ≠ 0)).mp
  have eq := Real.rpow_inv_natCast_pow t (by decide : 5 ≠ 0)
  push_cast at eq
  rw [eq]
  apply (div_le_iff₀ fp).mpr
  have a : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact f.trans ((mul_le_mul_of_nonneg_left a (mul_nonneg fp.le (pow_nonneg (add_nonneg (Nat.cast_nonneg j) zero_le_one) 5))).trans (le_of_eq (by ring)))

lemma exp_bound_all (hn : 1 ≤ N)
    (bound : ∀ j, start k j ≤ N → 2^j*n ≤ M) :
    (n:ℝ) ≤ 2*M*decay k N := by
  obtain ⟨j,_,big,sm⟩ := choose_band (k:=k) (j:=0) (N:=N) (by simpa [start] using hn)
  have b : (2:ℝ)^j*n ≤ M := by exact_mod_cast bound j big
  have e : exp (root k N/2) ≤ 2*(2:ℝ)^j := calc
    _ ≤ exp (((j:ℝ)+1)*log 2) := by
      apply exp_le_exp.mpr
      have q : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
      linarith only [root_le hn sm,mul_le_mul_of_nonneg_left q (add_nonneg (Nat.cast_nonneg j) zero_le_one)]
    _ = _ := by
      rw [add_mul,one_mul,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),mul_comm]
  unfold decay
  rw [exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (exp_pos _)).mpr
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n),b]

lemma extraction_charge (k : ℕ) : extraction k*k ≤ charge k := by
  have le : 27 ≤ rate k := by unfold rate;omega
  unfold extraction charge
  linarith only [Nat.mul_le_mul_right (k^4) le,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]

theorem grid_decay (sub : A ⊆ grid N) (cap : Green69.AtMostOnLine k A) (hk : 1 ≤ k)
    (hn : 1 ≤ N) (g : triples A T) :
    (T.card:ℝ) ≤ 2*(charge k:ℝ)*N*A.card*decay k N := by
  have f : ∀ j, start k j ≤ N → 2^j*T.card ≤ charge k*N*A.card := by
    intro j h
    rcases Nat.eq_zero_or_pos j with e|p
    · rw [e,pow_zero,one_mul]
      apply (g.bound cap).trans
      have t := Nat.mul_le_mul_right (extraction k*A.card) (GreenLattice.grid_card sub cap)
      linarith only [t,Nat.mul_le_mul_right (N*A.card) (extraction_charge k)]
    exact grid_triples sub cap hk p g h
  have a := exp_bound_all hn f
  push_cast at a
  exact a.trans (le_of_eq (by ring))

theorem rational_decay (h : ∀ x ∈ A, GreenHeight.rational H x)
    (cap : Green69.AtMostOnLine k A) (hk : 1 ≤ k) (hh : 1 ≤ H) (g : triples A T) :
    (T.card:ℝ) ≤ 2*(signedCost k:ℝ)*H^2*A.card*decay k H := by
  have f : ∀ j, start k j ≤ H → 2^j*T.card ≤ signedCost k*H^2*A.card := by
    intro j b
    rcases Nat.eq_zero_or_pos j with e|p
    · rw [e,pow_zero,one_mul]
      apply (g.bound cap).trans
      have t := Nat.mul_le_mul_right (extraction k*A.card) (GreenHeight.rational_card h cap hk)
      unfold signedCost
      linarith only [t,Nat.mul_le_mul_right (7*2600^2*H^2*A.card) (extraction_charge k)]
    exact rational_triples h cap hk p g b
  have a := exp_bound_all hh f
  push_cast at a
  exact a.trans (le_of_eq (by ring))

end GreenContent
end
