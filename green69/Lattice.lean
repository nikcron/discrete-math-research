import AlmostPeriods

/-! # Green 69 on a square integer grid

Take n points from {0,…,N−1}², with at most k points on any real line.
Theorems grid_triples and grid_pairs give a saving of 2^j relative to
the scale Nn, with constant charges k, whenever N ≥ 2^(factor k * j^10).
Here factor k = 520*(250131+ceil(log₂ k))^5 + 200.

The proof combines the determinant estimate for large primes, the moment
bound for smooth displacements, and the quasipolynomial energy estimate.
In particular, at positive density of rich ordered pairs, N/n must tend
to infinity. See height_lower, density_obstruction and green_69_of_grid.
-/

/- # The contribution from primes exceeding the cutoff -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l A : ℕ} {S : Finset Cell} {T : Finset Triple}

lemma monomial (hu : 1 ≤ u) (big : u^200 ≤ N) {i : ℕ} (hi : i ≤ 200) :
    u^i ≤ N := (Nat.pow_le_pow_right hu hi).trans big

lemma curve_loss (hk : 1 ≤ k) (hu : 1 ≤ u) (big : u^200 ≤ N) :
    u*((u^12)^2*polyCost k N (u^50) (2*u^12)) ≤ 164*k*N := by
  have n : N ≤ k*N := Nat.le_mul_of_pos_left N hk
  have a : u^49*(N/u^50) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hu (show 49 ≤ 50 by decide))).trans
      (Nat.mul_div_le ..)
  have f : u^37*k ≤ k*N := by
    rw [mul_comm];exact Nat.mul_le_mul_left _ (monomial hu big (by decide))
  have b := monomial hu big (show 49 ≤ 200 by decide)
  have c := monomial hu big (show 61 ≤ 200 by decide)
  have d := monomial hu big (show 161 ≤ 200 by decide)
  unfold polyCost arcCost exitCost
  linarith only [a,b,c,d,f,n]

lemma column_loss (hu : 1 ≤ u) (big : u^200 ≤ N) :
    u*((u^12)^2)^4*((N/(u^100+1)+1)*k) ≤ 2*k*N := by
  have a : u^97 ≤ u^100+1 :=
    (Nat.pow_le_pow_right hu (by decide : 97 ≤ 100)).trans (Nat.le_succ _)
  have q : u^97*(N/(u^100+1)) ≤ N :=
    (Nat.mul_le_mul_right _ a).trans (Nat.mul_div_le ..)
  have b := monomial hu big (show 97 ≤ 200 by decide)
  linarith only [Nat.mul_le_mul_right k q,Nat.mul_le_mul_right k b]

lemma prime_loss (hk : 1 ≤ k) (hu : 1 ≤ u) (big : u^200 ≤ N) :
    u*primeCost k N (u^50) (u^12) (u^100) ≤ 200*k*N := by
  unfold primeCost GreenGrid.loss
  linarith only [curve_loss hk hu big,column_loss (k:=k) hu big,Nat.zero_le (k*N)]

end GreenLattice
end

/- # Controlling the size of the determinant in bits -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l A : ℕ} {S : Finset Cell} {T : Finset Triple}

lemma column_bound (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt)) :
    S.card ≤ N*k := by
  have b : (univ : Finset ↥S).card ≤ (range N).card*k := by
    apply part_le (f:=fun a : ↥S => a.val.1)
    · exact fun a _ => (mem_product.mp (s a.property)).1
    intro i _
    apply column_size (capped_of_green cap)
    intro x hx y hy
    exact (show x.val.1=i from (mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm
  simpa using b

lemma bit_bound (N d : ℕ) :
    bitCost N d ≤ 2*d + Nat.clog 2 (N+1)*(2*d) := by
  apply Nat.add_le_add
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  apply Nat.clog_le_of_le_pow
  rw [pow_mul (2:ℕ)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (N+1)) _

lemma bits_scaled (hu : 1 ≤ u) (small : Nat.clog 2 (N+1) ≤ A*u^10) :
    u*bitCost N (u^12) ≤ (2+2*A)*(u^12)^2 := by
  have a := (bit_bound N (u^12)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)
  have f := Nat.pow_le_pow_right hu (show 13 ≤ 24 by decide)
  have g := Nat.pow_le_pow_right hu (show 23 ≤ 24 by decide)
  apply (Nat.mul_le_mul_left u a).trans
  linarith only [f,Nat.mul_le_mul_left A g]

lemma prime_scaled (hk : 1 ≤ k) (hu : 1 ≤ u) (big : u^200 ≤ N)
    (small : Nat.clog 2 (N+1) ≤ A*u^10) (hn : n ≤ N*k) :
    (u:ℝ)*primeTerm k N (u^50) (u^12) (u^100) n ≤
      (408+8*A:ℝ)*k*N*n := by
  have p : 0 < (u:ℝ) := by exact_mod_cast hu
  have b : (u:ℝ)*bitCost N (u^12) ≤ (2+2*(A:ℝ))*((u:ℝ)^12)^2 :=
    by exact_mod_cast bits_scaled hu small
  have m : (u:ℝ)*primeCost k N (u^50) (u^12) (u^100) ≤ 200*(k:ℝ)*N :=
    by exact_mod_cast prime_loss hk hu big
  have h : (n:ℝ) ≤ (N:ℝ)*k := by exact_mod_cast hn
  have q : (u:ℝ)*(4*bitCost N (u^12)*(n:ℝ)^2/((u:ℝ)^12)^2) ≤
      4*(2+2*(A:ℝ))*(n:ℝ)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (n:ℝ))]
  rw [primeTerm,mul_add,Nat.cast_pow]
  linarith only [q,mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2+2*(A:ℝ))*n)]

end GreenLattice
end

/- # A power moment at the scale of the ratio list -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l A : ℕ} {S : Finset Cell} {T : Finset Triple}

def weight (j : ℕ) : ℝ := 1/(400*j)
def reach (j : ℕ) : ℕ := 2^(400*j^2)

lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by unfold weight;positivity

lemma weight_small (hj : 0 < j) : weight j * log (((2^j:ℕ)^100:ℕ):ℝ) ≤ 1/4 := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold weight
  push_cast
  rw [Real.log_pow,Real.log_pow]
  push_cast
  field_simp
  linarith only [ht]

lemma weight_large (hj : 0 < j) : log ((2^j:ℕ):ℝ) ≤ weight j * log (reach j+1:ℝ) := by
  have pos : 0 < (reach j:ℝ) := by unfold reach;positivity
  have b := Real.log_le_log pos (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (weight_nonneg _))
  apply le_of_eq
  unfold reach weight
  push_cast
  rw [Real.log_pow,Real.log_pow]
  push_cast
  field_simp

lemma smooth_scale (hj : 0 < j) :
    ((2^j:ℕ):ℝ)*exp (3-weight j * log (reach j+1:ℝ)) ≤ 27 := by
  rw [← Real.exp_log (by positivity : 0 < ((2^j:ℕ):ℝ)),← Real.exp_add]
  apply le_trans (b:=exp 3)
  · exact Real.exp_le_exp.mpr (by linarith only [weight_large hj])
  have e : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have z := pow_le_pow_left₀ (exp_pos _).le e 3
  rw [← Real.exp_nat_mul] at z
  norm_num at z
  exact z

lemma divisor_scaled (hj : 0 < j) (k N n : ℕ) :
    ((2^j:ℕ):ℝ)*divisorTerm k N n (reach j) (weight j) ≤ 54*(k:ℝ)*N*n := by
  unfold divisorTerm scaleCost
  have h := smooth_scale hj
  push_cast at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : (0:ℝ) ≤ (k:ℝ)*N*n)]

end GreenLattice
end

/- # Paying for all low-height ratios with the energy estimate -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l A : ℕ} {S : Finset Cell} {T : Finset Triple}

def save (j : ℕ) := 5000*j^2

lemma menu_bound (hj : 0 < j) :
    (2^j)^8*25*((2*reach j+1)*(reach j+1))^6 ≤ 2^save j := by
  have p : 0 < reach j := by unfold reach;positivity
  have small : (2*reach j+1)*(reach j+1) ≤ 6*(reach j)^2 := by
    exact (Nat.mul_le_mul (show 2*reach j+1 ≤ 3*reach j by omega)
      (show reach j+1 ≤ 2*reach j by omega)).trans (le_of_eq (by ring))
  calc
    _ ≤ (2^j)^8*25*(6*reach j^2)^6 := by gcongr
    _ = (2^j)^8*(25*6^6)*(reach j)^12 := by ring
    _ ≤ (2^j)^8*(2^21)*(reach j)^12 := by gcongr;decide
    _ ≤ _ := by
      unfold reach save
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_left j hj]

lemma scaled_low (hk : 1 ≤ k) (cap : Green69.AtMostOnLine k (S.image pt))
    (h : 2^l * GreenRatios.energy (S.image pt) ≤ S.card^3)
    (q : u^8*25*((2*Q+1)*(Q+1))^6 ≤ 2^l) :
    u*low S Q ≤ k*S.card^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (low_power hk cap Q)).trans
  calc
    _ = k^2*S.card^13 * ((u^8*25*((2*Q+1)*(Q+1))^6)*GreenRatios.energy (S.image pt)) := by ring
    _ ≤ k^8*S.card^13 * (2^l*GreenRatios.energy (S.image pt)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by decide)))
        (Nat.mul_le_mul_right _ q)
    _ ≤ k^8*S.card^13 * S.card^3 := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end GreenLattice
end

/- # Choosing an admissible scale with explicit constants -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l A : ℕ} {S : Finset Cell} {T : Finset Triple}

def width (k : ℕ) := 250131+Nat.clog 2 k
def factor (k : ℕ) := 520*width k ^ 5 + 200
def start (k j : ℕ) := 2^(factor k * j^10)

lemma width_bound (k : ℕ) (hj : 0 < j) : steps k (save j) ≤ width k * j^2 := by
  have a : 1 ≤ j^2 := Nat.one_le_pow _ _ hj
  have b := Nat.mul_le_mul_left (Nat.clog 2 k) a
  unfold steps save width
  linarith only [a,b]

lemma start_lower (k j : ℕ) : (2^j)^200 ≤ start k j := by
  unfold start
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  by_cases h : j=0
  · simp [h]
  rw [mul_comm]
  exact Nat.mul_le_mul (by unfold factor;omega)
    (by simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (show 1 ≤ 10 by decide))

lemma energy_start (k j : ℕ) : 2^j * 2^(520*(width k*j^2)^5) ≤ start k j := by
  unfold start
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases h : j=0
  · simp [h]
  have z : j ≤ j^10 := by
    simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (show 1 ≤ 10 by decide)
  unfold factor
  linarith only [z,Nat.zero_le (j^10)]

lemma too_many_marks (hj : 0 < j) (big : start k j ≤ N) (hn : N < 2^j*S.card)
    (cap : Green69.AtMostOnLine k (S.image pt)) :
    2^save j*GreenRatios.energy (S.image pt) ≤ S.card^3 := by
  have a := (energy_start k j).trans_lt (big.trans_lt hn)
  have b : 2^(520*(width k*j^2)^5) < (S.image pt).card := by
    rw [card_image_of_injective _ pt_inj]
    exact Nat.lt_of_mul_lt_mul_left a
  have t := energy_drop cap (width_bound k hj) b
  rw [card_image_of_injective _ pt_inj] at t
  exact t.le

lemma width_small (h : N < start k (j+1)) :
    Nat.clog 2 (N+1) ≤ factor k*(2^j)^10 := by
  apply (Nat.clog_le_of_le_pow (show N+1 ≤ 2^(factor k * (j+1)^10) from h)).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=j)) _)

lemma choose_scale (big : start k j ≤ N) :
    ∃ m ≥ j, start k m ≤ N ∧ N < start k (m+1) := by
  have b (x) (h : start k x ≤ N) : x ≤ N := by
    have le : 2^x ≤ (2^x)^200 := by
      simpa using Nat.pow_le_pow_right (by positivity : 0 < 2^x) (show 1 ≤ 200 by decide)
    exact (Nat.lt_two_pow_self.le.trans le).trans ((start_lower k x).trans h)
  let good (i : ℕ) := start k i ≤ N
  let m := Nat.findGreatest good N
  refine ⟨m,Nat.le_findGreatest (P:=good) (b j big) big,
    Nat.findGreatest_spec (P:=good) (b j big) big,?_⟩
  by_contra! h
  exact Nat.findGreatest_is_greatest (P:=good) (Nat.lt_succ_self m) (b _ h) h

end GreenLattice
end

/- # A stretched-exponential saving for the grid triple count -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l A : ℕ} {S : Finset Cell} {T : Finset Triple}

def charges (k : ℕ) := extraction k + k^2 + (462+8*factor k)*k^4

lemma high_scaled (hj : 0 < j) (hk : 1 ≤ k)
    (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt))
    (h : triples (S.image pt) T) (big : start k j ≤ N) (small : N < start k (j+1)) :
    2^j*T.card ≤ 2^j*low S (reach j) + (462+8*factor k)*k^4*N*S.card := by
  let u := 2^j
  have pos : 1 ≤ u := by change 0 < u;unfold u;positivity
  have d : 2 ≤ u^12 := by
    unfold u
    rw [← pow_mul]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j*12 by omega)
  have g := grid_records s cap h (by positivity : 0 < u^50) d (by positivity : 0 < u^100)
    (weight_nonneg j) (weight_small hj) (reach j)
  have p := prime_scaled hk pos ((start_lower k j).trans big)
    (width_small small) (column_bound s cap)
  have q := divisor_scaled hj k N S.card
  change (u:ℝ)*divisorTerm k N S.card (reach j) (weight j) ≤ _ at q
  change u*T.card ≤ u*low S (reach j) + _
  have f : (u:ℝ)*T.card ≤ u*(low S (reach j):ℝ) +
      (462+8*(factor k:ℝ))*k^4*N*S.card := by
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) u),
      mul_le_mul_of_nonneg_right (add_le_add p q) (by positivity : 0 ≤ (k:ℝ)^3)]
  exact_mod_cast f

lemma within_band (hj : 0 < j) (hk : 1 ≤ k)
    (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt))
    (h : triples (S.image pt) T) (big : start k j ≤ N) (small : N < start k (j+1)) :
    2^j*T.card ≤ charges k*N*S.card := by
  by_cases a : 2^j*S.card ≤ N
  · have u := h.bound cap
    rw [card_image_of_injective _ pt_inj] at u
    calc
      _ ≤ 2^j * (extraction k*S.card^2) := Nat.mul_le_mul_left _ u
      _ = extraction k*(2^j*S.card)*S.card := by ring
      _ ≤ charges k*N*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (by unfold charges;omega) a)
  have l := scaled_low hk cap (too_many_marks hj big (lt_of_not_ge a) cap) (menu_bound hj)
  have c := column_bound s cap
  apply (high_scaled hj hk s cap h big small).trans
  unfold charges
  linarith only [l,Nat.mul_le_mul_right (k*S.card) c,Nat.zero_le (extraction k*N*S.card)]

/-- A bound for every selected family of ordered collinear triples of
distinct marks. The saving is exp(−c_k (log N)^(1/10)) relative to N|S|. -/
theorem grid_triples (hj : 0 < j) (hk : 1 ≤ k)
    (s : S ⊆ range N ×ˢ range N) (cap : Green69.AtMostOnLine k (S.image pt))
    (h : triples (S.image pt) T) (big : start k j ≤ N) :
    2^j*T.card ≤ charges k*N*S.card := by
  obtain ⟨m,le,e,f⟩ := choose_scale big
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)).trans
    (within_band (hj.trans_le le) hk s cap h e f)


end GreenLattice
end

/- # Counting the original ordered pairs with third points -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l : ℕ} {S : Finset Cell} {T : Finset Triple}
variable {A B : Finset P} {δ : ℝ}

lemma records (A : Finset P) :
    ∃ T, triples A T ∧ T.card=Green69.numPairsWithThird A := by
  have pick (p) (hp : p ∈ Roles.S A) :
      ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2] :=
    (mem_filter.mp hp).2.2
  choose! f hf e using pick
  let g (p : P × P) := (p.1,p.2,f p)
  have i : Function.Injective g := fun p q h => Prod.ext
    (congrArg (fun t : Triple => t.1) h) (congrArg (fun t : Triple => t.2.1) h)
  refine ⟨(Roles.S A).image g,?_,by rw [Roles.pairs_eq,card_image_of_injective _ i]⟩
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨h,ne,_⟩ := mem_filter.mp hp
  obtain ⟨x,y⟩ := mem_product.mp h
  obtain ⟨b,c,d⟩ := e p hp
  exact ⟨x,y,hf p hp,ne,b.symm,c.symm,d⟩

lemma grid_source (sub : A ⊆ grid N) :
    ∃ S ⊆ range N ×ˢ range N, S.image pt = A := by
  let S := (range N ×ˢ range N).filter fun z => pt z ∈ A
  refine ⟨S,filter_subset ..,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ha).2
  intro h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub h)
  exact mem_image_of_mem pt (mem_filter.mpr ⟨ha,h⟩)

theorem grid_pairs (hj : 0 < j) (hk : 1 ≤ k)
    (sub : A ⊆ grid N) (cap : Green69.AtMostOnLine k A) (big : start k j ≤ N) :
    2^j*Green69.numPairsWithThird A ≤ charges k*N*A.card := by
  obtain ⟨S,s,rfl⟩ := grid_source sub
  obtain ⟨T,h,e⟩ := records (S.image pt)
  rw [← e,card_image_of_injective _ pt_inj]
  exact grid_triples hj hk s cap h big

lemma grid_card (sub : A ⊆ grid N) (cap : Green69.AtMostOnLine k A) :
    A.card ≤ N*k := by
  obtain ⟨S,s,rfl⟩ := grid_source sub
  rw [card_image_of_injective _ pt_inj]
  exact column_bound s cap

end GreenLattice
end

/- # Height obstruction and Green’s conclusion for grids of linear side -/

noncomputable section
open scoped Classical
open Finset

namespace GreenLattice

open Real
open GreenBlocks GreenGrid OrchardRoots
open OrchardRoots.Motion OrchardRoots.Web GreenRecords
open GreenSmooth GreenPeriods
variable {d u k n N j Q W l : ℕ} {S : Finset Cell} {T : Finset Triple}
variable {A B : Finset P} {δ : ℝ}

lemma height_lower (hj : 0 < j) (hk : 1 ≤ k)
    (sub : A ⊆ grid N) (cap : Green69.AtMostOnLine k A) (big : start k j ≤ N)
    {D : ℕ} (many : A.card^2 ≤ D*Green69.numPairsWithThird A) :
    2^j*A.card ≤ D*charges k*N := by
  by_cases ne : A.Nonempty
  · have g := grid_pairs hj hk sub cap big
    apply Nat.le_of_mul_le_mul_right _ ne.card_pos
    linarith only [Nat.mul_le_mul_left (2^j) many,Nat.mul_le_mul_left D g]
  simp [not_nonempty_iff_eq_empty.mp ne]

/-- At fixed positive density, a grid realization must have
superlinear side length. -/
theorem density_obstruction (k L : ℕ) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ {A : Finset P} {N : ℕ}, A ⊆ grid N → Green69.AtMostOnLine k A →
      N ≤ L*A.card → δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A → A.card ≤ M := by
  obtain ⟨D,mass⟩ := density_integer hd
  let j := D*charges (k+1)*L+1
  have pos : 0 < j := Nat.succ_pos _
  have lt : D*charges (k+1)*L < 2^j :=
    (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self (n:=j))
  refine ⟨start (k+1) j*k,?_⟩
  intro A N s cap small many
  by_cases big : start (k+1) j ≤ N
  · have cp : Green69.AtMostOnLine (k+1) A :=
      fun B sub h => (cap B sub h).trans (Nat.le_succ _)
    have h := (height_lower pos (Nat.succ_pos _) s cp big (mass _ _ many)).trans
      (Nat.mul_le_mul_left _ small)
    rw [← mul_assoc] at h
    by_cases ne : A.Nonempty
    · exact (lt.not_ge (Nat.le_of_mul_le_mul_right h ne.card_pos)).elim
    simp [not_nonempty_iff_eq_empty.mp ne]
  exact (grid_card s cap).trans (Nat.mul_le_mul_right _ (le_of_not_ge big))

theorem green_69_of_grid (k L : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset P, Green69.AtMostOnLine k A →
      (∃ N ≤ L*A.card, A ⊆ grid N) → δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A →
      ∃ U ⊆ A, c*A.card ≤ U.card ∧ Green69.OnCubic U := by
  obtain ⟨M,h⟩ := density_obstruction k L hd
  refine ⟨((M:ℝ)+1)⁻¹,by positivity,?_⟩
  rintro A cap ⟨N,small,s⟩ many
  have t : (A.card:ℝ) ≤ M := by exact_mod_cast h s cap small many
  apply small_capture
  rw [inv_mul_le_iff₀ (by positivity : 0 < (M:ℝ)+1),mul_one]
  linarith only [t]


end GreenLattice
end
