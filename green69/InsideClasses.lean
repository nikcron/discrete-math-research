import PrimeDescent

/-! # A uniform sampling bound within arithmetic classes

The determinant bound holds for pairs with a selected prime label
even when membership in the relation requires extra divisibility.
For a grid of side N or projective points of height H, put M=N or H².
On subsets with cardinality at least 4kM/U^1026 select just one
label per pair in classes of size at most n/v^200. Use degree
parameter v^20 and grid cells of side U^1500 to overcome both
the size of the determinant and singular samples.

Theorems grid_medium and ray_medium apply PrimeDescent to count
all distinct pairs having a large divisor with all prime factors
in the chosen intervals, including repeated prime factors.
-/

/- # Uniform control of the singular sample contribution -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}
variable {k N m e a₀ t R : ℕ}
open GreenGrid (polyCost bitCost loss)

lemma exp_bound {a b : ℕ} (u : 1 ≤ U) (le : v ≤ U)
    (big : U^5000 ≤ N) (ind : a+b ≤ 5000) : U^a*v^b ≤ N :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans (by
    rw [← pow_add];exact (Nat.pow_le_pow_right u ind).trans big)

lemma rows_rough (hk : 1 ≤ k) (u : 1 ≤ U) (le : v ≤ U) (big : U^5000 ≤ N) :
    U^1120*polyCost k N (U^1500) (2*v^20) ≤ 164*k*N := by
  have n : N ≤ k*N := Nat.le_mul_of_pos_left N hk
  have f : U^1120*v^20*k ≤ k*N := by
    rw [mul_comm];exact Nat.mul_le_mul_left _ (exp_bound u le big (by decide))
  have g : U^1120*v^40 ≤ U^1500 := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right u (by decide)
  have a : U^1120*v^40*(N/U^1500) ≤ N :=
    (Nat.mul_le_mul_right _ g).trans (Nat.mul_div_le ..)
  have b := exp_bound u le big (show 1120+40 ≤ 5000 by decide)
  have c := exp_bound u le big (show 1120+60 ≤ 5000 by decide)
  have d := exp_bound u le big (show 4120+60 ≤ 5000 by decide)
  unfold polyCost GreenGrid.arcCost GreenGrid.exitCost
  linarith only [a,b,c,d,f,n]

lemma rows_price (hk : 1 ≤ k) (up : 2 ≤ U) (le : v ≤ U) (big : U^5000 ≤ N) :
    U^1100*polyCost k N (U^1500) (2*v^20) ≤ k*N := by
  have u : 1 ≤ U := by omega
  have t : 164 ≤ U^20 := (show 164 ≤ 2^20 by decide).trans (Nat.pow_le_pow_left up _)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 164)
  calc
    _ ≤ U^20*(U^1100*polyCost k N (U^1500) (2*v^20)) := Nat.mul_le_mul_right _ t
    _ = U^1120*polyCost k N (U^1500) (2*v^20) := by ring
    _ ≤ _ := (rows_rough hk u le big).trans (le_of_eq (by ring))

lemma singular_cost (hk : 1 ≤ k) (up : 2 ≤ U) (le : v ≤ U) (big : U^5000 ≤ N)
    (many : 4*k*(e*N) ≤ U^1026*n) :
    v^20*((v^20)^2*(e*polyCost k N (U^1500) (2*v^20))) ≤ n := by
  have u : 1 ≤ U := by omega
  have f : U^1026*v^60 ≤ U^1100 := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right u (by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < U^1026 by positivity)
  have q := (Nat.mul_le_mul_right (polyCost k N (U^1500) (2*v^20)) f).trans
    (rows_price hk up le big)
  linarith only [Nat.mul_le_mul_left e q,many,Nat.zero_le (k*e*N)]

lemma repeat_cost (vp : 1 ≤ v) (n : ℕ) :
    v^20*(((v^20)^2)^4*(n/v^200)) ≤ n := by
  have a : v^180 ≤ v^200 := Nat.pow_le_pow_right vp (by decide)
  exact (le_of_eq (by ring : v^20*(((v^20)^2)^4*(n/v^200))=v^180*(n/v^200))).trans
    ((Nat.mul_le_mul_right _ a).trans (Nat.mul_div_le ..))

lemma both_cost (hk : 1 ≤ k) (vp : 2 ≤ v) (le : v ≤ U) (big : U^5000 ≤ N)
    (many : 4*k*(e*N) ≤ U^1026*n) :
    v^20*loss ((v^20)^2) (n/v^200) (e*polyCost k N (U^1500) (2*v^20)) ≤ 2*n := by
  unfold loss
  rw [mul_add,two_mul n]
  exact Nat.add_le_add (singular_cost hk (vp.trans le) le big many)
    (repeat_cost (v:=v) (by omega) n)

end GreenContent
end

/- # Balancing determinant size, repeated labels and singular samples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}
variable {k N m e a₀ t R : ℕ}
open GreenGrid (polyCost bitCost loss)

lemma bit_charge (vp : 1 ≤ v) (bit : Nat.clog 2 (N+1) ≤ v) :
    v^19 * bitCost N (v^20) ≤ 4*(v^20)^2 := by
  have b := (GreenLattice.bit_bound N (v^20)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ bit) _)
  have f := Nat.pow_le_pow_right vp (show 39 ≤ 40 by decide)
  apply (Nat.mul_le_mul_left _ b).trans
  linarith only [f]

lemma sampling_scale {a z : ℕ} (vp : 4 ≤ v) (mp : 0 < m)
    (sample : m*a ≤ 2*z*m*n + 2*(R*2)*n^2)
    (both : v^20*z ≤ 2*n) (size : v^19*R ≤ 4*m) : v^16*a ≤ n^2 := by
  have q : v^19*z ≤ 2*n := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega : 0<v) (by decide : 19 ≤ 20))).trans both
  have s : 20 ≤ v^3 := (by decide : 20 ≤ 4^3).trans (Nat.pow_le_pow_left vp _)
  have u : v^19*(m*a) ≤ v^3*(m*n^2) := by
    apply (Nat.mul_le_mul_left _ sample).trans
    linarith only [Nat.mul_le_mul_right (m*n) q,Nat.mul_le_mul_right (n^2) size,
      Nat.mul_le_mul_right (m*n^2) s]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by positivity : 0<v^3) mp)
  exact (le_of_eq (by ring : v^3*m*(v^16*a)=v^19*(m*a))).trans (u.trans (le_of_eq (by ring)))

lemma sample_bound (hk : 1 ≤ k) (vp : 4 ≤ v) (le : v ≤ U)
    (big : U^5000 ≤ N) (bit : Nat.clog 2 (N+1) ≤ v)
    (many : 4*k*(e*N) ≤ U^1026*n)
    (sample : (v^20)^2*t ≤
      2*loss ((v^20)^2) (n/v^200) (e*polyCost k N (U^1500) (2*v^20))*(v^20)^2*n +
        2*(bitCost N (v^20)*2)*n^2) : v^16*t ≤ n^2 :=
  sampling_scale vp (by positivity) sample
    (both_cost hk (by omega : 2 ≤ v) le big many) (bit_charge (by omega) bit)

lemma four (h : 2^1024 ≤ L) (q : L ≤ v) : 4 ≤ v :=
  (show 4 ≤ 2^2 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 1024)).trans (h.trans q))

lemma nonempty_of_many {e : ℕ} (ep : 0 < e) (hk : 1 ≤ k) (up : 2 ≤ U)
    (big : U^5000 ≤ N) (many : 4*k*(e*N) ≤ U^1026*S.card) : S.Nonempty := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) big
  exact card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) many))

lemma index_size (vp : 4 ≤ v) : 2 ≤ Fintype.card (GreenGrid.Index (v^20)) := by
  simp only [GreenGrid.Index,Fintype.card_prod,Fintype.card_fin,← sq]
  exact (show 2 ≤ v by omega).trans
    ((Nat.le_self_pow (by decide : 20 ≠ 0) v).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

end GreenContent
end

/- # Divisibility and counting for both arithmetic charts -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}
variable {k N m e a₀ t R : ℕ}
open GreenGrid (polyCost bitCost loss)

lemma prime_count (small : 0 < n) (lt : n < M) (h : Nat.clog 2 (M+1) ≤ L) :
    n.primeFactors.card ≤ L := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (GreenGrid.factor_bound n small).trans
    ((lt.le.trans (Nat.le_succ M)).trans ((Nat.le_pow_clog (by decide : 1<2) (M+1)).trans
      (Nat.pow_le_pow_right (by decide) h)))

lemma populate (s : T ⊆ S) (same : together g d T) (sz : 2 ≤ T.card)
    (lt : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < g x y ∧ g x y < M)
    (bound : ∀ y : ↥S, (univ.filter fun x : ↥S => d ∣ g x.val y.val).card ≤ 2*(M/d+1)*k) :
    d*T.card ≤ 4*k*M := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp sz
  obtain ⟨pos,m⟩ := lt _ (s hx) _ (s hy) ne
  have b := (Nat.le_of_dvd pos (same x hx y hy)).trans m.le
  have t : T.card ≤ 2*(M/d+1)*k := by
    apply le_trans _ (bound ⟨y,s hy⟩)
    apply le_trans _ (card_image_le (f:=Subtype.val))
    exact card_le_card (fun z hz => mem_image.mpr
      ⟨⟨z,s hz⟩,mem_filter.mpr ⟨mem_univ _,same z hz y hy⟩,rfl⟩)
  apply (Nat.mul_le_mul_left d t).trans
  linarith only [Nat.mul_le_mul_left k (Nat.mul_div_le M d),Nat.mul_le_mul_left k b]

lemma make_space (h : Nat.clog 2 (M+1) ≤ L)
    (diag : ∀ x ∈ S, g x x=0)
    (lt : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < g x y ∧ g x y < M)
    (joint : ∀ d : ℕ, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d ∣ g x z → d ∣ g y z → d ∣ g x y)
    (bound : ∀ d : ℕ, 0 < d → ∀ y : ↥S,
      (univ.filter fun x : ↥S => d ∣ g x.val y.val).card ≤ 2*(M/d+1)*k) :
    Space S g L (4*k*M) where
  diag := diag
  nz x hx y hy ne := (lt _ hx _ hy ne).1.ne'
  count x hx y hy ne := prime_count (lt _ hx _ hy ne).1 (lt _ hx _ hy ne).2 h
  joint := joint
  cap d dp T s sz same := populate s same sz lt (bound d dp)

lemma grid_space {A : Finset GreenGrid.Cell} (s : A ⊆ range N ×ˢ range N)
    (cap : OrchardRoots.Capped (A.image GreenGrid.pt) k) (h : Nat.clog 2 (N+1) ≤ L) :
    Space A GreenSmooth.content L (4*k*N) := by
  apply make_space h
  · intro x _
    simp [GreenSmooth.content,GreenSmooth.distance]
  · exact fun _ hx _ hy ne => ⟨Nat.pos_of_ne_zero (GreenSmooth.content_nonzero ne),
      GreenSmooth.content_lt (s hx) (s hy) ne⟩
  · intro d x _ y _ z _ p q
    obtain ⟨a,b⟩ := GreenSmooth.dvd_content.mp p
    obtain ⟨a',b'⟩ := GreenSmooth.dvd_content.mp q
    exact GreenSmooth.dvd_content.mpr ⟨a.trans a'.symm,b.trans b'.symm⟩
  intro d _ y
  have z := GreenGrid.residue_size (p:=d) s cap y
  apply le_trans _ (Nat.mul_le_mul_left 2 z |>.trans (le_of_eq
    (mul_assoc 2 (N/d+1) k).symm))
  rw [two_mul]
  apply le_trans _ (Nat.le_add_right ..)
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,GreenSmooth.dvd_content.mp (mem_filter.mp hx).2⟩

lemma ray_space {A : Finset GreenHeight.Ray} (a : GreenHeight.Chart A H k)
    (h : Nat.clog 2 (H^2+1) ≤ L) :
    Space A GreenHeight.content L (4*k*H^2) := by
  apply make_space h
  · intro x _
    simp [GreenHeight.content,GreenHeight.wedge,mul_comm]
  · exact fun _ hx _ hy ne => ⟨Nat.pos_of_ne_zero (a.content_ne hx hy ne),a.limit hx hy ne⟩
  · intro d x _ y _ z hz p q
    exact GreenHeight.dvd_content.mpr (GreenHeight.related (a.prim z hz)
      (GreenHeight.dvd_content.mp p) (GreenHeight.dvd_content.mp q))
  intro d dp y
  apply le_trans _ (a.near dp y)
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,GreenHeight.dvd_content.mp (mem_filter.mp hx).2⟩

end GreenContent
end

/- # Sampling on every sufficiently large subset in two charts -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}
variable {k N m e a₀ t R : ℕ}
open GreenGrid (polyCost bitCost loss)

lemma chart_sub {A C : Finset GreenHeight.Ray} (s : GreenHeight.Chart A H k) (t : C ⊆ A) :
    GreenHeight.Chart C H k where
  xlt x h := s.xlt x (t h)
  ylt x h := s.ylt x (t h)
  zlt x h := s.zlt x (t h)
  pos x h := s.pos x (t h)
  prim x h := s.prim x (t h)
  inj := s.inj.mono (Finset.coe_subset.mpr t)
  cap V q := s.cap V (q.trans (image_mono _ t))

lemma grid_local {A : Finset GreenGrid.Cell} (s : A ⊆ range N ×ˢ range N)
    (cap : OrchardRoots.Capped (A.image GreenGrid.pt) k) (hk : 1 ≤ k)
    (big : (2^j)^5000 ≤ N) (lg : Nat.clog 2 (N+1) ≤ L) (low : 2^1024 ≤ L) :
    Local A GreenSmooth.content L (4*k*N) j := by
  intro T q many v lv vu key meet good rule nb
  have vp := four low lv
  have up : 2 ≤ 2^j := le_trans (by decide : 2 ≤ 4) (vp.trans vu)
  have f : 4*k*(1*N) ≤ (2^j)^1026*T.card := by rwa [one_mul]
  have _ : Nonempty ↥T := (nonempty_of_many (by decide : 0<1) hk up big f).to_subtype
  have c : OrchardRoots.Capped (T.image GreenGrid.pt) k :=
    fun V m => cap V (m.trans (image_mono _ q))
  have ok : GreenGrid.tags T 0 key := by
    intro x y nz
    obtain ⟨p,m⟩ := good x y nz
    exact ⟨p,p.pos,GreenSmooth.dvd_content.mp m⟩
  have sub := q.trans s
  have size := index_size vp
  have cost := GreenGrid.sampling size rule nb
    (GreenGrid.singular_bound (GreenGrid.row_thin sub c
      (by positivity : 0 < (2^j)^1500) (v^20)))
    (fun z hz => GreenGrid.colors_bound ok sub hz)
  have e : Fintype.card (GreenGrid.Index (v^20)) = (v^20)^2 := by simp [GreenGrid.Index,sq]
  rw [e,Fintype.card_coe] at cost
  apply sample_bound hk vp vu big (lg.trans lv) f
  rw [one_mul]
  exact cost

lemma ray_local {A : Finset GreenHeight.Ray} (s : GreenHeight.Chart A H k) (hk : 1 ≤ k)
    (big : (2^j)^5000 ≤ H) (lg : Nat.clog 2 (H^2+1) ≤ L) (low : 2^1024 ≤ L) :
    Local A GreenHeight.content L (4*k*H^2) j := by
  intro T q many v lv vu key meet good rule nb
  have vp := four low lv
  have up : 2 ≤ 2^j := le_trans (by decide : 2 ≤ 4) (vp.trans vu)
  have f : 4*k*(H*H) ≤ (2^j)^1026*T.card := by rwa [← sq]
  have hp : 0 < H := lt_of_lt_of_le (by positivity) big
  have _ : Nonempty ↥T := (nonempty_of_many hp hk up big f).to_subtype
  have ok : GreenHeight.tagged T 0 key := by
    intro x y nz
    obtain ⟨p,m⟩ := good x y nz
    exact ⟨p,p.pos,GreenHeight.dvd_content.mp m⟩
  have c := chart_sub s q
  have size := index_size vp
  have cost := GreenGrid.sampling size rule nb
    (GreenGrid.singular_bound (c.thin (by positivity : 0 < (2^j)^1500) (v^20)))
    (fun z hz => GreenHeight.colors_le c ok hz)
  have e : Fintype.card (GreenGrid.Index (v^20)) = (v^20)^2 := by simp [GreenGrid.Index,sq]
  rw [e,Fintype.card_coe] at cost
  have h : Nat.clog 2 (H+1) ≤ v := (Nat.clog_mono_right _
    (Nat.add_le_add_right (Nat.le_self_pow (by decide : 2 ≠ 0) H) 1)).trans (lg.trans lv)
  exact sample_bound hk vp vu big h f cost

theorem grid_medium {A : Finset GreenGrid.Cell} (s : A ⊆ range N ×ˢ range N)
    (cap : OrchardRoots.Capped (A.image GreenGrid.pt) k) (hk : 1 ≤ k)
    (big : (2^j)^5000 ≤ N) (lg : Nat.clog 2 (N+1) ≤ L) (low : 2^1024 ≤ L) :
    2^j*(rich A GreenSmooth.content L j 1 j).card ≤ 4*k*N*A.card := by
  apply (grid_space s cap lg).middle_bound (grid_local s cap hk big lg low) low
  have bound : (univ : Finset ↥A).card ≤ (range N).card*k := by
    apply GreenBlocks.part_le (f:=fun a : ↥A => a.val.1)
    · exact fun a _ => (mem_product.mp (s a.property)).1
    intro i _
    apply GreenGrid.column_size cap
    exact fun _ u _ w => (mem_filter.mp u).2.trans (mem_filter.mp w).2.symm
  simp only [card_univ,Fintype.card_coe,card_range] at bound
  linarith only [bound,Nat.zero_le A.card]

theorem ray_medium {A : Finset GreenHeight.Ray} (s : GreenHeight.Chart A H k)
    (hk : 1 ≤ k) (big : (2^j)^5000 ≤ H)
    (lg : Nat.clog 2 (H^2+1) ≤ L) (low : 2^1024 ≤ L) :
    2^j*(rich A GreenHeight.content L j 1 j).card ≤ 4*k*H^2*A.card := by
  apply (ray_space s lg).middle_bound (ray_local s hk big lg low) low
  linarith only [s.card,Nat.zero_le A.card]

end GreenContent
end
