import SlopeIntervals

/-! # Two points distinguish the tested lines from all pivot secants

Suppose one pair of anchor points is strictly separated by every
carrier line of the dense chosen collinear triples but by none of
the lines joining two distinct pivots, with no ties. The reverse
pattern also suffices. Then a single irreducible cubic of degree
three contains all three marks of a positive fraction of the chosen
records. See GreenOrders.splitAt and anchor_capture.

Orders can be transferred from auxiliary coordinates using
drawing_capture. The proof sends the anchor directions into the
previous interval test. Only active ray sizes in this other drawing
matter. The final cubic is always in the original coordinates.
-/

/- # Transferring a slope condition from an auxiliary drawing -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {Y : ℕ → P}
    {lo hi r s : ℝ} {M : P → P}

/-- A second set of coordinates need only represent the chosen
incidences in the band, with bounded multiplicity on the active rays. -/
structure Drawing (E B : Finset P) (T : Finset Triple) (J : ℕ)
    (M : P → P) (lo hi : ℝ) : Prop where
  ordered : lo ≤ hi
  secants : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ t ∈ Set.Icc lo hi, ht (M p) t ≠ ht (M q) t
  few : ∀ p ∈ B, ∀ u ∈ Set.Icc lo hi,
    (E.filter fun x => ht (M x) u=ht (M p) u).card ≤ J
  showEach : ∀ t ∈ T, t.1 ∈ E ∧ t.2.1 ∈ B ∧ t.2.2 ∈ E ∧ M t.1 ≠ M t.2.1 ∧
    M t.2.2 ≠ M t.2.1 ∧ through lo hi (M t.1,M t.2.1,M t.2.2)

lemma Drawing.inj (h : Drawing E B T J M lo hi) : Set.InjOn M (↑B : Set P) := by
  intro p a q b l
  by_contra e
  exact h.secants p a q b e lo ⟨le_rfl,h.ordered⟩ (by rw [l])

lemma Drawing.band (h : Drawing E B T J M lo hi) : band (B.image M) lo hi := by
  intro p a q b d
  obtain ⟨p,u,rfl⟩ := mem_image.mp a
  obtain ⟨q,v,rfl⟩ := mem_image.mp b
  exact h.secants p u q v (fun z => d (congrArg M z))

lemma Drawing.card (h : Drawing E B T J M lo hi) (sy : (range l).image Y=B.image M) (i : ℕ)
    (c : ℝ) : ((part E (fun x => pos Y i (M x)) c).filter
    (fun x => onLane Y l lo hi i (M x))).card ≤ J := by
  let V := (part E (fun x => pos Y i (M x)) c).filter
    (fun x => onLane Y l lo hi i (M x))
  by_cases ne : V.Nonempty
  · obtain ⟨x,g⟩ := ne
    obtain ⟨a,b⟩ := mem_filter.mp g
    have e : Y i ∈ B.image M := sy ▸ mem_image_of_mem Y (mem_range.mpr b.1)
    obtain ⟨p,r,z⟩ := mem_image.mp e
    have d : pos Y i (M x)=c := (mem_filter.mp a).2
    apply le_trans _ (h.few p r c (d ▸ b.2.2))
    apply card_le_card
    intro w t
    obtain ⟨q,u⟩ := mem_filter.mp t
    obtain ⟨v,m⟩ := mem_filter.mp q
    refine mem_filter.mpr ⟨v,?_⟩
    change pos Y i (M w)=c at m
    rw [← m,z]
    exact lane_meet u
  change V.card ≤ J
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

lemma Drawing.display (h : Drawing E B T J M lo hi) (e : E.card ≤ n) (b : B.card ≤ n)
    (u : lanes Y (B.image M).card lo hi) (s : (range (B.image M).card).image Y=B.image M) :
    Partial E B T n J (fun p => visit Y (B.image M).card (M p))
      (fun i x => pos Y i (M x)) (fun i x => onLane Y (B.image M).card lo hi i (M x)) lo := by
  have onset (p : P) (hp : p ∈ B) : M p ∈ (range (B.image M).card).image Y := by
    rw [s]
    exact mem_image_of_mem M hp
  refine ⟨e,?_,?_,fun _ _ g => g.2.2.1,h.card s,fun x _ => u.contiguous (M x),
    fun x _ z _ => u.ordered (M x) (M z),?_⟩
  · intro p a q t h'
    exact h.inj a t (visit_inj _ _ (onset p a) (onset q t) h')
  · exact fun p t => (visit_spec (onset p t)).1.trans_le (card_image_le.trans b)
  intro w t
  obtain ⟨x,p,z,g,f,v,r,j,q⟩ := h.showEach _ t
  obtain ⟨i,y⟩ := visit_spec (onset _ p)
  change ht (M w.1) v=ht (M w.2.1) v at j
  change ht (M w.2.2) v=ht (M w.2.1) v at q
  rw [← y] at j q g f
  have a := no_parallel g j
  have b := no_parallel f q
  have c := pos_unique a _ j
  have d := pos_unique b _ q
  exact ⟨x,p,z,⟨i,a,c.symm ▸ r⟩,⟨i,b,d.symm ▸ r⟩,c.trans d.symm⟩

theorem drawing_capture (k C J : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A B E : Finset P} {T : Finset Triple} {lo hi : ℝ} {M : P → P},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      E.card ≤ A.card → B.card ≤ A.card → Drawing E B T J M lo hi → richCopy T A.card K := by
  obtain ⟨K,N,z,u⟩ := partial_capture k C J kp cp
  refine ⟨K,N,z,?_⟩
  intro A B E T lo hi M big cap t den e b d
  obtain ⟨Y,y,s⟩ := d.band.sort d.ordered
  have f : (range (B.image M).card).image Y=B.image M :=
    (eq_of_subset_of_card_le s (card_image_le.trans_eq (card_range _))).symm
  exact u big cap t den (d.display e b y f)

end GreenOrders
end

/- # Projective coordinates on the two pencils of an anchor pair -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {Y : ℕ → P}
    {lo hi r s : ℝ} {M : P → P}

/-- Use the two anchors as the ends of the interval of observation.
The sign s chooses which of the two arcs is used. -/
def crossView (a b c : P) (s : ℝ) (p : P) : P :=
  let u := orient a c p/orient a b p
  let v := orient b c p/orient a b p
  (u-s*v,u)

def beam (a b p : P) (s r : ℝ) : P := (1-r) • (a-p)+(r*s) • (b-p)

lemma beam_eq (a b p x : P) (s r : ℝ) :
    wedge (beam a b p s r) (x-p)=(1-r)*orient x p a+(r*s)*orient x p b := by
  simp only [beam,wedge,orient,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma beam_ne (t : orient a b p ≠ 0) (d : s≠0) (r : ℝ) : beam a b p s r ≠ 0 := by
  intro e
  have v := beam_eq a b p a s r
  have g : orient a p b = -orient a b p := by
    simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [e,g] at v
  have f : orient a p a=0 := by simp [orient,wedge]
  have z : wedge (0:P) (a-p)=0 := by simp [wedge]
  rw [f,z,mul_zero,zero_add] at v
  have h : r=0 := (mul_eq_zero.mp ((mul_eq_zero.mp v.symm).resolve_right (neg_ne_zero.mpr t))).resolve_right d
  rw [h] at e
  have y : a=p := sub_eq_zero.mp (by simpa [beam] using e)
  exact t (by simp [y,orient,wedge])

lemma cross_diff (u : orient a b x ≠ 0) (t : orient a b p ≠ 0) (c : P) (s r : ℝ) :
    ht (crossView a b c s x) r - ht (crossView a b c s p) r =
      -orient a b c*wedge (beam a b p s r) (x-p)/(orient a b x * orient a b p) := by
  rw [beam_eq]
  have h : orient a c x*orient a b p - orient a c p*orient a b x =
      -orient a b c*orient x p a := by
    simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub]
    ring
  have g : orient b c x*orient a b p - orient b c p*orient a b x =
      -orient a b c*orient x p b := by
    simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub]
    ring
  simp only [ht,crossView]
  field_simp
  linear_combination (1-r)*h+(r*s)*g

lemma cross_iff (u : orient a b x ≠ 0) (t : orient a b p ≠ 0) (v : orient a b c ≠ 0) (s r : ℝ) :
    ht (crossView a b c s x) r = ht (crossView a b c s p) r ↔
      wedge (beam a b p s r) (x-p)=0 := by
  rw [← sub_eq_zero,cross_diff u t]
  simp [u,t,v]

lemma cross_zero (u : orient a b x ≠ 0) (t : orient a b p ≠ 0) (v : orient a b c ≠ 0)
    (s : ℝ) (h : orient x p a ≠ 0) : crossView a b c s x ≠ crossView a b c s p := by
  intro e
  have q := (cross_iff u t v s 0).mp (congrArg (fun z => ht z 0) e)
  rw [beam_eq] at q
  exact h (by simpa using q)

lemma cross_few (cap : Green69.AtMostOnLine k A) (e : E ⊆ A)
    (u : ∀ x ∈ E, orient a b x ≠ 0) (t : orient a b p ≠ 0) (v : orient a b c ≠ 0)
    (d : s≠0) (r : ℝ) :
    (E.filter fun x => ht (crossView a b c s x) r=ht (crossView a b c s p) r).card ≤ k := by
  apply le_trans _ (parallel_small (capped_of_green cap) p (beam_ne t d r))
  apply card_le_card
  intro x h
  obtain ⟨q,y⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨e q,(cross_iff (u x q) t v s r).mp y⟩

end GreenOrders
end

/- # Testing the two projective intervals by a signed product -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {Y : ℕ → P}
    {lo hi r s : ℝ} {M : P → P}

def test (a b : P) (s : ℝ) (x y : P) := orient x y a * (s*orient x y b)

lemma same_arc (h : 0<test a b s x p) (e : r ∈ Set.Icc (0:ℝ) 1) :
    wedge (beam a b p s r) (x-p) ≠ 0 := by
  rw [beam_eq,mul_assoc]
  have z : 0<orient x p a*orient x p a :=
    mul_self_pos.mpr (left_ne_zero_of_mul (show orient x p a*(s*orient x p b)≠0 from h.ne'))
  exact right_ne_zero_of_mul (mix_pos z h e).ne'

lemma other_arc (h : test a b s x p < 0) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, wedge (beam a b p s r) (x-p)=0 := by
  let f (t : ℝ) := (1-t)*orient x p a + t*(s*orient x p b)
  have g : Continuous f := by unfold f;fun_prop
  unfold test at h
  have b : (0:ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rcases mul_nonpos_iff.mp h.le with a|a
    · exact Set.mem_uIcc.mpr (Or.inr (by simpa [f] using a.symm))
    exact Set.mem_uIcc.mpr (Or.inl (by simpa [f] using a))
  obtain ⟨r,l,p⟩ := intermediate_value_uIcc (g.continuousOn : ContinuousOn f (Set.uIcc 0 1)) b
  refine ⟨r,by simpa using l,?_⟩
  rw [beam_eq,mul_assoc]
  exact p

lemma same_line (t : z ∈ line[ℝ,x,p]) (l : p≠z) :
    ∃ q : ℝ, q ≠ 0 ∧ z-p=q • (x-p) := by
  obtain ⟨q,rfl⟩ := of_line t
  refine ⟨q,?_,by simp [GreenBlocks.ray]⟩
  intro g
  exact l (by simp [GreenBlocks.ray,g])

lemma cross_record (u : orient a b x ≠ 0) (t : orient a b p ≠ 0) (w : orient a b z ≠ 0)
    (v : orient a b c ≠ 0) (h : test a b s x p < 0)
    (l : z ∈ line[ℝ,x,p]) (e : p≠z) :
    let M := crossView a b c s
    M x ≠ M p ∧ M z ≠ M p ∧ through 0 1 (M x,M p,M z) := by
  obtain ⟨r,rr,g⟩ := other_arc h
  obtain ⟨q,qp,d⟩ := same_line l e
  have f : orient x p a≠0 := left_ne_zero_of_mul
    (show orient x p a*(s*orient x p b)≠0 from h.ne)
  have y : orient z p a≠0 := by
    have eq (m : P) : orient m p a=wedge (a-p) (m-p) := by
      simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub];ring
    rw [eq,d,wedge_smul',← eq]
    exact mul_ne_zero qp f
  refine ⟨cross_zero u t v s f,cross_zero w t v s y,r,rr,(cross_iff u t v s r).mpr g,
    (cross_iff w t v s r).mpr ?_⟩
  rw [d,wedge_smul',g,mul_zero]

lemma third_anchor (l : a≠b) : ∃ c : P, orient a b c ≠ 0 := by
  let c := a+quarter (b-a)
  have f : orient a b c = -power (b-a) := by
    simp only [c,orient,wedge,quarter,power,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    ring
  exact ⟨c,f.trans_ne (neg_ne_zero.mpr (power_pos (sub_ne_zero.mpr l.symm)).ne')⟩

end GreenOrders
end

/- # Separating carrier lines from pivot secants with two points -/

noncomputable section
open scoped Classical
open Finset

namespace GreenOrders

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar)
open GreenBlocks GreenFreeze GreenRect GreenChanges GreenRecords
variable {A B W E : Finset P} {k C H J K D m n d i j l : ℕ} {L : Latin}
    {T U : Finset Triple} {x y z p q a b c : P} {t : Triple} {Y : ℕ → P}
    {lo hi r s : ℝ} {M : P → P}

def punctured (A : Finset P) (a b : P) := A.filter fun x => orient a b x ≠ 0

def edgeSet (A : Finset P) (a b : P) := A.filter fun x => orient a b x=0

lemma edge_size (cap : Green69.AtMostOnLine k A) (d : a≠b) :
    (edgeSet A a b).card ≤ k := by
  apply le_trans _ (parallel_small (capped_of_green cap) a (sub_ne_zero.mpr d.symm))
  apply card_le_card
  intro x t
  obtain ⟨p,h⟩ := mem_filter.mp t
  refine mem_filter.mpr ⟨p,?_⟩
  simp only [orient,wedge,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linear_combination h

lemma meeting_bound (o : Planar A k L) (S : Finset P) :
    (incident L.T S).card ≤ 3*A.card*S.card := by
  have b {M : Latin} (p : Planar A k M) : (palette M.T S).card ≤ A.card*S.card :=
    GreenRect.size_le p (filter_subset ..) (fun _ q => (mem_filter.mp q).2)
  exact ((covered L.T S).trans (Nat.add_le_add (Nat.add_le_add (b o) (b (next_planar o)))
    (b (next_planar (next_planar o))))).trans_eq (by ring)

lemma remains (o : Planar A k L) (d : a≠b) (l : 6*C*k ≤ A.card)
    (g : A.card^2 ≤ C*L.T.card) :
    A.card^2 ≤ 2*C*(L.T \ incident L.T (edgeSet A a b)).card := by
  let V := incident L.T (edgeSet A a b)
  have f : V.card ≤ 3*A.card*k := (meeting_bound o _).trans
    (Nat.mul_le_mul_left _ (edge_size o.cap d))
  have p := le_card_sdiff V L.T
  have z : L.T.card ≤ (L.T \ V).card+3*A.card*k := by omega
  change _ ≤ 2*C*(L.T \ V).card
  linarith only [g,Nat.mul_le_mul_left (2*C) z,Nat.mul_le_mul_right A.card l]

def splitAt (B : Finset P) (T : Finset Triple) (a b : P) (s : ℝ) :=
  a≠b ∧ s≠0 ∧ (∀ p ∈ B, ∀ q ∈ B, p≠q → 0<test a b s p q) ∧
  ∀ t ∈ T, t.2.1 ∈ B ∧ test a b s t.1 t.2.1 < 0

lemma splitAt.drawing (h : splitAt B T a b s) (o : Planar A k L)
    (u : L.T ⊆ T) (v : orient a b c ≠ 0) :
    Drawing (punctured A a b) (B ∩ punctured A a b)
      (L.T \ incident L.T (edgeSet A a b)) k (crossView a b c s) 0 1 := by
  have f {x} (q : x ∈ punctured A a b) : orient a b x ≠ 0 := (mem_filter.mp q).2
  refine ⟨zero_le_one,?_,?_,?_⟩
  · intro p a' q b' l t z
    obtain ⟨r,y⟩ := mem_inter.mp a'
    obtain ⟨w,j⟩ := mem_inter.mp b'
    exact mt (cross_iff (f y) (f j) v s t).mp (same_arc (h.2.2.1 _ r _ w l) z)
  · intro p e t _
    exact cross_few o.cap (filter_subset ..) (fun _ r => f r) (f (mem_inter.mp e).2) v h.2.1 t
  intro t r
  obtain ⟨m,n⟩ := mem_sdiff.mp r
  obtain ⟨x,y,z,_,_,l,w⟩ := triples.of_table o Subset.rfl t m
  have g : t.1 ∉ edgeSet A a b ∧ t.2.1 ∉ edgeSet A a b ∧ t.2.2 ∉ edgeSet A a b := by
    exact ⟨fun i => n (mem_filter.mpr ⟨m,Or.inl i⟩),
      fun i => n (mem_filter.mpr ⟨m,Or.inr (Or.inl i)⟩),
      fun i => n (mem_filter.mpr ⟨m,Or.inr (Or.inr i)⟩)⟩
  have aa : t.1 ∈ punctured A a b := mem_filter.mpr ⟨x,fun e => g.1 (mem_filter.mpr ⟨x,e⟩)⟩
  have bb : t.2.1 ∈ punctured A a b := mem_filter.mpr ⟨y,fun e => g.2.1 (mem_filter.mpr ⟨y,e⟩)⟩
  have cc : t.2.2 ∈ punctured A a b := mem_filter.mpr ⟨z,fun e => g.2.2 (mem_filter.mpr ⟨z,e⟩)⟩
  obtain ⟨p,t'⟩ := h.2.2.2 _ (u m)
  exact ⟨aa,mem_inter.mpr ⟨p,bb⟩,cc,cross_record (f aa) (f bb) (f cc) v t' w l⟩

theorem anchor_capture (k C : ℕ) (kp : 0<k) (cp : 0<C) :
    ∃ K N : ℕ, 0<K ∧ ∀ {A B : Finset P} {T : Finset Triple} {a b : P} {s : ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      splitAt B T a b s → richCopy T A.card K := by
  let D := C*extraction k
  have e : 0<D := Nat.mul_pos cp (extraction_pos kp)
  obtain ⟨K,N,z,u⟩ := drawing_capture k (2*D) k kp (by positivity)
  refine ⟨K,N+6*D*k,z,?_⟩
  intro A B T a b s big cap t den h
  obtain ⟨L,o,l,p⟩ := t.extract cap
  obtain ⟨c,v⟩ := third_anchor h.1
  have d : A.card^2 ≤ D*L.T.card := by
    unfold D
    rw [mul_assoc]
    exact den.trans (Nat.mul_le_mul_left _ p)
  have f : L.T \ incident L.T (edgeSet A a b) ⊆ T := sdiff_subset.trans l
  have w : (punctured A a b).card ≤ A.card := card_filter_le ..
  exact GreenLabels.rich_mono f le_rfl (u (by omega) cap (t.sub f)
    (remains o h.1 (by omega) d) w ((card_le_card inter_subset_right).trans w) (h.drawing o l v))

end GreenOrders
end
