import LocalPairs

/-! # Isolating complete records on irreducible plane cubics

Use after Layers, Returns, OnePivot, FourCycles and LocalPairs.
The sections on inverse Abel, diagrams and pinned endpoints adapt
CongressionalInsights' work on R5.H3. Comments give the exact sources.
The resultant argument in namespace BZ comes from a proved Erdos101
lemma via the LTS Wiki. The source and its line range are included.

Theorems selected_capture, selected_removal and controlled_decomposition
are unconditional. The statement decompositionCase is open. The final
theorem decomposition_equivalent proves the equivalence to Green 69.
-/

/- # A quadratic restricted to a line through two zeros -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open MvPolynomial

variable {A U : Finset P} {k d : ℕ} {F G : Curve} {x y b : P}

lemma along_double (b : P) (h : F.totalDegree ≤ d) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ ∀ z, value G z=value F (GreenBlocks.ray b z 2) := by
  refine by_degree (fun d F => ∃ G : Curve, G.totalDegree ≤ d ∧
    ∀ z, value G z=value F (GreenBlocks.ray b z 2)) ?_ ?_ ?_ h
  · intro a n
    exact ⟨C a,by simp,by simp [value]⟩
  · rintro f g n ⟨r,s,e⟩ ⟨u,v,k⟩
    refine ⟨r+u,(totalDegree_add ..).trans (max_le s v),?_⟩
    intro z
    unfold value at *
    rw [map_add,map_add,e,k]
  rintro f i n ⟨g,p,e⟩
  let h : Curve := C 2*X i-C (atPt b i)
  have lh : h.totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans ((totalDegree_mul ..).trans (by simp))
  refine ⟨g*h,(totalDegree_mul ..).trans (Nat.add_le_add p lh),?_⟩
  intro z
  unfold value at *
  simp only [map_mul,h,map_sub,eval_C,eval_X,at_ray,e]
  ring

lemma three_roots (f : Polynomial ℝ) (d : f.natDegree ≤ 2)
    (a : f.eval 0=0) (b : f.eval 1=0) (c : f.eval 2=0) : f=0 := by
  by_contra nf
  have sub : ({0,1,2}:Finset ℝ) ⊆ realZeros f := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem_realZeros nf a
    · exact mem_realZeros nf b
    exact mem_realZeros nf c
  have u := (card_le_card sub).trans ((zeros_bound _).trans d)
  norm_num at u

lemma two_zeros (f : Polynomial ℝ) (d : f.natDegree ≤ 2)
    (a : f.eval 0=0) (b : f.eval 1=0) (t : ℝ) :
    f.eval t=f.eval 2*(t*(t-1)/2) := by
  let h : Polynomial ℝ := Polynomial.C (f.eval 2/2)*Polynomial.X*(Polynomial.X-1)
  have deg : h.natDegree ≤ 2 := by
    unfold h
    apply Polynomial.natDegree_mul_le.trans
    change _ + _ ≤ 1 + 1
    apply Nat.add_le_add
    · apply Polynomial.natDegree_mul_le.trans; simp
    apply (Polynomial.natDegree_sub_le ..).trans; simp
  have z : f-h=0 := by
    apply three_roots _ ((Polynomial.natDegree_sub_le ..).trans (max_le d deg))
    · simp [h,a]
    · simp [h,b]
    simp [h]
    ring
  have e := congrArg (Polynomial.eval t) (sub_eq_zero.mp z)
  rw [e]
  simp [h]
  ring

lemma conic_value (d : F.totalDegree ≤ 2) (a : value F x=0) (c : value F y=0) (t : ℝ) :
    value F (GreenBlocks.ray x y t) =
       value F (GreenBlocks.ray x y 2)*(t*(t-1)/2) := by
  obtain ⟨g,h⟩ := has_pencil x d
  have z : (specialize g y).eval 0=0 := by rw [h.at_point]; simpa [GreenBlocks.ray] using a
  have w : (specialize g y).eval 1=0 := by rw [h.at_point]; simpa [GreenBlocks.ray] using c
  rw [← h.at_point,← h.at_point]
  exact two_zeros _ (h.degree _) z w t


end GreenRecords
end

/- # Conics agreeing on many capped marks have the same real zeros -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks

variable {A U : Finset P} {k d : ℕ} {F G : Curve} {x y b : P}

lemma pencil_zero (cap : Capped A k) (s : U ⊆ A) (large : (d+1)*k < U.card)
    (df : F.totalDegree ≤ d) (p : P)
    (on : ∀ z ∈ U, ∀ t : ℝ, value F (GreenBlocks.ray p z t)=0) : F=0 := by
  by_contra nf
  obtain ⟨g,h⟩ := has_pencil p df
  have sub : U ⊆ component A g := by
    intro z hz
    refine mem_filter.mpr ⟨s hz,Polynomial.funext fun t => ?_⟩
    rw [h.at_point,Polynomial.eval_zero,on z hz]
  exact large.not_ge ((card_le_card sub).trans (component_small cap nf df h))

lemma shared_conic (cap : Capped A k) (s : U ⊆ A) (large : 5*k < U.card)
    (nf : F ≠ 0) (df : F.totalDegree ≤ 2) (dg : G.totalDegree ≤ 2)
    (a : ∀ z ∈ U, value F z=0) (c : ∀ z ∈ U, value G z=0)
    (z : value F x=0) : value G x=0 := by
  by_contra miss
  apply nf
  apply pencil_zero cap s (by omega) df x
  intro b hb t
  obtain ⟨f,fd,r⟩ := along_double b df
  obtain ⟨g,gd,w⟩ := along_double b dg
  have deg : (G*f - F*g).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_sub ..).trans (max_le
      ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add dg fd))
      ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add df gd)))
  have eq : G*f - F*g=0 := by
    apply pencil_zero cap s large deg b
    intro y hy q
    have e : GreenBlocks.ray b (GreenBlocks.ray b y q) 2=GreenBlocks.ray b y (2*q) := by
      simp only [GreenBlocks.ray,add_sub_cancel_left,smul_smul]
    have mul (Z L : Curve) (p : P) : value (Z*L) p=value Z p*value L p :=
      map_mul (MvPolynomial.eval _) _ _
    rw [show ∀ p : P, value (G*f-F*g) p=value (G*f) p-value (F*g) p from fun p =>
      map_sub (MvPolynomial.eval _) _ _,mul,mul,r,w,e,
      conic_value dg (c b hb) (c y hy) q,conic_value df (a b hb) (a y hy) q,
      conic_value dg (c b hb) (c y hy) (2*q),conic_value df (a b hb) (a y hy) (2*q)]
    ring
  have u := congrArg ((MvPolynomial.eval) (atPt x)) eq
  unfold value at z miss
  rw [map_sub,map_mul,map_mul,z,zero_mul,sub_zero,map_zero] at u
  have val : value f x=0 := (mul_eq_zero.mp u).resolve_left miss
  have swap : GreenBlocks.ray b x 2=GreenBlocks.ray x b (-1) := by
    simp [GreenBlocks.ray,two_smul]
    abel
  rw [r,swap,conic_value df z (a b hb)] at val
  norm_num at val
  rw [conic_value df z (a b hb),val,zero_mul]



end GreenRecords
end

/- # Many pivots on conics through their corresponding endpoint -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks

variable {ι I : Type} {A : Finset P} {S T : Finset I}
    {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ}
    {n k K d B r : ℕ}

lemma retained {f : I → P} (t : T ⊆ S) (h : Held T f n B d) : Held S f n B d := by
  obtain ⟨F,u,V,s,v,p⟩ := h
  exact ⟨F,u,V,s.trans t,v,p⟩

lemma conic_rows (i : ι) (o : Table A S x z y s) (cap : Capped A k)
    (an : A.card ≤ n) (large : 2*K^3*(5*k) < n) (dense : n^2 ≤ K*S.card)
    (F : (ι → P) → Curve)
    (nz : ∀ a ∈ S, F (x a) ≠ 0) (deg : ∀ a ∈ S, (F (x a)).totalDegree ≤ 2)
    (first : ∀ a ∈ S, value (F (x a)) (x a i)=0)
    (second : ∀ a ∈ S, value (F (x a)) (y a)=0) :
    Held S (fun a => x a i) n (2*K^3*2^2) 2 := by
  have hn : 0 < n := by omega
  have ne : A.Nonempty := by
    obtain ⟨t,ht⟩ := dense_nonempty hn dense
    exact ⟨_,o.my t ht⟩
  have sz : A.card^2 ≤ K*S.card := (Nat.pow_le_pow_left an 2).trans dense
  have inj (a : I) (ha : a ∈ S) (b : I) (hb : b ∈ S) (e : y a=y b) (g : x a i=x b i) :=
    o.pivot a ha b hb (o.sameX a ha b hb i g) e
  have count := common_neighbor y (fun a => x a i) ne o.my (fun a ha => o.mx a ha i) inj sz
  obtain ⟨v,U,us,du,q⟩ := count
  have di : n^2 ≤ K^3*U.card := by
    have e : n^2 ≤ A.card^2*K := by
      have l : S.card ≤ A.card^2 := by
        rw [sq,← card_product]
        exact card_le_card_of_injOn (fun a => (y a,x a i))
          (fun a ha => mem_product.mpr ⟨o.my a ha,o.mx a ha i⟩)
          (fun a ha b hb h => inj _ ha _ hb (Prod.mk.inj h).1 (Prod.mk.inj h).2)
      exact (dense.trans (Nat.mul_le_mul_left _ l)).trans (mul_comm ..).le
    exact e.trans ((Nat.mul_le_mul_right _ du).trans (le_of_eq (by ring)))
  obtain ⟨a,ha⟩ := dense_nonempty hn di
  obtain ⟨b,hb,_,hbi⟩ := q a ha
  have share (t) (ht : t ∈ U) : value (F (x b)) (y t)=0 := by
    obtain ⟨c,hc,ey,ex⟩ := q t ht
    rw [o.sameX _ hb _ hc i (hbi.trans ex.symm),← ey]
    exact second c hc
  obtain ⟨Z,V,vu,dv,big,inZ⟩ := keep_heavy x ((o.sub us).xn i |>.trans an)
    (fun a h => mem_image_of_mem x h) di
  have on (t) (ht : t ∈ V) : value (F (x b)) (x t i)=0 := by
    let W := Motion.sectionAt U x (x t)
    have ih := section_inj (o.sub us) (x t)
    have wt : W ⊆ U := filter_subset ..
    have many : 5*k < (W.image y).card := by
      rw [card_image_of_injOn ih]
      by_contra! h
      exact large.not_ge ((big _ (inZ t ht)).trans (Nat.mul_le_mul_left _ h))
    have p : t ∈ S := us (vu ht)
    apply shared_conic cap (image_subset_iff.mpr (fun _ hw => o.my _ (us (wt hw)))) many
      (nz _ p) (deg _ p) (deg _ hb) _ _ (first _ p)
    · intro v hv
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
      rw [← (row_mem.mp hc).2]
      exact second c (us (wt hc))
    intro v hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact share _ (wt hc)
  obtain ⟨G,gd,R,rs,num,h⟩ := regularize (fun a => x a i) 2 (nz b hb) (deg b hb) on
  refine ⟨G,gd,R,rs.trans (vu.trans us),?_,h⟩
  exact (dv.trans (Nat.mul_le_mul_left _ num)).trans (le_of_eq (by ring))


end GreenRecords
end

/- # Pinning the distinguished endpoint when choosing conic tests -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks

variable {ι I : Type} {A : Finset P} {S T : Finset I}
    {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ}
    {n k K d B r : ℕ}

lemma push_comm (x p : P) (Y : Fin r → P) :
    restDim (push x (push p Y))=restDim (push p (push x Y)) := by
  have e : conics (push x (push p Y))=conics (push p (push x Y)) := by
    ext G
    simp only [mem_conics,Fin.forall_fin_succ,push_head,push_tail]
    tauto
  unfold restDim
  rw [e]

-- The conic test of CongressionalInsights with the designated endpoint included.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8774-L8792
lemma pin_test (v : P) (Y : Fin r → P) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      (∀ p, value F p=0 → value F v=0) ∧
      ∀ p, value F p ≠ 0 → restDim (push v (push p Y)) = 0 ∨
        restDim (push v (push p Y)) < restDim (push v Y) := by
  let Z := push v Y
  have sub (p : P) : conics (push p Z) ≤ conics Z := by
    intro G hg
    obtain ⟨gd,h⟩ := mem_conics.mp hg
    exact mem_conics.mpr ⟨gd,fun i => by simpa only [push_tail] using h i.succ⟩
  by_cases e : conics Z = ⊥
  · refine ⟨1,one_ne_zero,by simp,fun _ h => False.elim (one_ne_zero ((map_one _).symm.trans h)),?_⟩
    intro p _
    rw [push_comm]
    exact .inl (Submodule.finrank_eq_zero.mpr (bot_unique ((sub _).trans_eq e)))
  obtain ⟨F,hf,nf⟩ := (Submodule.ne_bot_iff _).mp e
  refine ⟨F,nf,(mem_conics.mp hf).1,fun _ _ => (mem_conics.mp hf).2 0,?_⟩
  intro p h
  rw [push_comm]
  refine Or.inr (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (sub p) ?_))
  intro rev
  exact h ((mem_conics.mp (rev hf)).2 0)

def conicPrice (K : ℕ) := 2*(2*K)^3*2^2
def conicStart (K k : ℕ) := 2*(2*K)^3*(5*k)

lemma price_mono {a b : ℕ} (h : a ≤ b) : conicPrice a ≤ conicPrice b := by
  unfold conicPrice
  gcongr

lemma start_mono {a b : ℕ} (h : a ≤ b) : conicStart a k ≤ conicStart b k := by
  unfold conicStart
  gcongr


end GreenRecords
end

/- # Testing rows with the endpoint pinned -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks

variable {ι I : Type} {A : Finset P} {S T : Finset I}
    {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ}
    {n k K d B r : ℕ}

-- Adapted from CongressionalInsights. Test through the endpoint and keep both outcomes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8826-L8889
lemma pinned_cut (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (cap : Capped A k) (start : conicStart K k < n)
    (av : ¬ Held S (fun a => x a i) n (conicPrice K) 2)
    (Y : (ι → P) → Fin r → P) :
    ∃ b : ι → P, ∃ p : (ι → P) → P, ∃ T ⊆ S, n^2 ≤ (2*K)^2*T.card ∧
      ∀ a ∈ T, (∃ c ∈ S, x c = x a ∧ z c = b ∧ y c = p (x a)) ∧
        (restDim (push (x a i) (push (p (x a)) (Y (x a)))) = 0 ∨
        restDim (push (x a i) (push (p (x a)) (Y (x a)))) < restDim (push (x a i) (Y (x a)))) := by
  choose F nf fd pin cut using fun w => pin_test (w i) (Y w)
  let keep := fun a => value (F (x a)) (y a) ≠ 0
  let R := S.filter keep
  have rs : R ⊆ S := filter_subset ..
  have many : n^2 ≤ 2*K*R.card := by
    by_contra fail
    let Bad := S.filter fun a => ¬keep a
    have split : R.card + Bad.card=S.card := card_filter_add_card_filter_not ..
    have bad : n^2 ≤ 2*K*Bad.card := by
      have less : 2*K*R.card < n^2 := lt_of_not_ge fail
      linarith only [less,dense,congrArg (K*·) split]
    have bs : Bad ⊆ S := filter_subset ..
    have zero (a) (ha : a ∈ Bad) : value (F (x a)) (y a)=0 := not_not.mp (mem_filter.mp ha).2
    apply av
    exact retained bs (conic_rows i (o.sub bs) cap an start bad F (fun a _ => nf _)
      (fun a _ => fd _) (fun a ha => pin _ _ (zero a ha)) zero)
  obtain ⟨b,_,T,tr,dt,hb⟩ := many_neighbors x z (dense_nonempty hn many)
    (((o.sub rs).xn i).trans an) (((o.sub rs).zn i).trans an) (o.sub rs).pair
  have get (w : ι → P) (h : ∃ a ∈ T, x a = w) :
      ∃ p : P, ∃ c ∈ R, x c = w ∧ z c = b ∧ y c = p := by
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨c,hc,xc,zc⟩ := hb a ha
    exact ⟨y c,c,hc,xc,zc,rfl⟩
  choose! p hp using get
  refine ⟨b,p,T,tr.trans rs,kept_size hn many dt,?_⟩
  intro a ha
  obtain ⟨c,hc,xc,zc,yc⟩ := hp (x a) ⟨a,ha,rfl⟩
  refine ⟨⟨c,rs hc,xc,zc,yc⟩,cut _ _ ?_⟩
  rw [← xc,← show y c = p (x c) by rw [xc,yc]]
  exact (mem_filter.mp hc).2

theorem pinned_pivots (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (G : Curve) (reg : ∀ a ∈ S, Regular G (y a))
    (r : ℕ) (cap : Capped A k) (start : conicStart (price K r) k < n)
    (av : ¬ Held S (fun a => x a i) n (conicPrice (price K r)) 2) :
    ∃ (b : Fin r → ι → P) (Y : (ι → P) → Fin r → P), ∃ T ⊆ S, n^2 ≤ price K r*T.card ∧
      ∀ a ∈ T, Frame G b (x a) (Y (x a)) ∧ restDim (push (x a i) (Y (x a))) ≤ dimQ-r := by
  induction r with
  | zero =>
    refine ⟨0,0,S,Subset.rfl,dense,fun a _ => ⟨fun j => Fin.elim0 j,?_⟩⟩
    exact Submodule.finrank_mono (conics_le _)
  | succ r ih =>
    have st := (start_mono (price_up K r)).trans_lt start
    have av' : ¬ Held S (fun a => x a i) n (conicPrice (price K r)) 2 :=
      fun h => av (h.enlarge (price_mono (price_up K r)) le_rfl)
    obtain ⟨b,Y,T,ts,dt,h⟩ := ih st av'
    obtain ⟨c,p,U,ut,du,u⟩ := pinned_cut (o.sub ts) i an hn dt cap st
      (fun h => av' (retained ts h)) Y
    refine ⟨push c b,fun w => push (p w) (Y w),U,ut.trans ts,du,?_⟩
    intro a ha
    obtain ⟨fr,dim⟩ := h a (ut ha)
    obtain ⟨⟨e,he,ex,ez,ey⟩,de⟩ := u a ha
    refine ⟨?_,by
      change restDim (push (x a i) (push (p (x a)) (Y (x a)))) ≤ dimQ-(r+1)
      rcases de with h0|h0 <;> omega⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [push_head,← ex,← ez]
      rw [show p (x e) = y e by rw [ex,ey]]
      exact ⟨reg e (ts he),_,o.cell e (ts he)⟩
    | succ j =>
      simp only [push_tail]
      exact fr j

end GreenRecords
end

/- # The pinned frame and an unconditional endpoint theorem -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open Filter

variable {ι : Type} {x u v : ι → P}

-- Adapted from CongressionalInsights. The common zero at x i is free.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8955-L8974
lemma pinned_no_pair {r : ℕ} {G : Curve} {b : Fin (r+1) → ι → P} {Y : Fin (r+1) → P}
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (fr : Frame G b x Y) (zero : restDim (push (x i) Y) = 0) (du : u i = (1,0)) (dv : v i = (0,1))
    (a : ∀ t, Reply x (b t) (mark G (Y t)) u)
    (c : ∀ t, Reply x (b t) (mark G (Y t)) v) : False := by
  have gone (t : ι) : quad x u v i t = 0 := by
    apply conic_zero zero (quad_degree ..)
    intro h
    cases h using Fin.cases with
    | zero => simp [push_head,quad_eval,Motion.ray,wedge]
    | succ h =>
      rw [push_tail]
      obtain ⟨reg,_,o⟩ := fr h
      exact vanishes o reg.2 (a h) (c h) i t
  obtain ⟨_,_,o⟩ := fr 0
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv (gone j)
  obtain ⟨lu,lv⟩ := frozen (o.distinct.ne il) du dv (gone l)
  have h := silent o (a 0) i j l jl ju lu
  have g := silent o (c 0) i j l jl jv lv
  rw [du] at h
  rw [dv] at g
  change wedge (x i-Y 0) _ = _ at h g
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at h g
  exact o.apart ij (sub_eq_zero.mp (Prod.ext g h))

-- Adapted from CongressionalInsights with the modified rank condition.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L9057-L9075
theorem pinned_frame [Finite ι] (r d : ℕ) (i j l : ι) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) :
    ∃ D : ℕ, ∀ G : Curve, G.totalDegree ≤ d → ∀ b : Fin (r+1) → ι → P,
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∀ x Y, Frame G b x Y → restDim (push (x i) Y) = 0 → value F (x i) = 0 := by
  by_contra! fail
  choose G deg b h using fail
  let S := fun n => {x | ∃ Y, Frame (G n) (b n) x Y ∧ restDim (push (x i) Y) = 0}
  have esc (n : ℕ) (F : Curve) (nf : F ≠ 0) (fd : F.totalDegree ≤ n) :
      ∃ x ∈ S n, value F (x i) ≠ 0 := by
    obtain ⟨x,Y,fr,eq,w⟩ := h n F nf fd
    exact ⟨x,⟨Y,fr,eq⟩,w⟩
  obtain ⟨x,hx,g⟩ := generic S (fun x => atPt (x i)) esc
  change ∀ s, ∃ Y, Frame (G (cost s)) (b (cost s)) (x s) Y ∧ restDim (push (x s i) Y) = 0 at hx
  choose Y fr eq using hx
  obtain ⟨u,hu⟩ := frame_motion x Y G b deg fr i g (1,0)
  obtain ⟨v,hv⟩ := frame_motion x Y G b deg fr i g (0,1)
  obtain ⟨s,⟨a,e⟩,c,f⟩ := (hu.and hv).exists
  exact pinned_no_pair i j l ij il jl (fr s) (eq s) a c e f

-- Adapted from CongressionalInsights. No avoidance requirement on the ambient set.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L9090-L9115
theorem free_endpoint (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ D B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s →
      n^2 ≤ C*S.card → Held S (fun a => x a i) n B D := by
  obtain ⟨d,B,N,bp,either⟩ := endpoint_or_pivot ι k C i j l ij il jl hk hc m
  obtain ⟨D,uniform⟩ := pinned_frame dimQ 6 i j l ij il jl
  let R := price B (dimQ+1)
  refine ⟨max d (max 2 D),max B (max (conicPrice R) (R*2^D)),N+conicStart R k+1,
    bp.trans_le (le_max_left ..),?_⟩
  intro I n A S x z y s hn an cap o mass
  rcases either (by omega : N ≤ n) an cap o mass with h|⟨G,gd,T,ts,dt,reg⟩
  · exact h.enlarge (le_max_left ..) (le_max_left ..)
  by_cases av : Held T (fun a => x a i) n (conicPrice R) 2
  · exact (retained ts av).enlarge (by omega) (by omega)
  obtain ⟨b,Y,U,ut,du,frame⟩ := pinned_pivots (o.sub ts) i an (by omega) dt G reg (dimQ+1)
    cap (by change conicStart R k < n; omega) av
  obtain ⟨F,nf,fd,van⟩ := uniform G gd b
  have all (a : I) (ha : a ∈ U) : value F (x a i) = 0 := by
    obtain ⟨fr,rank⟩ := frame a ha
    exact van _ _ fr (by omega)
  obtain ⟨H,hd,V,vu,dv,good⟩ := regularize (fun a => x a i) D nf fd all
  refine ⟨H,hd.trans (by omega),V,vu.trans (ut.trans ts),?_,good⟩
  calc
    _ ≤ R*(2^D*V.card) := du.trans (Nat.mul_le_mul_left _ dv)
    _ = R*2^D*V.card := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end GreenRecords
end

/- # Simultaneous inverse Abel descent for all three marked points -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open Derivation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def form (a b c d e f g h i j : L) (p : L × L) : L :=
  let x := p.1
  let y := p.2
  a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3

-- Adapted from CongressionalInsights. Use one coefficient vector at three points.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L6320-L6325
def Three (K : Type*) [Field K] [Algebra K L] (p q r : L × L) :=
  ∃ a b c d e f g h i j : L,
    Fixed K a ∧ Fixed K b ∧ Fixed K c ∧ Fixed K d ∧ Fixed K e ∧ Fixed K f ∧
    Fixed K g ∧ Fixed K h ∧ Fixed K i ∧ Fixed K j ∧
    (g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) ∧
    form a b c d e f g h i j p = 0 ∧ form a b c d e f g h i j q = 0 ∧
    form a b c d e f g h i j r = 0

-- Simultaneous descent at all three roots. Adapted from CongressionalInsights.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L6330-L6365
set_option maxHeartbeats 2000000 in
theorem descend_three [CharZero L] {a b c d u v x y z : L} {E : Derivation K L L}
    (ev : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (ha : Link u v E 0 a) (hb : Link u v E a b) (hc : Link u v E b c)
    (hd : Link u v E c d) (ed : E d = 0) (nd : d ≠ 0)
    (rx : a + b*x + c*x^2 + d*x^3 = 0) (ry : a + b*y + c*y^2 + d*y^3 = 0)
    (rz : a + b*z + c*z^2 + d*z^3 = 0) :
    Three K (x,u*x+v) (y,u*y+v) (z,u*z+v) := by
  have ec := hd.stop ev du ed
  have eb := (hc.shift ev).stop ev du ec
  have ea := ((hb.shift ev).shift ev).stop ev du eb
  have ha' := ha.shift ev
  have ha'' := ha'.shift ev
  have ha''' := ha''.shift ev
  have hb' := hb.shift ev
  have hb'' := hb'.shift ev
  have hc' := hc.shift ev
  refine ⟨6*a - 6*v*E a + 3*v*v*E (E a) - v*v*v*E (E (E a)),
    6*b - 6*v*E b + 3*v*v*E (E b) - 6*u*E a + 6*u*v*E (E a) - 3*u*v*v*E (E (E a)),
    6*E a - 6*v*E (E a) + 3*v*v*E (E (E a)),
    6*c - 6*v*E c - 6*u*E b + 6*u*v*E (E b) + 3*u*u*E (E a) - 3*u*u*v*E (E (E a)),
    6*E b - 6*v*E (E b) - 6*u*E (E a) + 6*u*v*E (E (E a)),
    3*E (E a) - 3*v*E (E (E a)),
    6*d - 6*u*E c + 3*u*u*E (E b) - u*u*u*E (E (E a)),
    6*E c - 6*u*E (E b) + 3*u*u*E (E (E a)),
    3*E (E b) - 3*u*E (E (E a)), E (E (E a)), ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_11 =>
    by_contra! h
    obtain ⟨g,h,i,j⟩ := h
    apply nd
    linear_combination g/6 + u*h/6 + u^2*i/6 + u^3*j/6
  case refine_12 =>
    refine ⟨?_,?_,?_⟩ <;> unfold form
    · linear_combination 6 * rx
    · linear_combination 6 * ry
    · linear_combination 6 * rz
  all_goals
    intro H
    simp only [map_add,map_sub,leibniz,smul_eq_mul,vanish_ofNat H 6,vanish_ofNat H 3,ha H,ha' H,ha'' H,
      ha''' H,hb H,hb' H,hb'' H,hc H,hc' H,hd H,ed,ec,eb,ea,map_zero]
    ring


variable {E : Derivation K L L} {u v p q r s w : L}

-- Adapted from CongressionalInsights with the simultaneous conclusion.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L6452-L6468
theorem inverse_three [CharZero L] (ev : Vertical u v E)
    (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (c : Link u v E (r*w) w)
    (balance : (p-q)*s + (r-q)*w = 0) : Three K (p,u*p+v) (q,u*q+v) (r,u*r+v) := by
  let t := -s-w
  have zero : s+t+w=0 := by unfold t; ring
  have one : p*s+q*t+r*w=0 := by unfold t; linear_combination balance
  obtain ⟨d,nd,ed,hd⟩ := scale_exists du l m n pq pr nz a
    (last_weight a c zero one) c zero one
  refine descend_three (a := -(d*p*q*r)) (b := d*(p*q+p*r+q*r)) (c := -(d*(p+q+r)))
    ev du ?_ ?_ ?_ ?_ ed nd (by ring) (by ring) (by ring)
  all_goals
    intro H
    simp only [map_add,map_neg,map_zero,leibniz,smul_eq_mul,l H,m H,n H,hd H,ed]
    ring

end GreenRecords
end

/- # A cubic through the base triple of a corner -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open Derivation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable {p q r w : Mark L} {s t : L}

-- Adapted from CongressionalInsights. Rewrite all three points on the line.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L6753-L6771
theorem three_of_match [CharZero L] (j : Join p q r)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (ns : s ≠ 0) (nt : t ≠ 0) (a : attached K p s) (b : attached K r t)
    (e : Match p q r s t) : Three K p.1 q.1 r.1 := by
  obtain ⟨u,v,cp,cq,cr⟩ := j.chart
  have pair := assign_line x j g m cp cq cr
  obtain ⟨E,eu,ev⟩ := pair 0 1
  obtain ⟨D,du,_⟩ := pair 1 0
  have vert : Vertical u v E := ⟨eu,ev⟩
  have np := normal_ne j.left cq cr
  have nq := normal_ne j.center cp cr
  have nr := normal_ne j.right cq cp
  have bc := e.balance j cp cq cr ns nt
  have d := (link_cut vert cr m nr b nt).neg
  rw [← mul_neg] at d
  change Three K (p.1.1,p.1.2) (q.1.1,q.1.2) (r.1.1,r.1.2)
  rw [show p.1.2 = u*p.1.1+v from cp, show q.1.2 = u*q.1.1+v from cq,
      show r.1.2 = u*r.1.1+v from cr]
  exact inverse_three vert ⟨D,du⟩ (along_cut vert cp g np)
    (along_cut vert cq l nq) (along_cut vert cr m nr) j.pq j.pr
    (inv_ne_zero (mul_ne_zero np ns)) (link_cut vert cp g np a ns) d bc

-- Adapted from CongressionalInsights using three_of_match.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L6786-L6794
theorem three_of_corner [CharZero L] {d b z : Mark L} {i j : L}
    (o : Corner p q r d b w z s t i j)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (gd : Guided K d) (gb : Guided K b)
    (cw : ∀ H : Derivation K L L, Quiet H w)
    (cz : ∀ H : Derivation K L L, Quiet H z)
    (ci : Fixed K i) (cj : Fixed K j) : Three K p.1 q.1 r.1 :=
  three_of_match o.base x g l m o.ns o.nt (o.left.attach o.west g gd cw ci)
    (o.right.attach o.east m gb cz cj) o.agree

end GreenRecords
end

/- # Returning one cubic with three zeros to the real plane -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open Filter MvPolynomial

def place (p : Tests → P) : Limit × Limit :=
  (sample fun s => (p s).1, sample fun s => (p s).2)

def hit (G : Curve) (p q r : P) :=
  value G p = 0 ∧ value G q = 0 ∧ value G r = 0

-- Adapted from CongressionalInsights. Specialize the whole coefficient vector at once.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L6919-L6957
lemma pass_three {p q r : Tests → P} (h : Three Base (place p) (place q) (place r)) :
    ∃ F : Family, F.totalDegree ≤ 3 ∧
      ∀ᶠ s in along, spec F (cost s) ≠ 0 ∧ hit (spec F (cost s)) (p s) (q s) (r s) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,fa,fb,fc,fd,fe,ff,fg,fh,fi,fj,nz,ep,eq,er⟩ := h
  obtain ⟨a,rfl⟩ := fixed_down fa
  obtain ⟨b,rfl⟩ := fixed_down fb
  obtain ⟨c,rfl⟩ := fixed_down fc
  obtain ⟨d,rfl⟩ := fixed_down fd
  obtain ⟨e,rfl⟩ := fixed_down fe
  obtain ⟨f,rfl⟩ := fixed_down ff
  obtain ⟨g,rfl⟩ := fixed_down fg
  obtain ⟨h,rfl⟩ := fixed_down fh
  obtain ⟨i,rfl⟩ := fixed_down fi
  obtain ⟨j,rfl⟩ := fixed_down fj
  refine ⟨cubic a b c d e f g h i j,deg3 ..,?_⟩
  have nt (f : ℕ → ℝ) (h : sample (f ∘ cost) ≠ 0) :
      ∀ᶠ s in along, f (cost s) ≠ 0 := by
    apply (Ultrafilter.eventually_not (f := observer)).mpr
    intro e
    apply h
    exact (Germ.coe_eq (g := fun _ => 0)).mpr e
  have n : ∀ᶠ s in along, g (cost s) ≠ 0 ∨ h (cost s) ≠ 0 ∨ i (cost s) ≠ 0 ∨ j (cost s) ≠ 0 := by
    rcases nz with n|n|n|n
    · exact (nt _ n).mono fun _ hs => .inl hs
    · exact (nt _ n).mono fun _ hs => .inr (.inl hs)
    · exact (nt _ n).mono fun _ hs => .inr (.inr (.inl hs))
    exact (nt _ n).mono fun _ hs => .inr (.inr (.inr hs))
  have ev (w : Tests → P) (hw :
      form (sample (a ∘ cost)) (sample (b ∘ cost)) (sample (c ∘ cost)) (sample (d ∘ cost)) (sample (e ∘ cost)) (sample (f ∘ cost)) (sample (g ∘ cost)) (sample (h ∘ cost)) (sample (i ∘ cost)) (sample (j ∘ cost))
      (place w) = 0) : ∀ᶠ s in along, value (spec (cubic a b c d e f g h i j) (cost s)) (w s) = 0 := by
    let x := fun s => (w s).1
    let y := fun s => (w s).2
    have raw : ∀ᶠ s in along,
        a (cost s) + b (cost s)*x s + c (cost s)*y s + d (cost s)*x s^2 +
        e (cost s)*x s*y s + f (cost s)*y s^2 + g (cost s)*x s^3 +
        h (cost s)*x s^2*y s + i (cost s)*x s*y s^2 + j (cost s)*y s^3 = 0 :=
      (Germ.coe_eq (g := fun _ => 0)).mp hw
    filter_upwards [raw] with s es
    change value _ (x s,y s) = 0
    have hs : spec (cubic a b c d e f g h i j) (cost s) =
        cubic (a (cost s)) (b (cost s)) (c (cost s)) (d (cost s)) (e (cost s))
          (f (cost s)) (g (cost s)) (h (cost s)) (i (cost s)) (j (cost s)) := by
      simp [spec,cubic]
    rw [hs,val_cubic]
    exact es
  filter_upwards [n, ev p ep, ev q eq, ev r er] with s ns hp hq hr
  have hs : spec (cubic a b c d e f g h i j) (cost s) =
      cubic (a (cost s)) (b (cost s)) (c (cost s)) (d (cost s)) (e (cost s))
        (f (cost s)) (g (cost s)) (h (cost s)) (i (cost s)) (j (cost s)) := by
    simp [spec,cubic]
  refine ⟨?_,hp,hq,hr⟩
  rw [hs]
  exact cubic_ne ns

end GreenRecords
end

/- # Corner covers with simultaneous cubic witnesses -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open Filter MvPolynomial

-- Adapted from CongressionalInsights. Each cubic must contain the entire base triple.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L7090-L7095
variable {I : Type} {X : Set I} {m : ℕ}

def FullCover (m : ℕ) (S : Set I) (p q r : I → P) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ m ∧
    ∃ B : Finset Curve, B.card ≤ m ∧ (∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) ∧
      ∀ a ∈ S, value F ((p a).1,(r a).1) = 0 ∨ ∃ G ∈ B, hit G (p a) (q a) (r a)

-- Adapted from CongressionalInsights. Escape a list of simultaneous cubic witnesses.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L7107-L7175
lemma select_three (p q r : I → P) (s : Tests) (h : ¬ FullCover (cost s) X p q r) :
    ∃ a ∈ X, ∀ F ∈ s, spec F (cost s) ≠ 0 →
      value (spec F (cost s)) ((p a).1,(r a).1) ≠ 0 ∧
      (F.totalDegree ≤ 3 → ¬ hit (spec F (cost s)) (p a) (q a) (r a)) := by
  let T := s.filter fun F => spec F (cost s) ≠ 0
  let A := ∏ F ∈ T, spec F (cost s)
  let B := (smallList s).image fun F => spec F (cost s)
  have deg (F : Family) : (spec F (cost s)).totalDegree ≤ F.totalDegree :=
    Finset.sup_mono (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) F)
  have nz : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : A.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => deg i)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset ..))
  by_contra! bad
  refine h ⟨A,nz,small,B,Finset.card_image_le.trans (small_bound s),?_,?_⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨_,_,sf,ng⟩ := Finset.mem_filter.mp hF
    exact ⟨ng,(deg F).trans sf⟩
  intro a ha
  obtain ⟨F,hF,nF,e⟩ := bad a ha
  by_cases v : value (spec F (cost s)) ((p a).1,(r a).1) = 0
  · left
    unfold value A
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hF,nF⟩) v
  obtain ⟨sd,hits⟩ := e v
  have pos : 0 < F.totalDegree := by
    by_contra! t
    have hz := totalDegree_eq_zero_iff_eq_C.mp ((deg F).trans t |>.antisymm (Nat.zero_le _))
    have hit := hits.1
    rw [hz] at hit nF
    simp only [value,eval_C] at hit
    exact nF (by rw [hit,map_zero])
  exact .inr ⟨_,Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr ⟨hF,pos,sd,nF⟩,rfl⟩,hits⟩

theorem escape_three (p q r : I → P) (S : ℕ → Set I)
    (h : ∀ m, ¬ FullCover m (S m) p q r) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      AssignPair Base (sample fun s => (p (a s)).1) (sample fun s => (r (a s)).1) ∧
      ¬ Three Base (place (p ∘ a)) (place (q ∘ a)) (place (r ∘ a)) := by
  choose a ha good using fun s => select_three p q r s (h (cost s))
  refine ⟨a,ha,?_,?_⟩
  · let x (s : Tests) := atPt ((p (a s)).1,(r (a s)).1)
    have ind : AlgebraicIndependent Base (fun i => sample fun s => x s i) := by
      refine algebraicIndependent_iff.mpr ?_
      intro F zero
      obtain ⟨F,rfl⟩ := map_surjective param onto F
      rw [pass x] at zero
      have he : ∀ᶠ s in along, (MvPolynomial.eval) (x s) (spec F (cost s)) = 0 :=
        (Germ.coe_eq (g := fun _ => 0)).mp zero
      ext m
      rw [coeff_map,coeff_zero]
      change sample (coeff m F ∘ cost) = sample (fun _ => 0)
      apply Germ.coe_eq.mpr
      filter_upwards [he,test F] with s hs hf
      have e : spec F (cost s) = 0 := by
        by_contra ns
        exact (good s F hf ns).1 hs
      have h' := congrArg (coeff m) e
      rw [spec,coeff_map,coeff_zero] at h'
      exact h'
    intro v w
    obtain ⟨H,hH⟩ := assign ind ![v,w]
    exact ⟨H,hH 0,hH 1⟩
  intro ca
  obtain ⟨F,sm,hf⟩ := pass_three ca
  obtain ⟨s,⟨ng,eg⟩,mem⟩ := (hf.and (test F)).exists
  exact (good s F mem ng).2 sm eg

-- Adapted from CongressionalInsights with full cubic witnesses.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L7240-L7257
set_option maxHeartbeats 850000 in
theorem cover_triples (k : ℕ) : ∃ m : ℕ, ∀ P Q R D B : Curve,
    P.totalDegree ≤ k → Q.totalDegree ≤ k → R.totalDegree ≤ k →
    D.totalDegree ≤ k → B.totalDegree ≤ k →
    ∀ (w z : Mark ℝ) (i j : ℝ),
      FullCover m (tips P Q R D B w z i j) (fun a => a.p.1) (fun a => a.q.1) (fun a => a.r.1) := by
  by_contra! h
  choose P Q R D B hp hq hr hd hb w z i j H using h
  obtain ⟨a,ha,x,nc⟩ :=
    escape_three _ _ _ (fun m => tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m)) H
  have c : Corner (takeMark fun s => (a s).p) (takeMark fun s => (a s).q)
      (takeMark fun s => (a s).r) (takeMark fun s => (a s).d) (takeMark fun s => (a s).b)
      (takeMark (w ∘ cost)) (takeMark (z ∘ cost)) (sample fun s => (a s).s)
      (sample fun s => (a s).t) (sample (i ∘ cost)) (sample (j ∘ cost)) :=
    across_corner fun s => (ha s).1
  apply nc
  change Three Base (takeMark (fun s => (a s).p)).1
    (takeMark (fun s => (a s).q)).1 (takeMark (fun s => (a s).r)).1
  exact three_of_corner c x (guide P hp fun s => (ha s).2.1) (guide Q hq fun s => (ha s).2.2.1)
    (guide R hr fun s => (ha s).2.2.2.1) (guide D hd fun s => (ha s).2.2.2.2.1)
    (guide B hb fun s => (ha s).2.2.2.2.2) (quiet_const w) (quiet_const z)
    (fixed_sample i) (fixed_sample j)

end GreenRecords
end

/- # Counting projected base records on a list of cubics -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks

variable {I : Type} {L : Latin} {A : Finset P} {k n K m : ℕ}

def hits (T : Finset Triple) (G : Curve) :=
  T.filter fun t => hit G t.1 t.2.1 t.2.2

def avoidsHits (T : Finset Triple) (n K : ℕ) :=
  ∀ G : Curve, G ≠ 0 → G.totalDegree ≤ 3 → K*(hits T G).card ≤ n^2

-- Adapted from CongressionalInsights. Count the projection of the set of whole records.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L7524-L7557
lemma hit_cost (av : avoidsHits L.T n K)
    (B : Finset Curve) (bl : B.card ≤ m) (good : ∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) :
    K * ((B.biUnion (hits L.T)).image fun t => (t.1,t.2.2)).card ≤ m*n^2 := by
  refine (Nat.mul_le_mul_left _ card_image_le).trans ?_
  refine (Nat.mul_le_mul_left K card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => n^2)
    (fun i hi => av i (good i hi).1 (good i hi).2)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bl

theorem FullCover.count {J : Type} {S : Finset J} {T : Set I}
    {p q r : I → P} (h : FullCover m T p q r)
    (cap : Capped A k) (an : A.card ≤ n) (av : avoidsHits L.T n K)
    (f : J → I) (sub : ∀ a ∈ S, f a ∈ T)
    (mem : ∀ a ∈ S, p (f a) ∈ A ∧ r (f a) ∈ A)
    (row : ∀ a ∈ S, (p (f a),q (f a),r (f a)) ∈ L.T)
    (inj : Set.InjOn (fun a => (p (f a),r (f a))) (↑S)) :
    K*S.card ≤ K*(m*n*k^2)+m*n^2 := by
  obtain ⟨F,nf,df,B,bl,good,cover⟩ := h
  let U := (B.biUnion (hits L.T)).image fun t => (t.1,t.2.2)
  have maps : Set.MapsTo (fun a => (p (f a),r (f a))) (↑S) (↑(gridPairs A F ∪ U)) := by
    intro a ha
    obtain ⟨x,y⟩ := mem a ha
    apply mem_union.mpr
    rcases cover _ (sub a ha) with e|⟨G,hg,e⟩
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,e⟩)
    exact .inr (mem_image.mpr ⟨(p (f a),q (f a),r (f a)),
      mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨row a ha,e⟩⟩,rfl⟩)
  have b := (card_le_card_of_injOn _ maps inj).trans (card_union_le ..)
  refine (Nat.mul_le_mul_left _ b).trans ?_
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (grid_count cap an nf df))
    (hit_cost av B bl good)

end GreenRecords
end

/- # Cubic concentration for drawn diagrams and regular faces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks

-- Adapted from CongressionalInsights. Assume only that no cubic is rich in complete triples.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L7844-L7894
theorem count_full (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k K : ℕ}
    {F : Curves} {S : Finset Diagram}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoidsHits L.T n K →
    (∀ a ∈ S, Sound F a) → K*S.card ≤ n^3 * (K*(m*n*k^2)+m*n^2) := by
  obtain ⟨m,lim⟩ := cover_triples D
  refine ⟨m,?_⟩
  intro L A n k K F S inA le cap size g ok f av good
  apply count_scaled Diagram.key _ _ _ (key_size inA le g)
  intro c hc T ts same
  have h := lim (F 0) (F 1) (F 2) (F 3) (F 4) (size 0) (size 1) (size 2) (size 3) (size 4)
    (sign F c 6) (sign F c 7) (step (sign F c 6) (sign F c 5) (sign F c 7)) 1
  refine h.count cap le av (tipOf F) ?_ ?_ (fun _ ha => (g _ (ts ha)).near₀) ?_
  · exact fun _ ha => good_tip (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (good _ (ts ha))
  · intro a ha
    have z := inA (g a (ts ha)).near₀
    exact ⟨z.1,z.2.2⟩
  intro a ha b hb e
  exact (g _ (ts ha)).by_key (g _ (ts hb))
    ((same _ ha).trans (same _ hb).symm) (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem full_drawn (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P} {n : ℕ}
    {F : Curves} {S : Finset Diagram}, N ≤ n → Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoidsHits L.T n K → C*S.card < n^5 := by
  obtain ⟨m,good⟩ := count_full D
  obtain ⟨b,bad⟩ := count_bad D
  let K := C*m+1
  have kp : 0 < K := by unfold K; omega
  refine ⟨K,C*K*(m*k^2+b*k)+1,kp,?_⟩
  intro L A n F S hn inA le cap size g ok f av
  have n0 : 0 < n := by omega
  have tot : K*S.card ≤ n^3*(K*(m*n*k^2)+m*n^2) + K*(n^4*(b*k)) := by
    let U := S.filter fun a => Sound F a
    let V := S.filter fun a => ¬Sound F a
    have u : U ⊆ S := filter_subset ..
    have v : V ⊆ S := filter_subset ..
    rw [← show U.card + V.card = S.card from card_filter_add_card_filter_not (Sound F),mul_add]
    exact Nat.add_le_add (good inA le cap size (fun _ h => g _ (u h)) (fun _ h => ok _ (u h))
      (fun _ h => f _ (u h)) av (fun _ h => (mem_filter.mp h).2))
      (Nat.mul_le_mul_left _ (bad inA le cap size (fun _ h => g _ (v h))
        (fun _ h => ok _ (v h)) (fun _ h => f _ (v h)) (fun _ h => (mem_filter.mp h).2)))
  apply lt_of_mul_lt_mul_left (a := K) _ (by omega)
  calc
    K*(C*S.card) = C*(K*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tot
    _ = C*m*n^5 + (C*K*(m*k^2+b*k))*n^4 := by ring
    _ < C*m*n^5 + n*n^4 := Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (show C*K*(m*k^2+b*k) < n by omega) (by positivity)) _
    _ = K*n^5 := by unfold K;ring

-- Adapted from CongressionalInsights with the complete-triple assumption.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8155-L8175
theorem full_regular (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P}
    {F : Curves} {S : Finset Diagram}, N ≤ A.card → Belongs A L → Capped A k → straight L →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, PreparedFace F a) → avoidsHits L.T A.card K → C*S.card < A.card^5 := by
  obtain ⟨K,N,kp,few⟩ := full_drawn D k (2*C)
  refine ⟨K,max N (2*C*(24*k)),kp,?_⟩
  intro L A F S hn inA cap col size g ok av
  let T := S.filter fun a => Drawn F a
  let U := S.filter fun a => ¬Drawn F a
  have ts : T ⊆ S := filter_subset ..
  have us : U ⊆ S := filter_subset ..
  have t : 2*C*T.card < A.card^5 := few ((le_max_left ..).trans hn) inA le_rfl cap
    size (fun _ h => g _ (ts h)) (fun _ h => (ok _ (ts h)).signs)
    (fun _ h => (mem_filter.mp h).2) av
  have u : 2*C*U.card ≤ A.card^5 := calc
    _ ≤ 2*C*(24*k*A.card^4) := Nat.mul_le_mul_left _ (count_flat_face cap inA col
      (fun _ h => g _ (us h)) (fun _ h => ok _ (us h)) (fun _ h => (mem_filter.mp h).2))
    _ = 2*C*(24*k)*A.card^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ((le_max_right ..).trans hn)).trans_eq (by ring)
  rw [← show T.card+U.card = S.card from card_filter_add_card_filter_not (Drawn F)]
  nlinarith only [t,u]

end GreenRecords
end

/- # Unconditional collection on all eight marks and full-triple concentration -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open LatinTable

-- Adapted from CongressionalInsights. No assumption on cubics in the whole set.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8400-L8405
def Automatic (k : ℕ) : Prop :=
  ∀ C : ℕ, 0 < C → ∃ D B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin}
    {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L →
    (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
    ∃ F : Curve, F.totalDegree ≤ D ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
      ∀ a ∈ T, Regular F a.p

-- Adapted from CongressionalInsights with the unconditional endpoint theorem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L9342-L9363
theorem first_free {k : ℕ} (hk : 0 < k) : Automatic k := by
  intro C cp
  obtain ⟨E,M,ep,bases⟩ := rich_bases k (k+2) C cp
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨D,B,N,bp,finish⟩ := free_endpoint (Fin (k+3)) k E i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk ep (by simp)
  refine ⟨D,B*(2*C),max M N,by positivity,?_⟩
  intro A L S big planar g mass
  obtain ⟨R,F,hF,dR,p,rich⟩ := bases ((le_max_left ..).trans big) planar g mass
  obtain ⟨x,z,y,s,o,base⟩ := aligned_table planar p hF
  obtain ⟨G,gd,U,ur,dU,reg⟩ := finish ((le_max_right ..).trans big) le_rfl
    (capped_of_green planar.cap) o dR
  exact ⟨G,gd,S.filter fun a => a.base ∈ U,filter_subset ..,
    lift_bases (fun _ ht => rich _ (ur ht)) dU,fun a ha => by
      have e := reg a.base (mem_filter.mp ha).2
      change Regular G (x a.base 0) at e
      rw [base] at e
      exact e⟩

-- Adapted from CongressionalInsights with no avoidance hypotheses, including under rotations.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8411-L8461
lemma free_collect {k : ℕ} (h : Automatic k) (I : Finset (Fin 8)) :
    ∀ C : ℕ, 0 < C → ∃ D B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin}
      {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L →
      (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ F : Curves, (∀ i, (F i).totalDegree ≤ D) ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
        ∀ a ∈ T, ∀ i ∈ I, Regular (F i) (a.point i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro C cp
    refine ⟨0,C,0,cp,?_⟩
    intro A L S _ _ _ big
    exact ⟨fun _ => 0,by simp,S,Subset.rfl,big,by simp⟩
  | @insert i I ni ih =>
    intro C cp
    obtain ⟨d,b,n,bp,step⟩ := ih C cp
    obtain ⟨D,B,N,Bp,more⟩ := h b bp
    refine ⟨max d D,B,max n N,Bp,?_⟩
    intro A L S hn g good big
    obtain ⟨F,fd,T,ts,tb,reg⟩ := step ((le_max_left ..).trans hn) g good big
    obtain ⟨M,f,gm,inj,ok,eq⟩ := rotate g i
    have sub : ∀ a ∈ T.image f, Fits M a := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ok _ (good _ (ts ha))
    rw [← card_image_of_injective T inj] at tb
    obtain ⟨G,gd,V,vt,vb,vreg⟩ := more ((le_max_right ..).trans hn) gm sub tb
    let U := T.filter fun a => f a ∈ V
    have ut : U ⊆ T := filter_subset ..
    have vu : V ⊆ U.image f := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (vt ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,ha⟩)
    refine ⟨Function.update F i G,?_,U,ut.trans ts,
      vb.trans (Nat.mul_le_mul_left _ ((card_le_card vu).trans card_image_le)),?_⟩
    · intro j
      by_cases e : j = i
      · rw [e,Function.update_self]
        exact gd.trans (le_max_right ..)
      rw [Function.update_of_ne e]
      exact (fd j).trans (le_max_left ..)
    intro a ha j hj
    rcases mem_insert.mp hj with e|l
    · rw [e,Function.update_self,← eq]
      exact vreg _ (mem_filter.mp ha).2
    rw [Function.update_of_ne (show j ≠ i from by
      intro e
      subst j
      exact ni l)]
    exact reg _ (ut ha) _ l

-- Adapted from CongressionalInsights. Count full records on the cubic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean#L8463-L8476
theorem sparse_hits {k : ℕ} (hk : 0 < k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram},
      N ≤ A.card → Energy.Planar A k L → avoidsHits L.T A.card K →
      (∀ a ∈ S, Fits L a) → C*S.card < A.card^5 := by
  obtain ⟨D,B,n,_,extract⟩ := free_collect (first_free hk) univ C cp
  obtain ⟨K,N,kp,sparse⟩ := full_regular D k B
  refine ⟨K,max n N,kp,?_⟩
  intro A L S hn g av good
  by_contra! big
  obtain ⟨F,fd,T,ts,tb,reg⟩ := extract ((le_max_left ..).trans hn) g good big
  exact tb.not_gt (sparse ((le_max_right ..).trans hn) (valid_all g)
    (capped_of_green g.cap) (valid_lines g) fd (fun _ ha => good _ (ts ha))
    (fun _ ha i => reg _ ha i (mem_univ i)) av)

end GreenRecords
end

/- # From dense cubes or economical partitions to a cubic through many records -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks

/-- At least n²/H complete input records lie on one cubic. -/
def richOn (T : Finset Triple) (n H : ℕ) :=
  ∃ G : Curve, G ≠ 0 ∧ G.totalDegree ≤ 3 ∧ n^2 ≤ H*(hits T G).card

lemma rich_of_failure {T : Finset Triple} {n K : ℕ} (a : ¬ avoidsHits T n K) :
    richOn T n K := by
  unfold avoidsHits at a
  push Not at a
  obtain ⟨G,ng,dg,many⟩ := a
  exact ⟨G,ng,dg,many.le⟩

theorem cubes_capture (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Planar A k L → A.card^5 ≤ C*L.cubes.card → richOn L.T A.card H := by
  obtain ⟨H,N,hp,few⟩ := sparse_hits hk C hc
  refine ⟨H,N,hp,?_⟩
  intro A L big o dense
  obtain ⟨S,le,good⟩ := diagrams_of_cubes L
  exact rich_of_failure fun av => (few big o av good).not_ge (dense.trans (Nat.mul_le_mul_left _ le))

theorem full_capture (k K C : ℕ) (hk : 0 < k) :
    ∃ d B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Planar A k L → A.card^2 ≤ C*L.T.card → economical A L K →
      ∃ F G : Curve, F ≠ 0 ∧ G ≠ 0 ∧ F.totalDegree ≤ d ∧ G.totalDegree ≤ d ∧
        ∃ R ⊆ L.T, A.card^2 ≤ B*R.card ∧
          ∀ t ∈ R, value F t.1=0 ∧ value G t.2.2=0 := by
  obtain ⟨B₀,N₀,m,hB,get⟩ := fans_rich k K C hk
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have il : i ≠ l := by simp [i,l]
  have jl : j ≠ l := by simp [j,l]
  have wide : k+3 ≤ Fintype.card (Fin (k+3)) := by simp
  obtain ⟨d₁,B₁,N₁,bp,E⟩ := free_endpoint _ k B₀ i j l ij il jl hk hB wide
  obtain ⟨d₂,B₂,N₂,bp',E'⟩ := free_endpoint _ k B₁ i j l ij il jl hk bp wide
  refine ⟨max d₁ d₂,B₂,N₀+N₁+N₂+1,bp',?_⟩
  intro A L large o dense partitions
  obtain ⟨U,V,S,r,f,e⟩ := get (by omega) o dense partitions
  obtain ⟨s,t,a,b⟩ := f.tables o
  have cap := capped_of_green o.cap
  obtain ⟨F,fd,T,sub,hT,fronts⟩ :=
    E (by omega) le_rfl cap a e
  obtain ⟨G,gd,R,sub',hR,backs⟩ :=
    E' (by omega) le_rfl cap (b.sub sub) hT
  have rs : R ⊆ S := sub'.trans sub
  have rn : R.Nonempty := by
    rw [← card_pos]
    by_contra! h
    rw [show R.card=0 by omega,mul_zero] at hR
    have : 0 < A.card := by omega
    exact (pow_pos this 2).not_ge hR
  obtain ⟨a,ha⟩ := rn
  refine ⟨F,G,regular_ne (fronts _ (sub' ha)),regular_ne (backs _ ha),
    fd.trans (le_max_left ..),gd.trans (le_max_right ..),R,rs.trans f.original,hR,?_⟩
  intro u hu
  simpa only [front,backPt,i,f.start u (rs hu)] using
    And.intro (fronts u (sub' hu)).1 (backs u hu).1

theorem full_transfer (k K C : ℕ) (hk : 0 < k) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Planar A k L → A.card^2 ≤ C*L.T.card → economical A L K →
        richOn L.T A.card H := by
  obtain ⟨d,C₁,N₁,_,ac⟩ := full_capture k K C hk
  obtain ⟨r,D,B,h⟩ := algebraic_rows k d hk
  obtain ⟨m,N₂,count⟩ := transition_rows k K C₁ (2*D*r)
  let Q := (2*C₁)^2
  let J := (4*Q*(8*Q*D)^2)^2*(2^(m^2)*B)
  obtain ⟨H₂,N₃,hp,small⟩ := sparse_hits hk (J+1) (Nat.succ_pos _)
  refine ⟨H₂,N₁+N₂+N₃+1,hp,?_⟩
  intro A L big o dense eco
  apply rich_of_failure
  intro av
  obtain ⟨F,G,nf,ng,fd,gd,R,rs,dr,fg⟩ :=
    ac (by omega) o dense eco
  obtain ⟨T,U,Y,ts,ys,mass,rich⟩ := count (by omega) o eco rs dr
  obtain ⟨M,E,rule⟩ := h o (ts.trans rs) ys (fun q hy => (rich q hy).1) F G nf ng fd gd
    (fun t ht => fg t (ts ht))
  have cubes : A.card^5 ≤ J*L.cubes.card :=
    rule_cubes o (ts.trans rs) (by omega) U ys mass rich rule
  obtain ⟨S,le,good⟩ := diagrams_of_cubes L
  have above := small (show N₃ ≤ A.card by omega) o av good
  exact above.not_ge (cubes.trans (Nat.mul_le_mul (Nat.le_succ _) le))

end GreenRecords
end

/- # Complete records with two controlled roles -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

lemma richOn.sub (h : richOn T n H) (s : T ⊆ U) : richOn U n H := by
  obtain ⟨G,ng,dg,many⟩ := h
  exact ⟨G,ng,dg,many.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ s)))⟩

lemma richOn.unspin (h : richOn (spin T) n H) : richOn T n H := by
  obtain ⟨G,ng,dg,many⟩ := h
  have sub : hits (spin T) G ⊆ spin (hits T G) := by
    intro t ht
    obtain ⟨g,i⟩ := mem_filter.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp g
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hu,i.2.2,i.1,i.2.1⟩)
  exact ⟨G,ng,dg,many.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans_eq (spin_card _)))⟩

lemma economical_active (o : Planar A k L) (ends : ∀ t ∈ L.T, t.1 ∈ X ∧ t.2.2 ∈ X)
    (u : bounded_crossings A X K) :
    economical A L (4*K^2) := by
  intro m hp le
  obtain ⟨U,hu⟩ := u m hp le
  obtain ⟨V,hv⟩ := u m hp le
  have sub : cells U V L.T ⊆ bundle A (touches X X U V) := by
    intro w hw
    obtain ⟨⟨x,y,z⟩,t,rfl⟩ := mem_image.mp hw
    obtain ⟨a,c⟩ := ends _ t
    have b : y ∈ L.B := (mem_product.mp (mem_product.mp (L.sub t)).2).1
    exact mem_bundle.mpr ⟨o.cols b,in_touches o U V t a c⟩
  refine ⟨U,V,(Nat.mul_le_mul_left _ (card_le_card sub)).trans ?_⟩
  rw [bundle_size,mul_sum]
  have e : 4*K^2*A.card^2=A.card*(4*K^2*A.card) := by ring
  rw [e]
  exact sum_le_card_nsmul _ _ _ (fun y _ => touches_size hu hv y)


theorem two_active (k C K : ℕ) (hk : 0 < k) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A X : Finset P} {L : Latin} {T : Finset Triple},
      N ≤ A.card → Planar A k L → T ⊆ L.T → A.card^2 ≤ C*T.card →
      bounded_crossings A X K → (∀ t ∈ T, t.1 ∈ X ∧ t.2.2 ∈ X) → richOn T A.card H := by
  obtain ⟨H,N,hp,h⟩ := full_transfer k (4*K^2) C hk
  refine ⟨H,N,hp,?_⟩
  intro A X L T big o sub dense bc ends
  exact h big (restrict_planar o sub) dense (economical_active (restrict_planar o sub) ends bc)

end GreenRecords
end

/- # Maintaining degree inside the supplied table -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

lemma scale_core (o : Planar A k L) (ws : W ⊆ A)
    (big : A.card^2 ≤ C*(internalRecords L.T W).card) :
    A.card ≤ C*W.card := by
  by_cases e : A.card = 0
  · omega
  have p := trim_planar o ws
  let R := trimTable L W
  have le : R.T.card ≤ W.card*A.card := by
    rw [← card_product]
    apply card_le_card_of_injOn tipsOf _ (tips_inj (L:=R) Subset.rfl)
    intro t ht
    have v := (p.valid _ ht).2.1
    exact mem_product.mpr ⟨(v 0).1,ws (v 2).1⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A.card by omega)
  rw [← sq,mul_assoc]
  exact big.trans (Nat.mul_le_mul_left _ le)

lemma active_cost (_o : Planar A k L) (sub : T ⊆ L.T)
    (s : X ⊆ W \ L.B) (d : core W T C) :
    W.card*X.card ≤ C*((T.filter fun t => t.1 ∈ X).card+
      (T.filter fun t => t.2.2 ∈ X).card) := by
  have cost := d _ (s.trans sdiff_subset)
  refine cost.trans (Nat.mul_le_mul_left _ (le_trans ?_ (card_union_le ..)))
  apply card_le_card
  intro t ht
  obtain ⟨a,b|b|b⟩ := mem_filter.mp ht
  · exact mem_union_left _ (mem_filter.mpr ⟨a,b⟩)
  · exact ((mem_sdiff.mp (s b)).2 (mem_product.mp (mem_product.mp (L.sub (sub a))).2).1).elim
  exact mem_union_right _ (mem_filter.mpr ⟨a,b⟩)

def coverage (C J : ℕ) := 4*(2*(2*C)*J)

lemma controlled_cost (o : Planar A k L) (ws : W ⊆ A)
    (big : A.card^2 ≤ (2*C)*(internalRecords L.T W).card)
    (d : core W (internalRecords L.T W) (2*C))
    (s : X ⊆ W \ L.B) (l : A.card ≤ coverage C J*X.card) :
    let T := internalRecords L.T W
    let B := 2*((2*C)*coverage C J*(2*C))
    A.card^2 ≤ B*(T.filter fun t => t.1 ∈ X).card ∨
    A.card^2 ≤ B*(T.filter fun t => t.2.2 ∈ X).card := by
  let T := internalRecords L.T W
  let B := (2*C)*coverage C J*(2*C)
  have f := scale_core o ws big
  have g := active_cost o (show T ⊆ L.T from filter_subset ..) s d
  have sum : A.card^2 ≤ B*((T.filter fun t => t.1 ∈ X).card+
      (T.filter fun t => t.2.2 ∈ X).card) := calc
    _ ≤ 2*C*W.card*(coverage C J*X.card) := by rw [sq];exact Nat.mul_le_mul f l
    _ = (2*C)*coverage C J*(W.card*X.card) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ g).trans (le_of_eq (by unfold B; ring))
  change A.card^2 ≤ (2*B)*(T.filter fun t => t.1 ∈ X).card ∨
    A.card^2 ≤ (2*B)*(T.filter fun t => t.2.2 ∈ X).card
  by_contra! h
  linarith only [h.1,h.2,sum]

end GreenRecords
end

/- # A cubic capturing many records from one controlled role -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

/-- Only the pivot is assumed controlled. The conclusion counts the original input rows in full. -/
theorem one_active (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A M : Finset P} {L : Latin} {T : Finset Triple},
      N ≤ A.card → Planar A k L → T ⊆ L.T → A.card^2 ≤ C*T.card →
      bounded_crossings A M J → M ⊆ A → (∀ t ∈ T, t.2.1 ∈ M) → richOn T A.card H := by
  obtain ⟨N,d,conc⟩ := pivot_concentration k (2*C) J hk (by positivity) hj
  let B := 2*((2*C)*coverage C J*(2*C))
  obtain ⟨H,N',hp,done⟩ := two_active k B (J+curveBound k d) hk
  refine ⟨H,max N N',hp,?_⟩
  intro A M L T large o sub dense bc ms piv
  obtain ⟨W,ws,big,c⟩ := find_core (restrict_planar o sub) dense
  let V := internalRecords T W
  have vt : V ⊆ T := filter_subset ..
  have vl := vt.trans sub
  have ends (t) (ht : t ∈ V) : t.1 ∈ W \ L.B ∧ t.2.2 ∈ W \ L.B := by
    obtain ⟨_,x,_,z⟩ := mem_filter.mp ht
    obtain ⟨a,u⟩ := mem_product.mp (L.sub (vl ht))
    exact ⟨mem_sdiff.mpr ⟨x,disjoint_left.mp o.one a⟩,
      mem_sdiff.mpr ⟨z,disjoint_left.mp o.three.symm (mem_product.mp u).2⟩⟩
  obtain ⟨F,nf,df,many⟩ :=
    conc ((le_max_left ..).trans large) o vl (fun _ h => piv _ (vt h)) ms ends big bc
  let X := (W \ L.B).filter fun x => value F x=0
  have xs : X ⊆ W \ L.B := filter_subset ..
  have cr := curve_partitions (capped_of_green o.cap) ((xs.trans sdiff_subset).trans ws)
    nf df (fun _ hx => (mem_filter.mp hx).2)
  have both := bc.union cr
  have h := controlled_cost (C:=C) (J:=J) (restrict_planar o sub) ws big c xs many
  have l := (le_max_right ..).trans large
  rcases h with first|last
  · let U := V.filter fun t => t.1 ∈ X
    have uv : U ⊆ V := filter_subset ..
    have mass : A.card^2 ≤ B*(spin U).card := by rw [spin_card];exact first
    apply richOn.sub _ (uv.trans vt)
    apply richOn.unspin
    apply done l (next_planar o) (spin_sub (uv.trans vl)) mass both
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    exact ⟨mem_union_left _ (piv _ (vt (uv ht))),mem_union_right _ (mem_filter.mp ht).2⟩
  let U := V.filter fun t => t.2.2 ∈ X
  have uv : U ⊆ V := filter_subset ..
  have mass : A.card^2 ≤ B*(spin (spin U)).card := by rw [spin_card,spin_card];exact last
  apply richOn.sub _ (uv.trans vt)
  apply richOn.unspin
  apply richOn.unspin
  apply done l (next_planar (next_planar o)) (spin_sub (spin_sub (uv.trans vl))) mass both
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  exact ⟨mem_union_right _ (mem_filter.mp ht).2,mem_union_left _ (piv _ (vt (uv ht)))⟩

end GreenRecords
end

/- # The plane curve intersection bound, from the LTS proof for Erdős 101 -/

namespace GreenRecords

-- The next section is the existing BZ proof, including all its lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1.H2.lean#L4-L358 (via LTS Wiki)
open Polynomial

namespace BZ

def W (m : ℕ) (P : ℝ[X][X]) : Prop := ∀ i, P.coeff i ≠ 0 → (P.coeff i).natDegree + i ≤ m

theorem W_mono {a b : ℕ} (h : a ≤ b) {P : ℝ[X][X]} (hP : W a P) : W b P :=
  fun i hi => (hP i hi).trans h

theorem W_zero (m : ℕ) : W m 0 := fun i hi => absurd (by simp) hi

theorem W_add {m : ℕ} {P Q : ℝ[X][X]} (hP : W m P) (hQ : W m Q) : W m (P + Q) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : P.coeff i = 0
  · rw [h1, zero_add] at hi ⊢; exact hQ i hi
  by_cases h2 : Q.coeff i = 0
  · rw [h2, add_zero] at hi ⊢; exact hP i hi
  have h3 := natDegree_add_le (P.coeff i) (Q.coeff i)
  have h4 := hP i h1
  have h5 := hQ i h2
  omega

theorem W_sum {ι : Type} (s : Finset ι) (f : ι → ℝ[X][X]) (m : ℕ) (h : ∀ x ∈ s, W m (f x)) :
    W m (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact W_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem W_mul {a b : ℕ} {P Q : ℝ[X][X]} (hP : W a P) (hQ : W b Q) : W (a + b) (P * Q) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hij' : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have h1 := hP i (left_ne_zero_of_mul hne)
  have h2 := hQ j (right_ne_zero_of_mul hne)
  have hb : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (P.coeff x.1 * Q.coeff x.2).natDegree ≤ a + b - k := by
    rintro ⟨i', j'⟩ hx
    have hx' : i' + j' = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    simp only
    by_cases hz : P.coeff i' * Q.coeff j' = 0
    · rw [hz]; simp
    have h1' := hP i' (left_ne_zero_of_mul hz)
    have h2' := hQ j' (right_ne_zero_of_mul hz)
    have h3 := natDegree_mul_le (p := P.coeff i') (q := Q.coeff j')
    omega
  have hs := natDegree_sum_le_of_forall_le (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => P.coeff x.1 * Q.coeff x.2) hb
  omega

theorem W_CC (c : ℝ) : W 0 (C (C c)) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem W_CX : W 1 (C X : ℝ[X][X]) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem W_X : W 1 (X : ℝ[X][X]) := by
  intro i hi
  rw [coeff_X] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem W_pow {a : ℕ} {P : ℝ[X][X]} (hP : W a P) (k : ℕ) : W (a * k) (P ^ k) := by
  induction k with
  | zero => simpa using W_CC 1
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact W_mul ih hP

theorem W_natDegree {m : ℕ} {P : ℝ[X][X]} (hP : W m P) : P.natDegree ≤ m := by
  by_cases h : P = 0
  · subst h; simp
  · have := hP P.natDegree (by simpa using h)
    omega

theorem det_natDegree_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ[X]) (r c : Fin N → ℕ)
    (h : ∀ i j, M i j = 0 ∨ (M i j).natDegree + r i ≤ c j) :
    M.det.natDegree ≤ ∑ j, c j - ∑ i, r i := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  by_cases hz : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := hz
    have : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [this]; simp
  · have hz' : ∀ i, M (σ i) i ≠ 0 := fun i hi => hz ⟨i, hi⟩
    have h1 : (∏ i, M (σ i) i).natDegree ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
    have h2 : ∑ i, (M (σ i) i).natDegree + ∑ i, r (σ i) ≤ ∑ i, c i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => (h (σ i) i).resolve_left (hz' i))
    have h3 : ∑ i, r (σ i) = ∑ i, r i := Equiv.sum_comp σ r
    have h4 : (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree ≤ (∏ i, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
    omega

theorem res_natDegree_le (P Q : ℝ[X][X]) (m n : ℕ) (hP : W m P) (hQ : W n Q) :
    (resultant P Q).natDegree ≤ m * n := by
  have hm := W_natDegree hP
  have hn := W_natDegree hQ
  have key := det_natDegree_le (sylvester P Q P.natDegree Q.natDegree) (fun i => (i : ℕ))
    (fun j => j.addCases (fun j₁ : Fin P.natDegree => n + (j₁ : ℕ))
      (fun j₁ : Fin Q.natDegree => m + (j₁ : ℕ))) (by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs with hmem
      · by_cases h0 : Q.coeff (i - j₁) = 0
        · left; exact h0
        · right
          have := hQ _ h0
          have := hmem.1
          omega
      · left; rfl
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs with hmem
      · by_cases h0 : P.coeff (i - j₁) = 0
        · left; exact h0
        · right
          have := hP _ h0
          have := hmem.1
          omega
      · left; rfl)
  have hres : resultant P Q = (sylvester P Q P.natDegree Q.natDegree).det := rfl
  rw [hres]
  refine key.trans ?_
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hn
  generalize P.natDegree = dP at *
  generalize Q.natDegree = dQ at *
  subst hu hv
  have : dP * (dQ + v) + dQ * (dP + u) ≤ dQ * dP + (dP + u) * (dQ + v) := by nlinarith [Nat.zero_le (u * v)]
  omega

noncomputable def gv (l : ℝ) : Fin 2 → ℝ[X][X] := ![C X + C (C (-l)) * X, X]

noncomputable def phi (l : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X][X] := MvPolynomial.aeval (gv l)

noncomputable def psi (l : ℝ) : ℝ[X][X] →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1))
    (MvPolynomial.X 1)

noncomputable def ev (t b : ℝ) : ℝ[X][X] →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom t) b

theorem phi_C (l r : ℝ) : phi l (MvPolynomial.C r) = C (C r) := by
  simp [phi]

theorem phi_X0 (l : ℝ) : phi l (MvPolynomial.X 0) = C X + C (C (-l)) * X := by
  simp [phi, gv]

theorem phi_X1 (l : ℝ) : phi l (MvPolynomial.X 1) = X := by
  simp [phi, gv]

theorem psi_phi (l : ℝ) (F : MvPolynomial (Fin 2) ℝ) : psi l (phi l F) = F := by
  have h : (psi l).comp (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.coe_coe, phi_C, RingHom.id_apply]
      simp [psi]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
        show psi l (phi l (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [phi_X0]
        simp [psi]
      · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
        show psi l (phi l (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [phi_X1]
        simp [psi]
  exact congrArg (fun f => f F) h

theorem phi_psi (l : ℝ) (P : ℝ[X][X]) : phi l (psi l P) = P := by
  have h : (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]).comp (psi l) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      have h2 : ((phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]).comp (psi l)).comp C = (RingHom.id _).comp C := by
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
          simp [psi]
        · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
          simp [psi, phi_X0, phi_X1]
          ring
      exact congrArg (fun f => f a) h2
    · simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply]
      simp [psi, phi_X1]
  exact congrArg (fun f => f P) h

theorem ev_phi (l : ℝ) (x : Fin 2 → ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    ev (x 0 + l * x 1) (x 1) (phi l F) = MvPolynomial.eval x F := by
  have h : (ev (x 0 + l * x 1) (x 1)).comp (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]) =
      MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.coe_coe, phi_C]
      simp [ev]
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        show ev (x 0 + l * x 1) (x 1) (phi l (MvPolynomial.X 0)) = MvPolynomial.eval x (MvPolynomial.X 0)
        rw [phi_X0]
        simp [ev]
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        show ev (x 0 + l * x 1) (x 1) (phi l (MvPolynomial.X 1)) = MvPolynomial.eval x (MvPolynomial.X 1)
        rw [phi_X1]
        simp [ev]
  exact congrArg (fun f => f F) h

theorem W_gv0 (l : ℝ) : W 1 (C X + C (C (-l)) * X) :=
  W_add W_CX (W_mul (W_CC _) W_X)

theorem W_phi (l : ℝ) (F : MvPolynomial (Fin 2) ℝ) : W F.totalDegree (phi l F) := by
  conv => rhs; rw [← MvPolynomial.support_sum_monomial_coeff F]
  rw [map_sum]
  apply W_sum
  intro d hd
  have hdeg := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
  have hmon : phi l (MvPolynomial.monomial d (MvPolynomial.coeff d F)) =
      C (C (MvPolynomial.coeff d F)) * ((C X + C (C (-l)) * X) ^ d 0 * X ^ d 1) := by
    rw [phi, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp [gv]
  rw [hmon]
  have := W_mul (W_CC (MvPolynomial.coeff d F)) (W_mul (W_pow (W_gv0 l) (d 0)) (W_pow W_X (d 1)))
  exact W_mono (by omega) this

theorem exists_dir (U : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ l : ℝ, ∀ p ∈ U, ∀ q ∈ U, p 0 + l * p 1 = q 0 + l * q 1 → p = q := by
  classical
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset
    ((U ×ˢ U).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  refine ⟨l, fun p hp q hq heq => ?_⟩
  by_contra hne
  have h1 : p 1 ≠ q 1 := by
    intro h1
    apply hne
    have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  apply hl
  rw [Finset.mem_image]
  refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  have h2 : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
  simp only
  rw [div_eq_iff h2]
  linarith

theorem ev_C (t b : ℝ) (r : ℝ[X]) : ev t b (C r) = r.eval t := by
  simp [ev]

theorem bezout (F G : MvPolynomial (Fin 2) ℝ) (hF : Irreducible F) (hG : G ≠ 0)
    (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (hU : ∀ p ∈ U, (MvPolynomial.eval) (fun j => p j) F = 0 ∧ (MvPolynomial.eval) (fun j => p j) G = 0)
    (hcard : F.totalDegree * G.totalDegree < U.card) : F ∣ G := by
  classical
  obtain ⟨l, hl⟩ := exists_dir U
  have hn : G.totalDegree ≠ 0 := by
    intro hn
    rw [hn, Nat.mul_zero] at hcard
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hn
    have h0 := (hU p hp).2
    rw [hc, MvPolynomial.eval_C] at h0
    rw [h0, map_zero] at hc
    exact hG hc
  set P := phi l F with hPdef
  set Q := phi l G with hQdef
  have WP : W F.totalDegree P := W_phi l F
  have WQ : W G.totalDegree Q := W_phi l G
  let T : Finset ℝ := U.image (fun p => p 0 + l * p 1)
  have hT : T.card = U.card := Finset.card_image_of_injOn (fun p hp q hq h => hl p hp q hq h)
  have hPev : ∀ p ∈ U, ev (p 0 + l * p 1) (p 1) P = 0 := by
    intro p hp
    rw [hPdef, ev_phi l (fun j => p j) F]
    exact (hU p hp).1
  have hQev : ∀ p ∈ U, ev (p 0 + l * p 1) (p 1) Q = 0 := by
    intro p hp
    rw [hQdef, ev_phi l (fun j => p j) G]
    exact (hU p hp).2
  have hle : F.totalDegree ≤ F.totalDegree * G.totalDegree :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
  let e : MvPolynomial (Fin 2) ℝ ≃+* ℝ[X][X] :=
    RingEquiv.ofRingHom (phi l : MvPolynomial (Fin 2) ℝ →+* ℝ[X][X]) (psi l)
      (RingHom.ext (fun x => phi_psi l x)) (RingHom.ext (fun x => psi_phi l x))
  have hPirr : Irreducible P := (MulEquiv.irreducible_iff e).mpr hF
  have hP0 : P ≠ 0 := hPirr.ne_zero
  by_cases hdP : P.natDegree = 0
  · exfalso
    have hPC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdP
    have hr0 : P.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hPC; exact hP0 hPC
    have hrdeg : (P.coeff 0).natDegree ≤ F.totalDegree := by
      have := WP 0 hr0; omega
    apply hr0
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have := hPev p hp
      rw [hPC, ev_C] at this
      exact this
    · omega
  · obtain ⟨p', q', -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
      (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hdP)
    have hR0 : resultant P Q P.natDegree Q.natDegree = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
      · intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        have h1 := congrArg (ev (p 0 + l * p 1) (p 1)) hpq
        rw [map_add, map_mul, map_mul, hPev p hp, hQev p hp, ev_C] at h1
        simpa using h1.symm
      · have := res_natDegree_le P Q _ _ WP WQ
        have h2 : resultant P Q = resultant P Q P.natDegree Q.natDegree := rfl
        rw [h2] at this
        omega
    have hinj : Function.Injective (algebraMap ℝ[X] (FractionRing ℝ[X])) :=
      IsFractionRing.injective _ _
    have hres : resultant (P.map (algebraMap ℝ[X] (FractionRing ℝ[X])))
        (Q.map (algebraMap ℝ[X] (FractionRing ℝ[X]))) = 0 := by
      show resultant (P.map (algebraMap ℝ[X] (FractionRing ℝ[X])))
        (Q.map (algebraMap ℝ[X] (FractionRing ℝ[X])))
        (P.map (algebraMap ℝ[X] (FractionRing ℝ[X]))).natDegree
        (Q.map (algebraMap ℝ[X] (FractionRing ℝ[X]))).natDegree = 0
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
        resultant_map_map, hR0, map_zero]
    have hnc := (resultant_eq_zero_iff.mp hres).2
    have hprim : P.IsPrimitive := hPirr.isPrimitive hdP
    have hirrK : Irreducible (P.map (algebraMap ℝ[X] (FractionRing ℝ[X]))) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map).mp hPirr
    have hdvdK := hirrK.dvd_iff_not_isCoprime.mpr hnc
    obtain ⟨S, hS⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map hdvdK
    refine ⟨psi l S, ?_⟩
    have := congrArg (psi l) hS
    rw [map_mul, hPdef, hQdef, psi_phi, psi_phi] at this
    exact this

end BZ

noncomputable section
open scoped Classical
open Finset OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenBlocks

def euclid (x : P) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (atPt x)

lemma euclid_inj : Function.Injective euclid := by
  intro x y e
  exact Prod.ext (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e)
    (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e)

lemma bezout {F G : Curve} {U : Finset P} (ir : Irreducible F) (nd : ¬ F ∣ G)
    (f : ∀ p ∈ U, value F p=0) (g : ∀ p ∈ U, value G p=0) :
    U.card ≤ F.totalDegree*G.totalDegree := by
  by_contra! h
  have ng : G ≠ 0 := by rintro rfl;exact nd (dvd_zero _)
  apply nd
  refine BZ.bezout F G ir ng (U.image euclid) ?_ (by rwa [card_image_of_injective _ euclid_inj])
  intro v hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  exact ⟨f _ hp,g _ hp⟩

end
end GreenRecords

/- # Few records lie entirely on a conic -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

lemma line_cost (cap : Capped A k) (nf : F ≠ 0) (df : F.totalDegree ≤ 1) :
    (zerosIn A F).card ≤ 2*k := by
  by_contra! h
  obtain ⟨b,hb⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  apply nf
  apply pencil_zero cap (show zerosIn A F ⊆ A from filter_subset ..) h df b
  intro z hz t
  obtain ⟨g,f⟩ := has_pencil b df
  have a : (specialize g z).eval 0=0 := by
    rw [f.at_point]
    simpa [GreenBlocks.ray] using (mem_filter.mp hb).2
  have c : (specialize g z).eval 1=0 := by
    rw [f.at_point]
    simpa [GreenBlocks.ray] using (mem_filter.mp hz).2
  have eq : specialize g z=0 := by
    by_contra ne
    have u : ({0,1}:Finset ℝ) ⊆ realZeros (specialize g z) := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact mem_realZeros ne a
      exact mem_realZeros ne c
    have l := (card_le_card u).trans ((zeros_bound _).trans (f.degree z))
    norm_num at l
  rw [← f.at_point,eq,Polynomial.eval_zero]

lemma conic_channel (o : Planar A k L) {x b z : P} (t : (x,b,z) ∈ L.T)
    (df : F.totalDegree ≤ 2) (h : hit F x b z) (r : ℝ) :
    value F (GreenBlocks.ray b z r) = 0 := by
  obtain ⟨u,e⟩ := of_leg o t
  have h0 : u ≠ 0 := by
    intro w
    rw [w] at e
    exact (fan_data o t).2.2.2.1 (by simpa [GreenBlocks.ray] using e)
  have h1 : u - 1 ≠ 0 := by
    intro w
    rw [sub_eq_zero.mp w] at e
    have n : x ≠ z := (o.valid _ t).1.ne (show (0:Fin 3) ≠ 2 by decide)
    exact n (by simpa [GreenBlocks.ray] using e)
  have a := h.1
  rw [e,conic_value df h.2.1 h.2.2] at a
  have bz := (mul_eq_zero.mp a).resolve_right (div_ne_zero (mul_ne_zero h0 h1) two_ne_zero)
  rw [conic_value df h.2.1 h.2.2,bz,zero_mul]

lemma conic_cost (o : Planar A k L) (sub : T ⊆ L.T)
    (nf : F ≠ 0) (df : F.totalDegree ≤ 2) : (hits T F).card ≤ A.card*(3*k) := by
  have a (t) (ht : t ∈ hits T F) := sub (mem_filter.mp ht).1
  apply part_le (f:=fun t => t.2.1) (fun t ht => (valid_all o (a _ ht)).2.1)
  intro b _
  obtain ⟨g,h⟩ := has_pencil b df
  refine le_trans ?_ (component_small (capped_of_green o.cap) nf df h)
  apply card_le_card_of_injOn (fun t : Triple => t.2.2)
  · intro t ht
    obtain ⟨c,e⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(valid_all o (a _ c)).2.2,Polynomial.funext fun r => ?_⟩
    rw [h.at_point,Polynomial.eval_zero,← e]
    exact conic_channel o (a t c) df (mem_filter.mp c).2 r
  intro t ht u hu e
  obtain ⟨c,f⟩ := mem_filter.mp ht
  obtain ⟨g,l⟩ := mem_filter.mp hu
  have y : t.2.1=u.2.1 := f.trans l.symm
  have k : (t.1,t.2.1,t.2.2) ∈ L.T := a t c
  change t.2.2=u.2.2 at e
  rw [y,e] at k
  exact Prod.ext (L.yz _ _ _ _ k (a _ g)) (Prod.ext y e)

end GreenRecords
end

/- # A cubic containing many triples is irreducible of degree three -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect
open MvPolynomial

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

lemma degree_pos (nf : F ≠ 0) (nu : ¬IsUnit F) : 0 < F.totalDegree := by
  by_contra! h
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have nz : coeff 0 F ≠ 0 := by intro z;rw [z,map_zero] at e;exact nf e
  apply nu
  rw [e]
  exact (isUnit_iff_ne_zero.mpr nz).map _

lemma product_cost (o : Planar A k L) (sub : T ⊆ L.T)
    (nf : F ≠ 0) (ng : G ≠ 0) (df : F.totalDegree ≤ 1) (dg : G.totalDegree ≤ 2) :
    (hits T (F*G)).card ≤ A.card*(9*k) := by
  have union : hits T (F*G) ⊆ incident T (zerosIn A F) ∪ hits T G := by
    intro t ht
    obtain ⟨a,x,y,z⟩ := mem_filter.mp ht
    obtain ⟨m,n,l⟩ := valid_all o (sub a)
    have e (p) (hp : p ∈ A) (zero : value (F*G) p=0) :
        p ∈ zerosIn A F ∨ value G p=0 := by
      unfold value at zero
      rw [map_mul] at zero
      exact (mul_eq_zero.mp zero).imp_left fun w => mem_filter.mpr ⟨hp,w⟩
    rcases e _ m x with hx|hx
    · exact mem_union_left _ (mem_filter.mpr ⟨a,.inl hx⟩)
    rcases e _ n y with hy|hy
    · exact mem_union_left _ (mem_filter.mpr ⟨a,.inr (.inl hy)⟩)
    rcases e _ l z with hz|hz
    · exact mem_union_left _ (mem_filter.mpr ⟨a,.inr (.inr hz)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,hx,hy,hz⟩)
  have b := (incident_count o sub _).trans
    (Nat.mul_le_mul_left _ (line_cost (capped_of_green o.cap) nf df))
  exact (card_le_card union).trans ((card_union_le ..).trans
    ((Nat.add_le_add b (conic_cost o sub ng dg)).trans (le_of_eq (by ring))))

def trueCubic (F : Curve) := Irreducible F ∧ F.totalDegree = 3

lemma true_of_rich (o : Planar A k L) (sub : T ⊆ L.T) (nf : F ≠ 0)
    (df : F.totalDegree ≤ 3) (rich : A.card*(9*k) < (hits T F).card) :
    trueCubic F := by
  have eq : F.totalDegree=3 := by
    by_contra h
    exact rich.not_ge ((conic_cost o sub nf (by omega)).trans
      (Nat.mul_le_mul_left _ (by omega)))
  refine ⟨irreducible_iff.mpr ⟨?_,?_⟩,eq⟩
  · intro u
    obtain ⟨t,ht⟩ := card_pos.mp ((Nat.zero_le _).trans_lt rich)
    have n : value F t.1 ≠ 0 := (u.map ((MvPolynomial.eval) (atPt t.1))).ne_zero
    exact n (mem_filter.mp ht).2.1
  intro G H e
  subst F
  have ng := left_ne_zero_of_mul nf
  have nh := right_ne_zero_of_mul nf
  rw [totalDegree_mul_of_isDomain ng nh] at eq
  by_contra! u
  have a := degree_pos ng u.1
  have b := degree_pos nh u.2
  apply rich.not_ge
  by_cases s : G.totalDegree ≤ 1
  · exact product_cost o sub ng nh s (by omega)
  rw [mul_comm G H]
  exact product_cost o sub nh ng (by omega) (by omega)

lemma richOn.exact_degree (o : Planar A k L) (sub : T ⊆ L.T)
    (big : H*(9*k) < A.card) (h : richOn T A.card H) :
    ∃ F, trueCubic F ∧ A.card^2 ≤ H*(hits T F).card := by
  obtain ⟨F,nf,df,many⟩ := h
  refine ⟨F,true_of_rich o sub nf df ?_,many⟩
  by_contra! small
  have e := many.trans (Nat.mul_le_mul_left _ small)
  have f := Nat.mul_lt_mul_of_pos_left big (show 0 < A.card by omega)
  nlinarith only [e,f]

end GreenRecords
end

/- # Cubic concentration on records meeting a controlled support in any role -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

/-- The subtable chosen in the conclusion still meets the controlled set. -/
theorem full_incident (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A X : Finset P} {L : Latin} {T : Finset Triple},
      N ≤ A.card → Planar A k L → T ⊆ L.T → A.card^2 ≤ C*(incident T X).card →
      bounded_crossings A X J → X ⊆ A → richOn (incident T X) A.card H := by
  obtain ⟨H,N,hp,h⟩ := one_active k (3*C) J hk (by positivity) hj
  refine ⟨H,N,hp,?_⟩
  intro A X L T big o sub dense bc xs
  let R := incident T X
  have rs : R ⊆ L.T := (filter_subset ..).trans sub
  have eq : incident R X=R := filter_true_of_mem fun _ hw => (mem_filter.mp hw).2
  have le := GreenRect.covered R X
  rw [eq] at le
  have any : A.card^2 ≤ 3*C*(palette R X).card ∨
      A.card^2 ≤ 3*C*(palette (spin R) X).card ∨
      A.card^2 ≤ 3*C*(palette (spin (spin R)) X).card := by
    by_contra! a
    linarith only [a.1,a.2.1,a.2.2,show A.card^2 ≤ C*R.card from dense,Nat.mul_le_mul_left C le]
  rcases any with u|u|u
  · exact (h big o ((filter_subset ..).trans rs) u bc xs (fun _ m =>
      (mem_filter.mp m).2)).sub (filter_subset ..)
  · apply richOn.unspin
    exact (h big (next_planar o) ((filter_subset ..).trans (spin_sub rs)) u bc xs (fun _ m =>
      (mem_filter.mp m).2)).sub (filter_subset ..)
  apply richOn.unspin
  apply richOn.unspin
  exact (h big (next_planar (next_planar o)) ((filter_subset ..).trans (spin_sub (spin_sub rs)))
    u bc xs (fun _ m => (mem_filter.mp m).2)).sub (filter_subset ..)

lemma hit_intersection (o : Planar A k L) (sub : T ⊆ L.T) (ir : Irreducible G)
    (nd : ¬ G ∣ F) :
    (hits (incident T (zerosIn A F)) G).card ≤ 3*A.card*(G.totalDegree*F.totalDegree) := by
  let X := zerosIn (zerosIn A F) G
  have le : X.card ≤ G.totalDegree*F.totalDegree :=
    bezout ir nd (fun _ h => (mem_filter.mp h).2)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
  apply le_trans _ ((incident_count o sub X).trans (Nat.mul_le_mul_left _ le))
  apply card_le_card
  intro t ht
  obtain ⟨a,x,y,z⟩ := mem_filter.mp ht
  obtain ⟨g,b|b|b⟩ := mem_filter.mp a
  · exact mem_filter.mpr ⟨g,.inl (mem_filter.mpr ⟨b,x⟩)⟩
  · exact mem_filter.mpr ⟨g,.inr (.inl (mem_filter.mpr ⟨b,y⟩))⟩
  exact mem_filter.mpr ⟨g,.inr (.inr (mem_filter.mpr ⟨b,z⟩))⟩

end GreenRecords
end

/- # Uniform removal outside the irreducible cubic factors of a prescribed curve -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

/-- Dense contact with a specified curve forces complete records on one of its cubic factors. -/
theorem factor_capture (k C d : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A : Finset P} {L : Latin} {T : Finset Triple} {F : Curve},
      N ≤ A.card → Planar A k L → T ⊆ L.T → F ≠ 0 → F.totalDegree ≤ d →
      A.card^2 ≤ C*(incident T (zerosIn A F)).card →
      ∃ G, trueCubic G ∧ G ∣ F ∧ A.card^2 ≤ H*(hits T G).card := by
  obtain ⟨H,N,hp,h⟩ := full_incident k C (curveBound k d+1) hk hc (Nat.succ_pos _)
  refine ⟨H,N+H*(9*k)+H*(9*d)+1,hp,?_⟩
  intro A L T F big o sub nf df many
  have xs : zerosIn A F ⊆ A := filter_subset ..
  have bc := curve_partitions (capped_of_green o.cap) xs nf df (fun _ hw => (mem_filter.mp hw).2)
  have v := h (by omega) o sub many (bc.mono Subset.rfl (Nat.le_succ _)) xs
  have vs : incident T (zerosIn A F) ⊆ T := filter_subset ..
  obtain ⟨G,ir,r⟩ := v.exact_degree o (vs.trans sub) (by omega)
  refine ⟨G,ir,?_,r.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ vs)))⟩
  by_contra nd
  have cost := hit_intersection o sub ir.1 nd
  rw [ir.2] at cost
  have a := r.trans (Nat.mul_le_mul_left _ (cost.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 df))))
  have b := Nat.mul_lt_mul_of_pos_left (show H*(9*d) < A.card by omega)
    (show 0 < A.card by omega)
  nlinarith only [a,b]

def apart (F : Curve) (t : Triple) :=
  ¬ ∃ G, trueCubic G ∧ G ∣ F ∧ hit G t.1 t.2.1 t.2.2

def missed (T : Finset Triple) (F : Curve) :=
  T.filter (apart F)

/-- All but a subquadratic number of records touching F are internal to
a single irreducible cubic factor of F, with the factor allowed to depend on the record. -/
theorem factor_removal (k C d : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {L : Latin} {T : Finset Triple} {F : Curve},
      N ≤ A.card → Planar A k L → T ⊆ L.T → F ≠ 0 → F.totalDegree ≤ d →
      C*(incident (missed T F) (zerosIn A F)).card < A.card^2 := by
  obtain ⟨H,N,_,h⟩ := factor_capture k C d hk hc
  refine ⟨N+1,?_⟩
  intro A L T F big o sub nf df
  by_contra! many
  have s : missed T F ⊆ T := filter_subset ..
  obtain ⟨G,ir,dv,m⟩ := h (by omega) o (s.trans sub) nf df many
  obtain ⟨t,ht⟩ := dense_nonempty (by omega) m
  obtain ⟨a,b⟩ := mem_filter.mp ht
  exact (mem_filter.mp a).2 ⟨G,ir,dv,b⟩

lemma hit_dvd {p q r : P} (d : G ∣ F) (h : hit G p q r) : hit F p q r := by
  obtain ⟨V,rfl⟩ := d
  have e (x) (hx : value G x=0) : value (G*V) x=0 := by
    unfold value at *
    rw [map_mul,hx,zero_mul]
  exact ⟨e _ h.1,e _ h.2.1,e _ h.2.2⟩

/-- A record entering and leaving the zero set is always exceptional. -/
lemma crosses_few {T : Finset Triple} (A : Finset P) (F : Curve) :
    incident T (zerosIn A F) \ hits T F ⊆ incident (missed T F) (zerosIn A F) := by
  intro t ht
  obtain ⟨a,b⟩ := mem_sdiff.mp ht
  obtain ⟨u,v⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨u,?_⟩,v⟩
  rintro ⟨G,_,dv,h⟩
  exact b (mem_filter.mpr ⟨u,hit_dvd dv h⟩)

end GreenRecords
end

/- # Passing from arbitrary selected triples to a disjoint-role table -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect
open GreenBlocks.Roles

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

/-- Arbitrary selected ordered triples of distinct collinear points.
Several witnesses for one ordered pair are allowed. -/
def triples (A : Finset P) (T : Finset Triple) :=
  ∀ t ∈ T, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ,t.1,t.2.1]

lemma triples.sub (a : triples A T) (s : U ⊆ T) : triples A U :=
  fun _ h => a _ (s h)

lemma triples.of_table (o : Planar A k L) (s : T ⊆ L.T) : triples A T := by
  intro t ht
  obtain ⟨x,y,z⟩ := valid_all o (s ht)
  have f := (o.valid _ (s ht)).1
  exact ⟨x,y,z,f.ne (show (0:Fin 3) ≠ 1 by decide),f.ne (show (0:Fin 3) ≠ 2 by decide),
    f.ne (show (1:Fin 3) ≠ 2 by decide),o.col _ (s ht)⟩

lemma triples.leg (a : triples A T) {t : Triple} (h : t ∈ T) :
    validLeg A A A t (lineOf t) := by
  obtain ⟨x,y,z,s,e,f,v⟩ := a _ h
  exact ⟨x,y,z,x,z,s,e,f,left_mem_affineSpan_pair ..,right_mem_affineSpan_pair ..,
    v,affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) v e⟩

lemma triples.lines (cap : Green69.AtMostOnLine k A) (a : triples A T) :
    T.card ≤ (T.image lineOf).card*k^3 := by
  apply part_le_image
  intro t _
  let M := A.filter fun x => x ∈ lineOf t
  have b : M.card ≤ k := cap _ (filter_subset ..) (col_sub fun _ h => (mem_filter.mp h).2)
  have sub : part T lineOf (lineOf t) ⊆ M ×ˢ (M ×ˢ M) := by
    intro w hw
    obtain ⟨u,i⟩ := mem_filter.mp hw
    obtain ⟨x,y,z,_,_,_,_,_,q,r,s,_⟩ := a.leg u
    rw [i] at q r s
    exact mem_product.mpr ⟨mem_filter.mpr ⟨x,q⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨y,r⟩,mem_filter.mpr ⟨z,s⟩⟩⟩
  apply (card_le_card sub).trans
  rw [card_product,card_product,← mul_assoc,← sq,← pow_succ]
  exact Nat.pow_le_pow_left b 3

lemma select_latin {R : Finset Line} {t : Line → Triple} {c : Paint A}
    (cap : Green69.AtMostOnLine k A) (v : ∀ l ∈ R, validLeg A A A (t l) l)
    (paint : ∀ l ∈ R, goodColors A c (t l)) :
    ∃ L : Latin, Planar A k L ∧ L.T=R.image t ∧ L.T.card=R.card := by
  let T := R.image t
  let B := A.filter fun x => x ∈ A ∧ col A c x=0
  let C := A.filter fun x => col A c x=1
  let D := A.filter fun x => x ∈ A ∧ col A c x=2
  have sub : T ⊆ B ×ˢ (C ×ˢ D) := by
    intro w hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    obtain ⟨x,y,z,xa,za,_⟩ := v _ hl
    have e := paint _ hl
    simp only [goodColors,prescribed,decide_eq_true_eq] at e
    exact mem_product.mpr ⟨mem_filter.mpr ⟨x,xa,e.1⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨y,e.2.1⟩,mem_filter.mpr ⟨z,za,e.2.2⟩⟩⟩
  have a (x y z z' : P) (h : (x,y,z) ∈ T) (h' : (x,y,z') ∈ T) : z=z' := by
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    obtain ⟨m,hm,f⟩ := mem_image.mp h'
    have i := (leg_lines (v l hl)).1
    have j := (leg_lines (v m hm)).1
    rw [e] at i
    rw [f] at j
    have eq : l=m := i.symm.trans j
    rw [← eq] at f
    exact (Prod.mk.inj (Prod.mk.inj (e.symm.trans f)).2).2
  have b (x y y' z : P) (h : (x,y,z) ∈ T) (h' : (x,y',z) ∈ T) : y=y' := by
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    obtain ⟨m,hm,f⟩ := mem_image.mp h'
    have i := (leg_lines (v l hl)).2.1
    have j := (leg_lines (v m hm)).2.1
    rw [e] at i
    rw [f] at j
    have eq : l=m := i.symm.trans j
    rw [← eq] at f
    exact (Prod.mk.inj (Prod.mk.inj (e.symm.trans f)).2).1
  have d (x x' y z : P) (h : (x,y,z) ∈ T) (h' : (x',y,z) ∈ T) : x=x' := by
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    obtain ⟨m,hm,f⟩ := mem_image.mp h'
    have i := (leg_lines (v l hl)).2.2.1
    have j := (leg_lines (v m hm)).2.2.1
    rw [e] at i
    rw [f] at j
    have eq : l=m := i.symm.trans j
    rw [← eq] at f
    exact (Prod.mk.inj (e.symm.trans f)).1
  let L : Latin := ⟨B,C,D,T,sub,a,b,d⟩
  refine ⟨L,⟨cap,filter_subset ..,filter_subset ..,filter_subset ..,?_,?_,?_,?_⟩,
    rfl,?_⟩
  · exact disjoint_left.mpr fun _ h g => (show (0:ZMod 3) ≠ 1 by decide)
      ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp g).2)
  · exact disjoint_left.mpr fun _ h g => (show (0:ZMod 3) ≠ 2 by decide)
      ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp g).2.2)
  · exact disjoint_left.mpr fun _ h g => (show (1:ZMod 3) ≠ 2 by decide)
      ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2.2)
  · intro w hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    exact (leg_lines (v _ hl)).2.2.2
  apply card_image_of_injOn
  intro l hl m hm h
  have i := (leg_lines (v l hl)).1
  rw [h] at i
  exact i.symm.trans (leg_lines (v m hm)).1


def extraction (k : ℕ) := 27*k^3

theorem triples.extract (cap : Green69.AtMostOnLine k A) (a : triples A T) :
    ∃ L : Latin, Planar A k L ∧ L.T ⊆ T ∧ T.card ≤ extraction k*L.T.card := by
  have repr (l) (hl : l ∈ T.image lineOf) : ∃ t ∈ T, lineOf t=l := mem_image.mp hl
  choose! t ht h using repr
  have legs (l) (hl : l ∈ T.image lineOf) : validLeg A A A (t l) l :=
    by
      have v := a.leg (ht _ hl)
      rw [h l hl] at v
      exact v
  obtain ⟨c,size⟩ := choose_colors legs
  let R := (T.image lineOf).filter fun l => goodColors A c (t l)
  have sub : R ⊆ T.image lineOf := filter_subset ..
  obtain ⟨L,o,eq,sz⟩ := select_latin (R:=R) cap (fun _ hl => legs _ (sub hl))
    (c:=c) (fun _ hl => (mem_filter.mp hl).2)
  refine ⟨L,o,by rw [eq]; exact image_subset_iff.mpr (fun _ hu => ht _ (sub hu)),?_⟩
  rw [sz]
  exact (a.lines cap).trans ((Nat.mul_le_mul_right _ size).trans (le_of_eq (by unfold extraction R;ring)))

end GreenRecords
end

/- # Cubic factor removal and isolation for arbitrary selected triples -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

lemma incident_of_sub (s : U ⊆ incident T X) : incident U X=U :=
  filter_true_of_mem fun _ hw => (mem_filter.mp (s hw)).2

lemma extraction_pos (hk : 0 < k) : 0 < extraction k := by unfold extraction;positivity

/-- A positive fraction of any selected family touching a controlled set
is internal to one irreducible cubic. Multiplicities per pair are allowed. -/
theorem selected_capture (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A X : Finset P} {T : Finset Triple},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
      A.card^2 ≤ C*(incident T X).card → bounded_crossings A X J → X ⊆ A →
      ∃ F, trueCubic F ∧ A.card^2 ≤ H*(hits (incident T X) F).card := by
  obtain ⟨H,N,hp,h⟩ :=
    full_incident k (C*extraction k) J hk (Nat.mul_pos hc (extraction_pos hk)) hj
  refine ⟨H,N+H*(9*k)+1,hp,?_⟩
  intro A X T big cap a many bc xs
  obtain ⟨L,o,s,c⟩ := (a.sub (show incident T X ⊆ T from filter_subset ..)).extract cap
  have d : A.card^2 ≤ C*extraction k*(incident L.T X).card := by
    rw [incident_of_sub s,mul_assoc]
    exact many.trans (Nat.mul_le_mul_left _ c)
  have r := h (by omega) o Subset.rfl d bc xs
  rw [incident_of_sub s] at r
  obtain ⟨F,u,f⟩ := r.exact_degree o Subset.rfl (by omega)
  exact ⟨F,u,f.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ s)))⟩

/-- Uniform in the prescribed curve, in the chosen triples and their roles. -/
theorem selected_removal (k C d : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {T : Finset Triple} {F : Curve},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → F ≠ 0 → F.totalDegree ≤ d →
      C*(incident (missed T F) (zerosIn A F)).card < A.card^2 := by
  obtain ⟨N,h⟩ := factor_removal k (C*extraction k) d hk (Nat.mul_pos hc (extraction_pos hk))
  refine ⟨N,?_⟩
  intro A T F big cap a nf df
  have s : incident (missed T F) (zerosIn A F) ⊆ T := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨L,o,l,c⟩ := (a.sub s).extract cap
  have e : missed L.T F=L.T :=
    filter_true_of_mem fun _ hw => (mem_filter.mp (mem_filter.mp (l hw)).1).2
  have f := h big o Subset.rfl nf df
  rw [e,incident_of_sub l,mul_assoc] at f
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C c) f

theorem few_exits (k C d : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {T : Finset Triple} {F : Curve},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T → F ≠ 0 → F.totalDegree ≤ d →
      C*(incident T (zerosIn A F) \ hits T F).card < A.card^2 := by
  obtain ⟨N,h⟩ := selected_removal k C d hk hc
  refine ⟨N,?_⟩
  intro A T F big cap a nf df
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card (crosses_few (T:=T) A F)))
    (h big cap a nf df)

end GreenRecords
end

/- # Removing disjoint sets of marks on cubics -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

variable {Q : Finset (Finset P)} {B b : ℕ}

/-- Each part is a set of marks on an irreducible cubic. The parts will
be disjoint. The polynomial itself need not be unique in the definition. -/
structure Pieces (W : Finset P) (T : Finset Triple) (Q : Finset (Finset P))
    (n H : ℕ) : Prop where
  sites : ∀ X ∈ Q, X ⊆ W
  equations : ∀ X ∈ Q, ∃ F, trueCubic F ∧ ∀ x ∈ X, value F x=0
  many : ∀ X ∈ Q, n^2 ≤ H*(internalRecords T X).card
  disjoint : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → Disjoint X Y

def leftOver (T : Finset Triple) (Q : Finset (Finset P)) :=
  T \ Q.biUnion (internalRecords T)

def residue (T : Finset Triple) (X : Finset P) :=
  T \ incident T X

lemma residue_support (u : supported T W) (X : Finset P) :
    supported (residue T X) (W \ X) := by
  intro t ht
  obtain ⟨a,b⟩ := mem_sdiff.mp ht
  obtain ⟨x,y,z⟩ := u _ a
  exact ⟨mem_sdiff.mpr ⟨x,fun h => b (mem_filter.mpr ⟨a,.inl h⟩)⟩,
    mem_sdiff.mpr ⟨y,fun h => b (mem_filter.mpr ⟨a,.inr (.inl h)⟩)⟩,
    mem_sdiff.mpr ⟨z,fun h => b (mem_filter.mpr ⟨a,.inr (.inr h)⟩)⟩⟩

lemma pieces_insert (p : Pieces (W \ X) (residue T X) Q n H)
    (xw : X ⊆ W) (f : ∃ F, trueCubic F ∧ ∀ x ∈ X, value F x=0)
    (d : n^2 ≤ H*(internalRecords T X).card) :
    Pieces W T (insert X Q) n H := by
  have dj (Y) (h : Y ∈ Q) : Disjoint X Y :=
    disjoint_right.mpr fun _ hy => (mem_sdiff.mp (p.sites _ h hy)).2
  constructor
  · intro Y hy
    rcases mem_insert.mp hy with rfl|a
    · exact xw
    exact (p.sites _ a).trans sdiff_subset
  · intro Y hy
    rcases mem_insert.mp hy with rfl|a
    · exact f
    exact p.equations _ a
  · intro Y hy
    rcases mem_insert.mp hy with rfl|a
    · exact d
    exact (p.many _ a).trans (Nat.mul_le_mul_left _
      (card_le_card (filter_subset_filter _ sdiff_subset)))
  intro Y hy Z hz ne
  rcases mem_insert.mp hy with rfl|a
  · exact dj _ (mem_of_mem_insert_of_ne hz ne.symm)
  rcases mem_insert.mp hz with rfl|b
  · exact (dj _ a).symm
  exact p.disjoint _ a _ b ne

lemma residual_bound (T : Finset Triple) (X : Finset P) (Q : Finset (Finset P)) :
    (leftOver T (insert X Q)).card ≤ (leftOver (residue T X) Q).card +
      (incident T X \ internalRecords T X).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro t ht
  obtain ⟨a,b⟩ := mem_sdiff.mp ht
  by_cases v : t ∈ incident T X
  · exact mem_union_right _ (mem_sdiff.mpr ⟨v,fun h =>
      b (mem_biUnion.mpr ⟨X,mem_insert_self ..,h⟩)⟩)
  apply mem_union_left
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,v⟩,?_⟩
  intro g
  obtain ⟨Y,hy,m⟩ := mem_biUnion.mp g
  exact b (mem_biUnion.mpr ⟨Y,mem_insert_of_mem hy,mem_filter.mpr ⟨a,(mem_filter.mp m).2⟩⟩)

end GreenRecords
end

/- # Disjoint cubic pieces from capture and the bound on exits -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

variable {Q : Finset (Finset P)} {B b : ℕ}

lemma internal_eq (s : supported T W) (F : Curve) :
    internalRecords T (zerosIn W F)=hits T F := by
  ext t
  rw [internalRecords,GreenRecords.hits,mem_filter,mem_filter]
  constructor
  · rintro ⟨a,x,y,z⟩
    exact ⟨a,(mem_filter.mp x).2,(mem_filter.mp y).2,(mem_filter.mp z).2⟩
  rintro ⟨a,x,y,z⟩
  obtain ⟨p,q,r⟩ := s t a
  exact ⟨a,mem_filter.mpr ⟨p,x⟩,mem_filter.mpr ⟨q,y⟩,mem_filter.mpr ⟨r,z⟩⟩

lemma contact_at (s : W ⊆ A) (T : Finset Triple) (F : Curve) :
    incident T (zerosIn W F) ⊆ incident T (zerosIn A F) := by
  intro t ht
  have v : zerosIn W F ⊆ zerosIn A F := filter_subset_filter _ s
  obtain ⟨a,b⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨a,b.imp (fun g => v g) (Or.imp (fun g => v g) (fun g => v g))⟩

lemma residue_cost (T : Finset Triple) (X : Finset P) :
    (residue T X).card + (internalRecords T X).card ≤ T.card := by
  have s : internalRecords T X ⊆ incident T X := by
    intro t ht
    obtain ⟨a,x,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨a,.inl x⟩
  exact (Nat.add_le_add_left (card_le_card s) _).trans_eq
    (card_sdiff_add_card_eq_card (filter_subset ..))

lemma greedy_step (bp : 0 < B) (budget : H*T.card < (b+1)*A.card^2)
    (u : supported T W) (s : W ⊆ A)
    (exits : ∀ {R : Finset Triple}, R ⊆ T → ∀ {F : Curve}, trueCubic F →
      2*C*B*(incident R (zerosIn A F) \ hits R F).card ≤ A.card^2)
    (choose : ∀ R ⊆ T, A.card^2 ≤ 2*C*R.card → ∃ F, trueCubic F ∧ A.card^2 ≤ H*(hits R F).card) :
    ∃ Q : Finset (Finset P), Q.card ≤ b ∧ Pieces W T Q A.card H ∧
      2*C*B*(leftOver T Q).card < (B+b)*A.card^2 := by
  induction b generalizing T W <;> (
    by_cases large : A.card^2 ≤ 2*C*T.card
    case neg =>
      refine ⟨∅,by simp,⟨by simp,by simp,by simp,by simp⟩,?_⟩
      rw [show leftOver T ∅=T by simp [leftOver]]
      rw [mul_right_comm (2*C),mul_comm _ B]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge large) bp)
        (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    obtain ⟨F,ir,paid⟩ := choose T Subset.rfl large
    let X := zerosIn W F
    have eq : internalRecords T X=hits T F := internal_eq u F
    rw [← eq] at paid
    have fee := Nat.mul_le_mul_left H (residue_cost T X)
    have rs : residue T X ⊆ T := sdiff_subset
  )
  · nlinarith only [budget,paid,fee,Nat.zero_le (H*(residue T X).card)]
  next b ih =>
    have next : H*(residue T X).card < (b+1)*A.card^2 := by
      nlinarith only [budget,paid,fee]
    obtain ⟨Q,qn,p,cost⟩ := ih next (residue_support u X) (sdiff_subset.trans s)
      (fun r => exits (r.trans rs)) (fun R r => choose R (r.trans rs))
    have fix : ∃ G, trueCubic G ∧ ∀ x ∈ X, value G x=0 :=
      ⟨F,ir,fun _ a => (mem_filter.mp a).2⟩
    refine ⟨insert X Q,(card_insert_le ..).trans (Nat.succ_le_succ qn),
      pieces_insert p (filter_subset ..) fix paid,?_⟩
    have fine : 2*C*B*(incident T X \ internalRecords T X).card ≤ A.card^2 := by
      rw [eq]
      exact (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff
        (contact_at s T F) Subset.rfl))).trans (exits Subset.rfl ir)
    have l := Nat.mul_le_mul_left (2*C*B) (residual_bound T X Q)
    nlinarith only [l,cost,fine]

end GreenRecords
end

/- # A disjoint cubic decomposition with a prescribed error -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

variable {Q : Finset (Finset P)} {B b : ℕ}

lemma triples.support (a : triples A T) : supported T A := by
  intro t ht
  obtain ⟨p,q,r,_⟩ := a _ ht
  exact ⟨p,q,r⟩

lemma triples.bound (cap : Green69.AtMostOnLine k A) (a : triples A T) :
    T.card ≤ extraction k*A.card^2 := by
  obtain ⟨L,o,_,c⟩ := a.extract cap
  apply c.trans
  exact Nat.mul_le_mul_left _ (sup_count (L:=L) (G:=L.T) Subset.rfl (triples.of_table o Subset.rfl).support)

def partitioned (A : Finset P) (T : Finset Triple) (B C : ℕ) :=
  ∃ Q : Finset (Finset P), Q.card ≤ B ∧ Pieces A T Q A.card B ∧ C*(leftOver T Q).card < A.card^2

theorem decompose (k C H : ℕ) (hk : 0 < k) (hc : 0 < C) (hp : 0 < H) :
    ∃ B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {T : Finset Triple},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
      (∀ R ⊆ T, A.card^2 ≤ 2*C*R.card → ∃ F, trueCubic F ∧ A.card^2 ≤ H*(hits R F).card) →
      partitioned A T B C := by
  let B := H*extraction k
  have bp : 0 < B := Nat.mul_pos hp (extraction_pos hk)
  obtain ⟨N,h⟩ := few_exits k (2*C*B) 3 hk (by positivity)
  refine ⟨B,N+1,bp,?_⟩
  intro A T big cap a choose
  have budget : H*T.card < (B+1)*A.card^2 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (a.bound cap)) ?_
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (by omega) _)
  have ex {R} (r : R ⊆ T) {F} (ir : trueCubic F) :
      2*C*B*(incident R (zerosIn A F) \ hits R F).card ≤ A.card^2 :=
    (h (by omega) cap (a.sub r) ir.1.ne_zero ir.2.le).le
  obtain ⟨Q,qn,p,cost⟩ := greedy_step bp budget a.support Subset.rfl ex choose
  have hb : H ≤ B := Nat.le_mul_of_pos_right _ (extraction_pos hk)
  refine ⟨Q,qn,⟨p.sites,p.equations,?_,p.disjoint⟩,?_⟩
  · exact fun _ w => (p.many _ w).trans (Nat.mul_le_mul_right _ hb)
  apply lt_of_mul_lt_mul_left (a:=2*B) _ (by omega)
  nlinarith only [cost]

/-- Every collection of triples meeting a set of bounded crossing number
splits, up to o(n²) exceptions, into disjoint cubic parts of positive density. -/
theorem controlled_decomposition (k C J : ℕ) (hk : 0 < k) (hc : 0 < C) (hj : 0 < J) :
    ∃ B N : ℕ, 0 < B ∧ ∀ {A X : Finset P} {T : Finset Triple},
      N ≤ A.card → Green69.AtMostOnLine k A → triples A T →
      bounded_crossings A X J → X ⊆ A → partitioned A (incident T X) B C := by
  obtain ⟨H,N,hp,h⟩ := selected_capture k (2*C) J hk (by positivity) hj
  obtain ⟨B,M,bp,g⟩ := decompose k C H hk hc hp
  refine ⟨B,max N M,bp,?_⟩
  intro A X T big cap a cr xs
  apply g ((le_max_right ..).trans big) cap (a.sub (filter_subset ..))
  intro R rs d
  rw [← incident_of_sub rs] at d
  have sub : R ⊆ T := rs.trans (filter_subset ..)
  have f := h ((le_max_left ..).trans big) cap (a.sub sub) d cr xs
  rwa [incident_of_sub rs] at f

end GreenRecords
end

/- # From a linear cubic to a decomposition by disjoint cubic pieces -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

variable {Q : Finset (Finset P)} {B b : ℕ}

/-- Assuming Green, the original table has many complete records on one cubic.
Apply Green after taking a core, then apply the controlled incidence theorem. -/
theorem full_from_green (g : type_of% @Green69.green_69)
    (k C : ℕ) (hk : 0 < k) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {A : Finset P} {T : Finset Triple}, N ≤ A.card →
      Green69.AtMostOnLine k A → triples A T → A.card^2 ≤ C*T.card →
      ∃ F, trueCubic F ∧ A.card^2 ≤ H*(hits T F).card := by
  let E := 2*(C*extraction k)
  obtain ⟨B,h⟩ := from_capture g k E
  let D := E*B*E+1
  obtain ⟨H,N,hp,f⟩ := selected_capture k D (curveBound k 3+1) hk (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨H,N,hp,?_⟩
  intro A T big cap a dense
  obtain ⟨L,o,sub,c⟩ := a.extract cap
  have v : A.card^2 ≤ (C*extraction k)*L.T.card :=
    dense.trans ((Nat.mul_le_mul_left _ c).trans (mul_assoc ..).ge)
  obtain ⟨W,ws,d,r⟩ := find_core o v
  let R := internalRecords L.T W
  have rs : R ⊆ L.T := filter_subset ..
  have e : W.card^2 ≤ E*R.card := (Nat.pow_le_pow_left (card_le_card ws) _).trans d
  obtain ⟨X,xs,j,G,ng,dg,z⟩ := h (trim_planar o ws) e
  have le : R.card ≤ W.card^2 := sup_count rs (fun _ q => (mem_filter.mp q).2)
  have pay : W.card*X.card ≤ E*(incident R X).card := r X xs
  have many : A.card^2 ≤ D*(incident R X).card := calc
    _ ≤ E*W.card^2 := d.trans (Nat.mul_le_mul_left _ le)
    _ ≤ E*(W.card*(B*X.card)) := by rw [sq];gcongr
    _ = E*B*(W.card*X.card) := by ring
    _ ≤ E*B*(E*(incident R X).card) := Nat.mul_le_mul_left _ pay
    _ ≤ _ := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have bc := curve_partitions (capped_of_green cap) (xs.trans ws) ng dg z
  obtain ⟨F,u,s⟩ := f big cap (a.sub (rs.trans sub)) many (bc.mono Subset.rfl (Nat.le_succ _)) (xs.trans ws)
  have st : incident R X ⊆ T := (filter_subset ..).trans (rs.trans sub)
  exact ⟨F,u,s.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ st)))⟩

def decompositionCase : Prop :=
  ∀ k C : ℕ, 0 < k → 0 < C → ∃ B N : ℕ, 0 < B ∧ ∀ (A : Finset P) (T : Finset Triple),
    N ≤ A.card → Green69.AtMostOnLine k A → triples A T → partitioned A T B C

theorem decomposition_from_green (g : type_of% @Green69.green_69) : decompositionCase := by
  intro k C hk hc
  obtain ⟨H,N,hp,h⟩ := full_from_green g k (2*C) hk
  obtain ⟨B,M,bp,f⟩ := decompose k C H hk hc hp
  refine ⟨B,max N M,bp,?_⟩
  intro A T big cap a
  exact f ((le_max_right ..).trans big) cap a fun _ s => h ((le_max_left ..).trans big)
    cap (a.sub s)

end GreenRecords
end

/- # The full decomposition statement is equivalent to Green 69 -/

noncomputable section
open scoped Classical
open Finset

namespace GreenRecords

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open OrchardRoots.Energy (Planar lineOf onLine Line)
open GreenBlocks
open GreenFreeze
open GreenSweep GreenRect

variable {A M X W : Finset P} {k n C J H K : ℕ} {L : Latin} {T U : Finset Triple}

variable {d : ℕ} {F G : Curve}

variable {Q : Finset (Finset P)} {B b : ℕ}

lemma part_size (p : Pieces A T Q A.card B)
    (s : T ⊆ L.T) (hx : X ∈ Q) (pos : 0 < A.card) :
    A.card ≤ B*X.card := by
  have up : (internalRecords T X).card ≤ X.card^2 :=
    sup_count ((filter_subset ..).trans s) (fun _ q => (mem_filter.mp q).2)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← sq]
  apply ((p.many _ hx).trans (Nat.mul_le_mul_left _ up)).trans
  rw [sq,mul_left_comm]
  exact Nat.mul_le_mul_right _ (card_le_card (p.sites _ hx))

theorem crossing_from_decomposition (r : decompositionCase) : crossingCase := by
  intro k C hk hc
  obtain ⟨B,N,bp,h⟩ := r k C hk hc
  let D := N+B+curveBound k 3+1
  refine ⟨D,?_⟩
  intro A L o _ dense _ _
  by_cases large : N+1 ≤ A.card
  · obtain ⟨Q,_,p,e⟩ := h A L.T (by omega) o.cap (triples.of_table o Subset.rfl)
    have ne : Q.Nonempty := by
      by_contra v
      rw [not_nonempty_iff_eq_empty.mp v,show leftOver L.T ∅=L.T by simp [leftOver]] at e
      exact e.not_ge dense
    obtain ⟨X,hx⟩ := ne
    obtain ⟨F,u,z⟩ := p.equations _ hx
    refine ⟨X,p.sites _ hx,(part_size p (L:=L) Subset.rfl hx (by omega)).trans
      (Nat.mul_le_mul_right _ (by unfold D;omega)),?_⟩
    have a := curve_partitions (capped_of_green o.cap) (p.sites X hx) u.1.ne_zero u.2.le z
    exact a.mono Subset.rfl (by unfold D;omega)
  exact ⟨A,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    bounded_small _ (by unfold D;omega)⟩

/-- An equivalence with the exact formal conjecture. The disjoint
decomposition for unrestricted triples is an open assertion. -/
theorem decomposition_equivalent : decompositionCase ↔ (type_of% @Green69.green_69) :=
  ⟨fun r => crossing_equivalent.mp (crossing_from_decomposition r),decomposition_from_green⟩


end GreenRecords
end
