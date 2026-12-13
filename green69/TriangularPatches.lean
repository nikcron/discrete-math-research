import ArrangementFaces

/-! # Triangular patches force an irreducible cubic

Near a flag with no defect in radius 12h+4 we construct a rectangle
of h by h ordered collinear triples. The two local translations commute.
The lines of its three families are indexed by j, i-j and i, and each
family has distinct marks. Applying the scalar label theorem to this
patch yields a true cubic carrying at least h^2/B complete records.
B and the lower threshold for h depend only on the line cap.

See GreenNear.Scene.grid_entry, valid.rule and patch_cubic. Related
triangular grids occur in Sections 4 and 5 of Green and Tao, On Sets
Defining Few Ordinary Lines. We use a high-density additive label test
inside each patch.
-/

/- # Translations in a defect-free region -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

/-- Three straight steps. Their local translation relations follow from
the face and vertex relations without specifying coordinates of a grid. -/
def Astep (X : Scene) (d : Flag) := X.R (X.R (X.R (X.T d)))
def Bstep (X : Scene) (d : Flag) := X.R (X.R (X.T (X.R d)))
def Cstep (X : Scene) (d : Flag) := X.R (X.T (X.R (X.R d)))

lemma A_ok (a : d ∈ X.flags) : X.Astep d ∈ X.flags := turn (turn (turn (across a)))
lemma B_ok (a : d ∈ X.flags) : X.Bstep d ∈ X.flags := turn (turn (across (turn a)))
lemma C_ok (a : d ∈ X.flags) : X.Cstep d ∈ X.flags := turn (across (turn (turn a)))

lemma A_inj (X : Scene) : Set.InjOn X.Astep (↑X.flags : Set Flag) := by
  intro d a e b l
  exact X.T_inj a b (X.R_inj (across a) (across b)
    (X.R_inj (turn (across a)) (turn (across b))
      (X.R_inj (turn (turn (across a))) (turn (turn (across b))) l)))

lemma C_inj (X : Scene) : Set.InjOn X.Cstep (↑X.flags : Set Flag) := by
  intro d a e b l
  exact X.R_inj a b (X.R_inj (turn a) (turn b) (X.T_inj (turn (turn a)) (turn (turn b))
    (X.R_inj (across (turn (turn a))) (across (turn (turn b))) l)))

lemma clean.goA (a : X.clean (n+4) d) : X.clean n (X.Astep d) := a.rev.rot.rot.rot
lemma clean.goB (a : X.clean (n+4) d) : X.clean n (X.Bstep d) := a.rot.rev.rot.rot
lemma clean.goC (a : X.clean (n+4) d) : X.clean n (X.Cstep d) := a.rot.rot.rev.rot

lemma triangle (a : X.clean (n+1) d) : X.R (X.T (X.R (X.T (X.R d))))=X.T d := by
  have t := a.rev.safe.2.2
  unfold cycles F at t
  rwa [twice a.1] at t

lemma AC (a : X.clean (n+2) d) : X.Astep (X.Cstep d)=X.Bstep d :=
  congrArg X.R (congrArg X.R (triangle a.rot))

lemma CA (a : X.clean (n+2) d) : X.Cstep (X.Astep d)=X.Bstep d := by
  have t := triangle (a.weaken (show 1 ≤ n+2 by omega))
  have g : X.R (X.R (X.Astep d))=X.T (X.R (X.T (X.R d))) := by
    apply X.R_inj (turn (turn (A_ok a.1))) (across (turn (across (turn a.1))))
    exact (six (across a.1) a.rev.safe.2.1).trans t.symm
  unfold Cstep
  rw [g,twice (turn (across (turn a.1)))]
  rfl

lemma A_straight (a : X.clean (n+1) d) :
    (X.Astep d).p=d.p ∧ (X.Astep d).fwd=d.fwd ∧ (X.Astep d).v=(X.T d).v := by
  rw [Astep,straight (across a.1) a.rev.safe.2.1]
  simp [(T_spec a.1 a.safe.1).2.1]

lemma A_tick (a : X.clean (n+1) d) :
    (d.fwd=true ∧ X.tick (X.Astep d)=X.tick d+1) ∨
    (d.fwd=false ∧ X.tick d=X.tick (X.Astep d)+1) := by
  have e : X.tick (X.Astep d)=X.tick (X.T d) := by
    rw [tick,tick,(A_straight a).1,(A_straight a).2.2,T_p]
  rw [e]
  exact (T_spec a.1 a.safe.1).2.2

end Scene

end GreenNear
end

/- # A commuting grid and straight runs of consecutive crossings -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

def along (X : Scene) (d : Flag) : ℕ → Flag
  | 0 => d
  | j+1 => X.Astep (along X d j)

def acrossRun (X : Scene) (d : Flag) : ℕ → Flag
  | 0 => d
  | j+1 => X.Cstep (acrossRun X d j)

def grid (X : Scene) (d : Flag) (i j : ℕ) := X.along (X.acrossRun d j) i

lemma clean.row (a : X.clean n d) (l : 4*i+j ≤ n) : X.clean j (X.along d i) := by
  induction i generalizing j with
  | zero => rw [along];exact a.weaken (by omega)
  | succ i ih => rw [along];exact (ih (j:=j+4) (by omega)).goA

lemma clean.col (a : X.clean n d) (l : 4*i+j ≤ n) : X.clean j (X.acrossRun d i) := by
  induction i generalizing j with
  | zero => rw [acrossRun];exact a.weaken (by omega)
  | succ i ih => rw [acrossRun];exact (ih (j:=j+4) (by omega)).goC

lemma clean.at_grid (a : X.clean n d) (l : 4*i+4*j+m ≤ n) : X.clean m (X.grid d i j) :=
  (a.col (i:=j) (j:=4*i+m) (by omega)).row le_rfl

lemma along_flag (a : d ∈ X.flags) (i : ℕ) : X.along d i ∈ X.flags := by
  induction i <;> rw [along]
  · exact a
  exact A_ok (by assumption)

lemma col_flag (a : d ∈ X.flags) (i : ℕ) : X.acrossRun d i ∈ X.flags := by
  induction i <;> rw [acrossRun]
  · exact a
  exact C_ok (by assumption)

lemma along_inj (X : Scene) (i : ℕ) :
    Set.InjOn (fun d => X.along d i) (↑X.flags : Set Flag) := by
  intro d a e b l
  induction i with
  | zero => exact l
  | succ i ih => exact ih (X.A_inj (along_flag a _) (along_flag b _) l)

lemma col_inj (X : Scene) (i : ℕ) :
    Set.InjOn (fun d => X.acrossRun d i) (↑X.flags : Set Flag) := by
  intro d a e b l
  induction i with
  | zero => exact l
  | succ i ih => exact ih (X.C_inj (col_flag a _) (col_flag b _) l)

lemma grid_inj (X : Scene) (i j : ℕ) :
    Set.InjOn (fun d => X.grid d i j) (↑X.flags : Set Flag) :=
  fun _ a _ b l => X.col_inj j a b (X.along_inj i (col_flag a j) (col_flag b j) l)

lemma col_rot (X : Scene) (d : Flag) (j : ℕ) :
    X.R (X.R (X.acrossRun d j)) = X.along (X.R (X.R d)) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [acrossRun,along,← ih];rfl

lemma along_straight (a : X.clean n d) (l : 4*i ≤ n) :
    (X.along d i).p=d.p ∧ (X.along d i).fwd=d.fwd ∧
    ((d.fwd=true ∧ X.tick (X.along d i)=X.tick d+i) ∨
     (d.fwd=false ∧ X.tick d=X.tick (X.along d i)+i)) := by
  induction i with
  | zero => cases h : d.fwd <;> simp [along,h]
  | succ i ih =>
    obtain ⟨p,q,r⟩ := ih (by omega)
    have f := a.row (i:=i) (j:=1) (by omega)
    obtain ⟨x,y,_⟩ := A_straight f
    have t := A_tick f
    rw [along]
    refine ⟨x.trans p,y.trans q,?_⟩
    grind

lemma along_diff (a : X.clean n d) (l : 4*i ≤ n) (r : 4*j ≤ n)
    (e : (X.along d i).v=(X.along d j).v) : i=j := by
  obtain ⟨p,_,u⟩ := along_straight a l
  obtain ⟨q,_,v⟩ := along_straight a r
  have t : X.tick (X.along d i)=X.tick (X.along d j) := by rw [tick,tick,e,p,q]
  grind

lemma grid_right (X : Scene) (d : Flag) (i j : ℕ) :
    X.grid d (i+1) j=X.Astep (X.grid d i j) := by rw [grid,along];rfl

lemma grid_up (a : X.clean n d) (l : 4*i+4*j ≤ n) :
    X.grid d i (j+1)=X.Cstep (X.grid d i j) := by
  induction i with
  | zero => rw [grid,along,acrossRun];rfl
  | succ i ih =>
    have t := a.at_grid (i:=i) (j:=j) (m:=2) (by omega)
    rw [grid_right,grid_right,ih (by omega),AC t,CA t]

lemma grid_diag (a : X.clean n d) (l : 4*i+4*j+2 ≤ n) :
    X.grid d (i+1) (j+1)=X.Bstep (X.grid d i j) := by
  rw [grid_right,grid_up a (by omega),AC (a.at_grid l)]

end Scene

end GreenNear
end

/- # The three line families in a triangular patch -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

def proper (X : Scene) (d : Flag) := d ∈ X.flags ∧ X.mult d.v=3

def second (X : Scene) (d : Flag) := (X.R d).p
def third (X : Scene) (d : Flag) := (X.R (X.R d)).p
def record (X : Scene) (d : Flag) : Triple := (d.p,X.second d,X.third d)

lemma clean.proper (a : X.clean n d) : X.proper d := ⟨a.1,a.safe.2.1⟩

lemma proper.distinct (a : X.proper d) :
    d.p≠X.second d ∧ d.p≠X.third d ∧ X.second d≠X.third d := by
  obtain ⟨u,v,_⟩ := turn_three a.1 a.2
  exact ⟨R_changes a.1,v,u⟩

lemma proper.incident (a : X.proper d) :
    d.p ∈ X.star d.v ∧ X.second d ∈ X.star d.v ∧ X.third d ∈ X.star d.v :=
  ⟨thru a.1,thru (turn a.1),thru (turn (turn a.1))⟩

lemma proper.support (a : X.proper d) :
    d.p ∈ X.A ∧ X.second d ∈ X.A ∧ X.third d ∈ X.A :=
  ⟨mark a.incident.1,mark a.incident.2.1,mark a.incident.2.2⟩

lemma proper.star_eq (a : X.proper d) : X.star d.v={d.p,X.second d,X.third d} := by
  obtain ⟨p,q,z⟩ := a.incident
  obtain ⟨u,v,w⟩ := a.distinct
  symm
  apply eq_of_subset_of_card_le (insert_subset p (insert_subset q (singleton_subset_iff.mpr z)))
  simpa [u,v,w] using (show (X.star d.v).card ≤ 3 from a.2.le)

lemma proper.triple (a : X.proper d) : X.third d ∈ line[ℝ,d.p,X.second d] :=
  aligned a.incident.1 a.incident.2.1 a.incident.2.2 a.distinct.1

lemma proper.record_eq (a : X.proper d) (b : X.proper e) (l : X.record d=X.record e) :
    d.p=e.p ∧ d.v=e.v := by
  obtain ⟨r,u⟩ := Prod.mk.inj l
  have s := (Prod.mk.inj u).1
  have p := b.incident.1
  have q := b.incident.2.1
  rw [← r] at p
  rw [← s] at q
  exact ⟨r,unique a.incident.1 a.incident.2.1 p q a.distinct.1⟩

lemma proper.other (a : X.proper d) (b : X.proper e) (w : p ∈ X.star d.v)
    (u : p ∈ X.star e.v) (l : d.p ≠ p) (h : d.p=e.p) : d.v=e.v := by
  have f := b.incident.1
  rw [← h] at f
  exact unique a.incident.1 w f u l

def xl (X : Scene) (d : Flag) (j : ℕ) := (X.acrossRun d j).p
def yl (X : Scene) (d : Flag) (i : ℕ) := X.second (X.along d i)
def zl (X : Scene) (d : Flag) (i : ℕ) := X.third (X.along d i)

lemma col_line (a : X.clean n d) (l : 4*j+2 ≤ n) : X.third (X.acrossRun d j)=X.third d := by
  have b := a.weaken (show 4*j+2 ≤ n from l)
  rw [third,col_rot]
  exact (along_straight b.rot.rot le_rfl).1

lemma xl_inj (a : X.clean n d) (l : 4*i+2 ≤ n) (r : 4*j+2 ≤ n)
    (e : X.xl d i=X.xl d j) : i=j := by
  have p := (a.col (i:=i) (j:=2) l).proper
  have q := (a.col (i:=j) (j:=2) r).proper
  have h := q.incident.2.2
  rw [col_line a r,← col_line a l] at h
  have b := p.other q p.incident.2.2 h p.distinct.2.1 e
  apply along_diff (a.weaken (show n-2+2 ≤ n by omega)).rot.rot (by omega) (by omega)
  rw [← col_rot,← col_rot,R_v,R_v,R_v,R_v]
  exact b

lemma yl_inj (a : X.clean n d) (l : 4*i ≤ n) (r : 4*j ≤ n)
    (e : X.yl d i=X.yl d j) : i=j := by
  have p := (a.row (i:=i) (j:=0) l).proper
  have q := (a.row (i:=j) (j:=0) r).proper
  have h := q.incident.2.1
  unfold yl at e
  rw [← e] at h
  apply along_diff a l r
  exact p.other q p.incident.2.1 h p.distinct.1
    ((along_straight a l).1.trans (along_straight a r).1.symm)

lemma zl_inj (a : X.clean n d) (l : 4*i ≤ n) (r : 4*j ≤ n)
    (e : X.zl d i=X.zl d j) : i=j := by
  have p := (a.row (i:=i) (j:=0) l).proper
  have q := (a.row (i:=j) (j:=0) r).proper
  have h := q.incident.2.2
  unfold zl at e
  rw [← e] at h
  apply along_diff a l r
  exact p.other q p.incident.2.2 h p.distinct.2.1
    ((along_straight a l).1.trans (along_straight a r).1.symm)

end Scene

end GreenNear
end

/- # Coordinates and injective labels in one patch -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

lemma grid_x (a : X.clean n d) (l : 4*i+4*j ≤ n) : (X.grid d i j).p=X.xl d j :=
  (along_straight (a.col (i:=j) (j:=4*i) (by omega)) le_rfl).1

lemma grid_z (a : X.clean n d) (l : 4*i+4*j ≤ n) : X.third (X.grid d i j)=X.zl d i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have p := a.at_grid (i:=i) (j:=j) (m:=3) (by omega)
    rw [grid_up a (by omega),← ih (by omega)]
    exact (A_straight p.rot.rot).1

lemma grid_y (a : X.clean n d) (l : 4*i+4*j ≤ n) (r : j ≤ i) :
    X.second (X.grid d i j)=X.yl d (i-j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      have p := a.at_grid (i:=i) (j:=j) (m:=2) (by omega)
      rw [grid_diag a (by omega),Nat.succ_sub_succ_eq_sub,← ih (i:=i) (by omega) (by omega)]
      exact (A_straight p.rot).1

lemma grid_entry (a : X.clean n d) (l : 4*i+4*j ≤ n) (r : j ≤ i) :
    X.record (X.grid d i j)=(X.xl d j,X.yl d (i-j),X.zl d i) := by
  rw [record,grid_x a l,grid_y a l r,grid_z a l]

def width (h : ℕ) := 12*h+4

def valid (X : Scene) (h : ℕ) (d : Flag) := X.clean (width h) d

def rect (h : ℕ) := Ico h (2*h) ×ˢ range h

def item (X : Scene) (d : Flag) (w : ℕ × ℕ) := X.record (X.grid d w.1 w.2)
def patch (X : Scene) (h : ℕ) (d : Flag) := (rect h).image (X.item d)

lemma pos_iff {w : ℕ × ℕ} : w ∈ rect h ↔ h ≤ w.1 ∧ w.1 < 2*h ∧ w.2<h := by
  simp [rect,and_assoc]

lemma valid.line (a : X.valid h d) {w : ℕ × ℕ} (p : w ∈ rect h) :
    X.item d w=(X.xl d w.2,X.yl d (w.1-w.2),X.zl d w.1) := by
  have t := pos_iff.mp p
  exact grid_entry (show X.clean (12*h+4) d from a) (by omega) (by omega)

lemma valid.good (a : X.valid h d) {w : ℕ × ℕ} (p : w ∈ rect h) :
    X.proper (X.grid d w.1 w.2) := by
  have t := pos_iff.mp p
  exact (clean.at_grid (m:=0) (show X.clean (12*h+4) d from a) (by omega)).proper

lemma valid.xl (a : X.valid h d) : Set.InjOn (X.xl d) (↑(range h) : Set ℕ) := by
  intro i p j q e
  have u := mem_range.mp p
  have v := mem_range.mp q
  exact xl_inj (show X.clean (12*h+4) d from a) (by omega) (by omega) e

lemma valid.yl (a : X.valid h d) : Set.InjOn (X.yl d) (↑(range (2*h)) : Set ℕ) := by
  intro i p j q e
  have u := mem_range.mp p
  have v := mem_range.mp q
  exact yl_inj (show X.clean (12*h+4) d from a) (by omega) (by omega) e

lemma valid.zl (a : X.valid h d) : Set.InjOn (X.zl d) (↑(range (2*h)) : Set ℕ) := by
  intro i p j q e
  have u := mem_range.mp p
  have v := mem_range.mp q
  exact zl_inj (show X.clean (12*h+4) d from a) (by omega) (by omega) e

lemma valid.item_inj (a : X.valid h d) : Set.InjOn (X.item d) (↑(rect h) : Set (ℕ × ℕ)) := by
  intro i p j q e
  have u := pos_iff.mp p
  have v := pos_iff.mp q
  rw [a.line p,a.line q] at e
  obtain ⟨x,y⟩ := Prod.mk.inj e
  exact Prod.ext (a.zl (mem_range.mpr u.2.1) (mem_range.mpr v.2.1) (Prod.mk.inj y).2)
    (a.xl (mem_range.mpr u.2.2) (mem_range.mpr v.2.2) x)

lemma rect_count (h : ℕ) : (rect h).card=h^2 := by
  rw [rect,card_product,Nat.card_Ico,card_range,sq,show 2*h-h=h by omega]

lemma valid.count (a : X.valid h d) : (X.patch h d).card=h^2 := by
  rw [patch,card_image_of_injOn a.item_inj,rect_count]

end Scene

end GreenNear
end

/- # An irreducible cubic through many complete records in each patch -/

noncomputable section
open scoped Classical
open Finset

namespace GreenNear

open OrchardRoots OrchardRoots.Motion OrchardRoots.Web
open GreenSweep GreenBlocks GreenRecords GreenGrowth
namespace Scene

variable {X : Scene} {v u w p q z : P} {d e f : Flag} {i j h n k m s C : ℕ}

/-- Role supports may overlap. Only the first labeling needs to be
extended injectively to the other marks. -/
def sites (X : Scene) (h : ℕ) (d : Flag) :=
  (range h).image (X.xl d) ∪ ((range (2*h)).image (X.yl d) ∪ (range (2*h)).image (X.zl d))

lemma valid.sites_bounds (a : X.valid h d) :
    h ≤ (X.sites h d).card ∧ (X.sites h d).card ≤ 5*h := by
  constructor
  · have q : ((range h).image (X.xl d)).card=h := by rw [card_image_of_injOn a.xl,card_range]
    exact q.ge.trans (card_le_card subset_union_left)
  unfold sites
  apply (card_union_le ..).trans
  apply (Nat.add_le_add card_image_le ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))).trans
  rw [card_range,card_range]
  omega

lemma valid.subset (a : X.valid h d) : X.sites h d ⊆ X.A := by
  have b : X.clean (12*h+4) d := a
  intro p t
  rcases mem_union.mp t with q|q
  · obtain ⟨i,u,rfl⟩ := mem_image.mp q
    have r := mem_range.mp u
    exact (b.col (i:=i) (j:=0) (by omega)).proper.support.1
  rcases mem_union.mp q with t|t
  · obtain ⟨i,u,rfl⟩ := mem_image.mp t
    have r := mem_range.mp u
    exact (b.row (i:=i) (j:=0) (by omega)).proper.support.2.1
  obtain ⟨i,u,rfl⟩ := mem_image.mp t
  have r := mem_range.mp u
  exact (b.row (i:=i) (j:=0) (by omega)).proper.support.2.2

lemma valid.triples (a : X.valid h d) : triples (X.sites h d) (X.patch h d) := by
  intro w b
  obtain ⟨i,t,rfl⟩ := mem_image.mp b
  have z := pos_iff.mp t
  have g := a.good t
  refine ⟨?_,?_,?_,g.distinct.1,g.distinct.2.1,g.distinct.2.2,g.triple⟩
  · rw [a.line t]
    exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr z.2.2))
  · rw [a.line t]
    exact mem_union_right _ (mem_union_left _
      (mem_image_of_mem _ (mem_range.mpr (show i.1-i.2 < 2*h by omega))))
  rw [a.line t]
  exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr z.2.1)))

def readIndex (u : ℕ → P) (h : ℕ) (p : P) :=
  if a : ∃ i ∈ range h, u i=p then a.choose else 0

lemma index_of {u : ℕ → P} (t : Set.InjOn u (↑(range h) : Set ℕ)) (l : i < h) :
    readIndex u h (u i)=i := by
  have g : ∃ j ∈ range h, u j=u i := ⟨i,mem_range.mpr l,rfl⟩
  rw [readIndex,dif_pos g]
  exact t g.choose_spec.1 (mem_range.mpr l) g.choose_spec.2

def firstCode (X : Scene) (d : Flag) (h : ℕ) (p : P) : ℝ :=
  if p ∈ (range h).image (X.xl d) then -(readIndex (X.xl d) h p : ℝ)
  else (number X.A X.slope p : ℝ)+1

lemma valid.first (a : X.valid h d) (l : i<h) :
    X.firstCode d h (X.xl d i)=-(i : ℝ) := by
  rw [firstCode,if_pos (mem_image_of_mem _ (mem_range.mpr l)),index_of a.xl l]

lemma valid.injective (a : X.valid h d) : Set.InjOn (X.firstCode d h) (↑X.A : Set P) := by
  intro p hp q hq e
  by_cases u : p ∈ (range h).image (X.xl d) <;> by_cases v : q ∈ (range h).image (X.xl d)
  · obtain ⟨i,r,rfl⟩ := mem_image.mp u
    obtain ⟨j,s,rfl⟩ := mem_image.mp v
    rw [a.first (mem_range.mp r),a.first (mem_range.mp s)] at e
    have f : i=j := by exact_mod_cast neg_injective e
    rw [f]
  · rw [firstCode,firstCode,if_pos u,if_neg v] at e
    linarith [Nat.cast_nonneg (α:=ℝ) (readIndex (X.xl d) h p),
      Nat.cast_nonneg (α:=ℝ) (number X.A X.slope q)]
  · rw [firstCode,firstCode,if_neg u,if_pos v] at e
    linarith [Nat.cast_nonneg (α:=ℝ) (readIndex (X.xl d) h q),
      Nat.cast_nonneg (α:=ℝ) (number X.A X.slope p)]
  rw [firstCode,firstCode,if_neg u,if_neg v] at e
  exact number_inj X.slopes hp hq (by exact_mod_cast add_right_cancel e)

lemma valid.rule (a : X.valid h d) (w : Triple) (t : w ∈ X.patch h d) :
    X.firstCode d h w.1+(readIndex (X.zl d) (2*h) w.2.2 : ℝ)=
      (readIndex (X.yl d) (2*h) w.2.1 : ℝ) := by
  obtain ⟨i,g,rfl⟩ := mem_image.mp t
  have u := pos_iff.mp g
  rw [a.line g]
  change X.firstCode d h (X.xl d i.2) + (readIndex (X.zl d) (2*h) (X.zl d i.1) : ℝ) =
    (readIndex (X.yl d) (2*h) (X.yl d (i.1-i.2)) : ℝ)
  rw [a.first u.2.2,index_of a.zl u.2.1,index_of a.yl (by omega),Nat.cast_sub (by omega)]
  ring

open GreenChanges

theorem patch_cubic (k : ℕ) (kp : 0 < k) :
    ∃ B N : ℕ, 0 < B ∧ ∀ {X : Scene} {d : Flag} {h : ℕ},
      Green69.AtMostOnLine k X.A → N ≤ h → X.valid h d → richCopy (X.patch h d) h B := by
  obtain ⟨B,N,u,v⟩ := GreenLabels.scalar_labels k 25 1 kp (by decide)
  refine ⟨B,N,u,?_⟩
  intro X d h cap big a
  obtain ⟨s,t⟩ := a.sites_bounds
  have g : Green69.AtMostOnLine k (X.sites h d) :=
    fun S e => cap S (e.trans a.subset)
  have f : (X.sites h d).card^2 ≤ 25*(X.patch h d).card := by
    rw [a.count]
    exact (Nat.pow_le_pow_left t 2).trans_eq (by ring)
  obtain ⟨F,z,l⟩ := v (f:=X.firstCode d h)
    (g:=fun p => (readIndex (X.yl d) (2*h) p : ℝ))
    (h:=fun p => (readIndex (X.zl d) (2*h) p : ℝ))
    (big.trans s) g a.triples f a.rule (fun x => bounded_small _ (card_le_one.mpr
      fun _ r _ y => a.injective (a.subset (mem_filter.mp r).1) (a.subset (mem_filter.mp y).1)
        ((mem_filter.mp r).2.trans (mem_filter.mp y).2.symm)))
  exact ⟨F,z,(Nat.pow_le_pow_left s 2).trans l⟩

end Scene

end GreenNear
end
