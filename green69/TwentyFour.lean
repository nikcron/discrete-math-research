import SixLines

/-!
# Twenty-four points at density 25/32

The finite configuration underlying the 13/14 construction.
All coordinates and all collinearity tests are over the exact quadratic
integer ring with sqrt(17).  The points below are obtained from the two
cubics by the chart (2228928 U, 2228928 V)/(W-3U).
-/

namespace GreenMixing.Fourteen
open Finset
abbrev Z := Zsqrtd 17
abbrev Id := Fin 24

def pts : Id → Z × Z :=
  ![(⟨0,0⟩,⟨0,0⟩),
    (⟨-1114464,0⟩,⟨0,0⟩),
    (⟨278616,278616⟩,⟨-2786160,-557232⟩),
    (⟨0,0⟩,⟨2228928,0⟩),
    (⟨-762528,-58656⟩,⟨821184,234624⟩),
    (⟨-742976,0⟩,⟨2971904,742976⟩),
    (⟨-943008,85728⟩,⟨342912,171456⟩),
    (⟨0,0⟩,⟨-2228928,0⟩),
    (⟨-471504,42864⟩,⟨342912,171456⟩),
    (⟨-557232,0⟩,⟨0,0⟩),
    (⟨-742976,0⟩,⟨-371488,371488⟩),
    (⟨185744,185744⟩,⟨-4829344,-1114464⟩),
    (⟨-534014,23218⟩,⟨510796,139308⟩),
    (⟨-1857440,371488⟩,⟨-742976,0⟩),
    (⟨-928720,185744⟩,⟨742976,0⟩),
    (⟨-742976,0⟩,⟨-92872,92872⟩),
    (⟨-92872,92872⟩,⟨-557232,-185744⟩),
    (⟨1114464,371488⟩,⟨2971904,742976⟩),
    (⟨-1671696,-185744⟩,⟨2971904,742976⟩),
    (⟨-650104,92872⟩,⟨1114464,371488⟩),
    (⟨-733200,-29328⟩,⟨645216,293280⟩),
    (⟨-652080,11856⟩,⟨165984,118560⟩),
    (⟨-878712,-21432⟩,⟨342912,171456⟩),
    (⟨-801021,34827⟩,⟨278616,278616⟩)]

def zero (i j k : Id) : Prop :=
  let p := pts i
  let q := pts j
  let r := pts k
  (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2) = 0

instance (i j k : Id) : Decidable (zero i j k) := by unfold zero; infer_instance

def line (i j : Id) := univ.filter (zero i j)
def richIx := (univ : Finset (Id × Id)).filter fun e =>
  e.1 ≠ e.2 ∧ ∃ k, k ≠ e.1 ∧ k ≠ e.2 ∧ zero e.1 e.2 k

theorem distinct : ∀ i j, pts i = pts j → i=j := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem line_count : ∀ i j : Id, i ≠ j → (line i j).card ≤ 4 := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem pair_count : richIx.card = 450 := by decide +kernel

end GreenMixing.Fourteen

noncomputable section
namespace GreenMixing.Fourteen

open OrchardSix Finset
open scoped Classical

def root : {r : ℝ // r*r = (↑(17:ℤ) : ℝ)} :=
  ⟨Real.sqrt 17,by rw [Real.mul_self_sqrt (by norm_num)];norm_num⟩
def emb : Z →+* ℝ := Zsqrtd.lift root
theorem emb_inj : Function.Injective emb := by
  apply Zsqrtd.lift_injective
  intro n hn
  by_cases lo : n < -4
  · nlinarith
  by_cases hi : 4 < n
  · nlinarith
  nlinarith

def draw (i : Id) : Pt := (emb (pts i).1,emb (pts i).2)
def marks := univ.image draw

theorem inj : Function.Injective draw := by
  intro i j eq
  apply distinct
  exact Prod.ext (emb_inj (congrArg Prod.fst eq)) (emb_inj (congrArg Prod.snd eq))
theorem card_marks : marks.card = 24 := by
  rw [marks,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem through {i j k : Id} (h : i ≠ j) :
    draw k ∈ line[ℝ,draw i,draw j] ↔ zero i j k := by
  rw [on_line (inj.ne h)]
  unfold zero
  rw [← emb_inj.eq_iff]
  simp only [draw,area,map_zero,map_mul,map_sub]

theorem cap : Green69.AtMostOnLine 4 marks := by
  intro S hs col
  rcases le_or_gt S.card 1 with hm | hm
  · omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (hs hy)
  have ij : i ≠ j := fun e => ne (congrArg draw e)
  refine le_trans (card_le_card (t:=(line i j).image draw) ?_) (card_image_le.trans (line_count i j ij))
  intro z hz
  obtain ⟨k,_,rfl⟩ := mem_image.mp (hs hz)
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(through ij).mp
    (col.mem_affineSpan_of_mem_of_ne hx hy hz ne)⟩,rfl⟩

theorem rich : Green69.numPairsWithThird marks = 450 := by
  rw [Green69.numPairsWithThird,← pair_count,eq_comm]
  apply card_bij (fun p _ => (draw p.1,draw p.2))
  · rintro ⟨i,j⟩ h
    obtain ⟨_,ne,k,ki,kj,h⟩ := mem_filter.mp h
    have mem (a) : draw a ∈ marks := mem_image_of_mem _ (mem_univ _)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem _,mem _⟩,inj.ne ne,
      draw k,mem _,inj.ne ki,inj.ne kj,(through ne).mpr h⟩
  · intro p _ q _ e
    exact Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  rintro ⟨x,y⟩ h
  obtain ⟨h,ne,z,hz,hx,hy,hline⟩ := mem_filter.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_product.mp h).1
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_product.mp h).2
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  have ij : i ≠ j := fun e => ne (congrArg draw e)
  exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij,k,fun e => hx (congrArg draw e),
    fun e => hy (congrArg draw e),(through ij).mp hline⟩,rfl⟩

end GreenMixing.Fourteen
end

namespace GreenMixing.Fourteen
open Finset

def mon {R : Type*} [CommRing R] (p : R × R) : Fin 10 → R :=
  ![1,p.1,p.2,p.1^2,p.1*p.2,p.2^2,p.1^3,p.1^2*p.2,p.1*p.2^2,p.2^3]

def circuit (s : Fin 11 → Id) (r : Fin 11 → Z)
    (B : Fin 10 → Fin 10 → Z) (D : Fin 10 → Z) : Prop :=
  (∀ i j, s i = s j → i=j) ∧ (∀ i, r i ≠ 0) ∧
  (∀ j, ∑ i, r i * mon (pts (s i)) j = 0) ∧ (∀ j, D j ≠ 0) ∧
  ∀ i j, ∑ h, B i h * mon (pts (s h.castSucc)) j = if i=j then D i else 0

def ids0 : Fin 11 → Id := ![0,4,5,9,12,13,15,16,18,20,21]
def rel0 : Fin 11 → Z :=
  ![⟨-3220352,486016⟩,⟨36425484,-8323220⟩,⟨110682909,-26847531⟩,⟨106277376,-23045632⟩,⟨-220254144,54131136⟩,⟨-1660512,-391968⟩,⟨-1086333,-725877⟩,⟨-5351916,1433844⟩,⟨-13457952,3263136⟩,⟨-1709888,20096⟩,⟨-6644672,0⟩]
def inv0 : Fin 10 → Fin 10 → Z :=
  ![![⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],
    ![⟨5376,-512⟩,⟨-40318,9766⟩,⟨-126117,30591⟩,⟨-130048,30720⟩,⟨266394,-65418⟩,⟨822,186⟩,⟨855,63⟩,⟨7140,-1980⟩,⟨14022,-3414⟩,⟨1874,-2⟩],
    ![⟨-30976,7936⟩,⟨391576,-94920⟩,⟨1261197,-305883⟩,⟨1262080,-306688⟩,⟨-2655504,643728⟩,⟨312,216⟩,⟨-2313,735⟩,⟨-75492,18108⟩,⟨-141936,34416⟩,⟨-8944,2352⟩],
    ![⟨14720,-1408⟩,⟨-118850,29066⟩,⟨-369657,89667⟩,⟨-380928,91136⟩,⟨784926,-193134⟩,⟨2466,558⟩,⟨783,-201⟩,⟨20868,-5916⟩,⟨40050,-9762⟩,⟨5622,-6⟩],
    ![⟨-88128,23360⟩,⟨1125880,-272280⟩,⟨3541617,-858951⟩,⟨3591680,-872960⟩,⟨-7537944,1826136⟩,⟨2640,1056⟩,⟨-5517,1275⟩,⟨-217668,51804⟩,⟨-385728,93504⟩,⟨-26832,7056⟩],
    ![⟨-6976,1792⟩,⟨98420,-23788⟩,⟨346113,-83943⟩,⟨303104,-73728⟩,⟨-674640,163536⟩,⟨288,96⟩,⟨-4449,1095⟩,⟨-15732,3756⟩,⟨-46128,11184⟩,⟨0,0⟩],
    ![⟨4992,-384⟩,⟨-38214,9534⟩,⟨-117423,28485⟩,⟨-121856,29696⟩,⟨252138,-62298⟩,⟨822,186⟩,⟨-927,-327⟩,⟨6588,-1956⟩,⟨12006,-2934⟩,⟨1874,-2⟩],
    ![⟨-45120,12864⟩,⟨580314,-138786⟩,⟨1703025,-413019⟩,⟨1817600,-440320⟩,⟨-3762054,910230⟩,⟨2166,762⟩,⟨-3423,-1287⟩,⟨-111972,26172⟩,⟨-163602,39618⟩,⟨-16934,3766⟩],
    ![⟨-57120,14112⟩,⟨758835,-183351⟩,⟨2622051,-635931⟩,⟨2438400,-591104⟩,⟨-5254017,1274073⟩,⟨-27,219⟩,⟨-24258,5262⟩,⟨-142212,34332⟩,⟨-332955,80739⟩,⟨-8697,1649⟩],
    ![⟨79104,-19200⟩,⟨-983016,238584⟩,⟨-3457809,838647⟩,⟨-3424768,830976⟩,⟨7115088,-1725648⟩,⟨456,-216⟩,⟨20109,-5115⟩,⟨222132,-53868⟩,⟨419760,-101808⟩,⟨8944,-2352⟩]]
def diag0 : Fin 10 → Z :=
  ![⟨1,0⟩,⟨285302784,0⟩,⟨570605568,0⟩,⟨317959681867776,0⟩,⟨635919363735552,0⟩,⟨317959681867776,0⟩,⟨177177309446544556032,0⟩,⟨708709237786178224128,0⟩,⟨708709237786178224128,0⟩,⟨2834836951144712896512,0⟩]
def ids1 : Fin 11 → Id := ![1,2,3,8,10,11,14,17,19,22,23]
def rel1 : Fin 11 → Z :=
  ![⟨1874,-638⟩,⟨43264,-10496⟩,⟨998,246⟩,⟨-22934,3290⟩,⟨8064,1920⟩,⟨29862,-7242⟩,⟨2103,543⟩,⟨-5895,1425⟩,⟨-8400,1968⟩,⟨-40744,8984⟩,⟨-8192,0⟩]
def inv1 : Fin 10 → Fin 10 → Z :=
  ![![⟨2688,-640⟩,⟨5881,-1425⟩,⟨-528,-112⟩,⟨9580,-3724⟩,⟨-18,66⟩,⟨-26616,6456⟩,⟨3648,960⟩,⟨12261,-2973⟩,⟨-4848,1392⟩,⟨0,0⟩],
    ![⟨4224,-1152⟩,⟨13057,-3161⟩,⟨1784,456⟩,⟨5012,-5236⟩,⟨4818,1278⟩,⟨-28260,6852⟩,⟨4224,1152⟩,⟨11889,-2889⟩,⟨-10032,1968⟩,⟨-6716,732⟩],
    ![⟨-28416,6656⟩,⟨-135073,32761⟩,⟨5136,1136⟩,⟨-21580,3692⟩,⟨8802,1518⟩,⟨-81864,19848⟩,⟨-576,-960⟩,⟨28563,-6939⟩,⟨35184,-10224⟩,⟨189824,-47488⟩],
    ![⟨34944,-8320⟩,⟨123501,-29925⟩,⟨13584,3440⟩,⟨-18372,-24796⟩,⟨47478,12282⟩,⟨-116328,28200⟩,⟨25152,7104⟩,⟨53241,-12945⟩,⟨-82608,16176⟩,⟨-80592,8784⟩],
    ![⟨-39488,9920⟩,⟨-216207,52407⟩,⟨2224,464⟩,⟨36172,-12652⟩,⟨8958,1458⟩,⟨-194424,47160⟩,⟨5952,192⟩,⟨55101,-13365⟩,⟨56976,-14352⟩,⟨284736,-71232⟩],
    ![⟨2432,-384⟩,⟨-52929,12825⟩,⟨-880,-528⟩,⟨55604,-14100⟩,⟨162,-594⟩,⟨-20040,4872⟩,⟨960,576⟩,⟨-8973,2181⟩,⟨23664,-4848⟩,⟨0,0⟩],
    ![⟨9344,-2176⟩,⟨38577,-9353⟩,⟨2960,752⟩,⟨-14420,-3788⟩,⟨14094,3618⟩,⟨-14952,3624⟩,⟨5952,1728⟩,⟨8973,-2181⟩,⟨-23664,4848⟩,⟨-26864,2928⟩],
    ![⟨-40064,9344⟩,⟨-235941,57181⟩,⟨-2960,-752⟩,⟨82468,-17028⟩,⟨-7686,-2538⟩,⟨-262872,63768⟩,⟨2496,-960⟩,⟨73263,-17751⟩,⟨49968,-11184⟩,⟨341328,-80080⟩],
    ![⟨-20032,4800⟩,⟨-195487,47431⟩,⟨-3168,-928⟩,⟨128764,-21404⟩,⟨-14346,-4230⟩,⟨-144480,35040⟩,⟨-9792,-2496⟩,⟨23397,-5661⟩,⟨67344,-15504⟩,⟨167800,-37048⟩],
    ![⟨23296,-5632⟩,⟨182121,-44161⟩,⟨-1680,-496⟩,⟨-43604,14132⟩,⟨-8946,-990⟩,⟨128520,-31176⟩,⟨-4032,-576⟩,⟨-31851,7731⟩,⟨-54000,13680⟩,⟨-189824,47488⟩]]
def diag1 : Fin 10 → Z :=
  ![⟨2048,0⟩,⟨570605568,0⟩,⟨4564844544,0⟩,⟨2543677454942208,0⟩,⟨2543677454942208,0⟩,⟨10174709819768832,0⟩,⟨1417418475572356448256,0⟩,⟨5669673902289425793024,0⟩,⟨5669673902289425793024,0⟩,⟨22678695609157703172096,0⟩]

set_option maxHeartbeats 2400000 in
theorem first : circuit ids0 rel0 inv0 diag0 := by unfold circuit; decide +kernel

set_option maxHeartbeats 2400000 in
theorem second : circuit ids1 rel1 inv1 diag1 := by unfold circuit; decide +kernel

theorem separate : ∀ i j, ids0 i ≠ ids1 j := by decide +kernel

end GreenMixing.Fourteen


noncomputable section
namespace GreenMixing.Fourteen

open OrchardSix Finset
open scoped Classical

def evalC (w : Fin 10 → ℝ) (i : Id) := ∑ j, emb (mon (pts i) j) * w j

lemma expand {n : ℕ} (s : Fin n → Id) (c : Fin n → Z) (w : Fin 10 → ℝ) :
    ∑ i, emb (c i) * evalC w (s i) = ∑ j, emb (∑ i, c i * mon (pts (s i)) j) * w j := by
  simp only [evalC, map_sum, map_mul, sum_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]

lemma two_misses {s : Fin 11 → Id} {r : Fin 11 → Z}
    {B : Fin 10 → Fin 10 → Z} {D : Fin 10 → Z} (h : circuit s r B D)
    {w : Fin 10 → ℝ} {k : Fin 10} (nz : w k ≠ 0) :
    ∃ i j, s i ≠ s j ∧ evalC w (s i) ≠ 0 ∧ evalC w (s j) ≠ 0 := by
  obtain ⟨hi,hr,rel,hd,hinv⟩ := h
  have hn {d : Z} (ne : d ≠ 0) : emb d ≠ 0 := by
    rw [← map_zero emb,emb_inj.ne_iff]
    exact ne
  have one : ∃ i, evalC w (s i) ≠ 0 := by
    by_contra! h0
    have H := expand (fun i : Fin 10 => s i.castSucc) (B k) w
    simp [h0,hinv,apply_ite,ite_mul] at H
    exact nz (H.resolve_left (hn (hd k)))
  obtain ⟨i,ni⟩ := one
  refine ⟨i,?_⟩
  by_contra! bad
  have H := expand s r w
  rw [sum_eq_single i] at H
  · simp only [rel,map_zero,zero_mul,sum_const_zero] at H
    exact mul_ne_zero (hn (hr i)) ni H
  · intro j _ hj
    rw [bad j (fun e => hj (hi _ _ e.symm)) ni,mul_zero]
  · simp

lemma coords {p : PlanePoly} (nz : p ≠ 0) (deg : p.totalDegree ≤ 3) :
    ∃ w k, w k ≠ 0 ∧ ∀ u, evP p (draw u).1 (draw u).2 = evalC w u := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,H⟩ := ten deg
  let w : Fin 10 → ℝ := ![a,b,c,d,e,f,g,h,i,j]
  have hw : ∃ k, w k ≠ 0 := by
    by_contra! hz
    apply nz
    apply MvPolynomial.funext
    intro v
    have two : v = ![v 0,v 1] := by ext r; fin_cases r <;> rfl
    rw [two,map_zero]
    have z := H (v 0) (v 1)
    rw [show a=0 from hz 0,show b=0 from hz 1,show c=0 from hz 2,
      show d=0 from hz 3,show e=0 from hz 4,show f=0 from hz 5,
      show g=0 from hz 6,show h=0 from hz 7,show i=0 from hz 8,show j=0 from hz 9] at z
    simpa [evP] using z
  obtain ⟨k,hk⟩ := hw
  refine ⟨w,k,hk,?_⟩
  intro u
  rw [H]
  simp [evalC,Fin.sum_univ_succ,mon,draw,w]
  ring

theorem upper (p : PlanePoly) (nz : p ≠ 0) (deg : p.totalDegree ≤ 3)
    {S : Finset Pt} (hs : S ⊆ marks) (hon : ∀ q ∈ S, evP p q.1 q.2=0) :
    S.card ≤ 20 := by
  obtain ⟨w,k,hk,hw⟩ := coords nz deg
  obtain ⟨i,j,hij,hi,hj⟩ := two_misses first hk
  obtain ⟨l,m,hlm,hl,hm⟩ := two_misses second hk
  let T : Finset Id := {ids0 i,ids0 j,ids1 l,ids1 m}
  have ct : T.card = 4 := by
    simp [T,card_insert_of_notMem,hij,hlm,separate]
  have cd : Disjoint (T.image draw) S := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have H := (hw z).symm.trans (hon _ h)
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hi H
    · exact hj H
    · exact hl H
    · exact hm H
  have hu : (T.image draw) ∪ S ⊆ marks := union_subset (image_mono draw (subset_univ _)) hs
  have hc := card_le_card hu
  rw [card_marks,card_union_of_disjoint cd,card_image_of_injective _ inj,ct] at hc
  omega

end GreenMixing.Fourteen
end


noncomputable section
namespace GreenMixing.Fourteen

open OrchardSix Finset MvPolynomial

def h8 : Z := ⟨19,5⟩
def a8 : Z := ⟨74,14⟩
def b8 : Z := ⟨27,13⟩

set_option maxHeartbeats 600000 in
lemma first_twenty : ∀ i : Id, i < 20 →
    let x := (pts i).1
    let y := (pts i).2
    h8*x^3+a8*x^2*y+b8*x*y^2+8*y^3-(h8*x+8*y)*(2228928+3*x)^2 = 0 := by
  decide +kernel

def curve : PlanePoly :=
  let x : PlanePoly := X 0
  let y : PlanePoly := X 1
  C (emb h8)*x^3+C (emb a8)*x^2*y+C (emb b8)*x*y^2+C 8*y^3 -
    (C (emb h8)*x+C 8*y)*(C 2228928+C 3*x)^2

lemma degree_curve : curve.totalDegree ≤ 3 := by
  have sm (r : ℝ) (i : Fin 2) (n : ℕ) :
      (C r*X i^n).totalDegree ≤ n :=
    (totalDegree_mul ..).trans (by simp [totalDegree_X_pow])
  have s (r : ℝ) (i : Fin 2) : (C r*X i).totalDegree ≤ 1 := by simpa using sm r i 1
  have lin : (C (emb h8)*X 0+C 8*X (1 : Fin 2)).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le (s ..) (s ..))
  have aff : (C (2228928:ℝ)+C 3*X (0:Fin 2)).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le (by simp) (s ..))
  unfold curve
  refine (totalDegree_sub ..).trans (max_le ?_ ((totalDegree_mul ..).trans
    (Nat.add_le_add lin ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 aff)))))
  refine (totalDegree_add ..).trans (max_le ?_ (sm ..))
  refine (totalDegree_add ..).trans (max_le ?_ ((totalDegree_mul ..).trans
    (Nat.add_le_add (s _ 0) (totalDegree_X_pow (R:=ℝ) (1:Fin 2) 2).le)))
  exact (totalDegree_add ..).trans (max_le (sm ..) ((totalDegree_mul ..).trans
    (Nat.add_le_add (sm _ 0 2) (totalDegree_X (R:=ℝ) (1:Fin 2)).le)))

lemma curve_ne : curve ≠ 0 := by
  intro h
  have e := congrArg (fun p => evP p 0 1) h
  norm_num [evP,curve] at e

theorem lower : ∃ A ⊆ marks, A.card=20 ∧ Green69.OnCubic A := by
  refine ⟨(Iio (20:Id)).image draw, image_mono draw (subset_univ _),?_,
    curve,curve_ne,degree_curve,?_⟩
  · rw [card_image_of_injective _ inj]
    decide +kernel
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have e := congrArg emb (first_twenty i (mem_Iio.mp hi))
  simpa [curve,draw,map_ofNat] using e

theorem twenty_four :
    ∃ S : Finset (ℝ × ℝ), S.card = 24 ∧ Green69.AtMostOnLine 4 S ∧
      Green69.numPairsWithThird S = 450 ∧
      (∃ A ⊆ S, A.card=20 ∧ Green69.OnCubic A) ∧
      ∀ A ⊆ S, Green69.OnCubic A → A.card ≤ 20 := by
  refine ⟨marks,card_marks,cap,rich,lower,?_⟩
  rintro A hs ⟨p,hp,deg,z⟩
  exact upper p hp deg hs z

end GreenMixing.Fourteen
end


namespace GreenMixing.Fourteen

open Finset

/-- Cubic h(U³−UW²) + aU²V + bUV² + k(V³−VW²), represented in the
chart W = 2228928 + 3U. Common scaling of the coefficients does not
change any of the tests. -/
structure Coeff where
  h : Z
  a : Z
  b : Z
  k : Z

def leftEq : Coeff := ⟨h8,a8,b8,8⟩
def rightEq : Coeff := ⟨⟨43,13⟩,⟨98,14⟩,⟨35,21⟩,32⟩

def val (C : Coeff) (i : Id) : Z :=
  let (x,y) := pts i
  C.h*x^3+C.a*x^2*y+C.b*x*y^2+C.k*y^3-(C.h*x+C.k*y)*(2228928+3*x)^2

def grad (C : Coeff) (i : Id) : Z × Z :=
  let (x,y) := pts i
  let z := 2228928+3*x
  (3*C.h*x^2+2*C.a*x*y+C.b*y^2-C.h*z^2-6*z*(C.h*x+C.k*y),
    C.a*x^2+2*C.b*x*y+3*C.k*y^2-C.k*z^2)

def contact (C : Coeff) (i j : Id) : Z :=
  let (x,y) := pts i
  let (u,v) := grad C i
  let z := 2228928+3*x
  if i=j then
    (3*C.h*x+C.a*y-9*(C.h*x+C.k*y)-6*C.h*z)*v^2 -
      (2*C.a*x+2*C.b*y-6*C.k*z)*u*v + (C.b*x+3*C.k*y)*u^2
  else u*((pts j).1-x)+v*((pts j).2-y)

def leftId (i : Fin 20) : Id := i.castLE (by decide)
def rightId : Fin 13 → Id := ![0,1,20,21,2,3,4,6,7,8,22,23,9]

def onRight := univ.image rightId
def onLeft := univ.image leftId

theorem membership :
    (∀ i, val leftEq i = 0 ↔ i ∈ onLeft) ∧
    (∀ i, val rightEq i = 0 ↔ i ∈ onRight) ∧
    onLeft.card = 20 ∧ onRight.card = 13 ∧ (onLeft ∩ onRight).card = 9 := by
  decide +kernel

/- Repeated labels test the tangent, including the flex condition. -/
set_option maxHeartbeats 3200000 in
theorem left_table :
    (∀ i, grad leftEq (leftId i) ≠ (0,0)) ∧
    (∀ i j, contact leftEq (leftId i) (leftId j) = 0 ↔
      (2*i.val+j.val)%10=0 ∧ j.val<10) ∧
    (∀ i j k, i < j → j < k →
      (zero (leftId i) (leftId j) (leftId k) ↔
        (i.val+j.val+k.val)%10=0 ∧ (i.val/10+j.val/10+k.val/10)%2=0)) := by
  decide +kernel

set_option maxHeartbeats 3200000 in
theorem right_table :
    (∀ i, grad rightEq (rightId i) ≠ (0,0)) ∧
    (∀ i j, contact rightEq (rightId i) (rightId j) = 0 ↔
      (2*i.val+j.val)%13=0) ∧
    (∀ i j k, i < j → j < k →
      (zero (rightId i) (rightId j) (rightId k) ↔ (i.val+j.val+k.val)%13=0)) := by
  decide +kernel

def lines4 : Finset (Finset Id) :=
  {{1,10,19,23},{3,12,15,21},{7,15,18,22},{9,10,11,20}}

/-- Complete list of mixed lines meeting the set in at least three points. -/
theorem mixed_table :
    (∀ i : Id, i ∈ onLeft → i ∉ onRight → ∀ j : Id, j ∈ onRight → j ∉ onLeft →
      3 ≤ (line i j).card → line i j ∈ lines4) ∧
    lines4.card=4 ∧ line 10 23={1,10,19,23} ∧ line 12 21={3,12,15,21} ∧
    line 15 22={7,15,18,22} ∧ line 10 20={9,10,11,20} ∧
    ∀ L ∈ lines4, L.card = 4 ∧ (L ∩ onLeft).card = 3 ∧ (L ∩ onRight).card = 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro L H
    simp only [lines4,mem_insert,mem_singleton] at H
    rcases H with rfl|rfl|rfl|rfl <;> decide +kernel

end GreenMixing.Fourteen
