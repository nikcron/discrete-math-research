import SharpProfile

/-!
# Sharp capture of whole selected triples on several cubics

Use after SharpProfile.lean. Theorem GreenProfile.one_family proves the
point and triple guarantees simultaneously under GreenProfile.Law.
Theorem GreenProfile.two_dense computes the second branch for two cubics.
The input from Green 69 is instantiated in ProfileFromGreen.lean using the
credited development of CongressionalInsights. See Several-cubics.pdf.
-/

/- ## Only three kinds of extremal list -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

open Set Metric
open scoped Topology

/-- U is the prescribed square mass of the first r=u+1 entries. -/
def large (U u t : ℝ) := Real.sqrt (U-u*t^2)
def last (U u k t : ℝ) := 1-large U u t-(u+k)*t
def extra (U u k t : ℝ) := k*t^2+(last U u k t)^2

variable {U u k t a b h : ℝ}

lemma large_cont (U u : ℝ) : Continuous (large U u) := by
  unfold large
  fun_prop

lemma last_cont (U u k : ℝ) : Continuous (last U u k) := by
  have hc := large_cont U u
  unfold last
  fun_prop

lemma extra_cont (U u k : ℝ) : Continuous (extra U u k) := by
  have hc := last_cont U u k
  unfold extra
  fun_prop

def interval (U u k : ℝ) :=
  Set.Icc (0:ℝ) 1 ∩ {z | z ≤ large U u z} ∩ {z | 0 ≤ last U u k z} ∩ {z | last U u k z ≤ z}

lemma interval_compact (U u k : ℝ) : IsCompact (interval U u k) :=
  ((isCompact_Icc.inter_right (isClosed_le continuous_id (large_cont U u))).inter_right
    (isClosed_le continuous_const (last_cont U u k))).inter_right
    (isClosed_le (last_cont U u k) continuous_id)

lemma mem_interval :
    t ∈ interval U u k ↔ (0≤t ∧ t≤1) ∧ t≤large U u t ∧ 0≤last U u k t ∧ last U u k t≤t := by
  simp only [interval,Set.mem_inter_iff,Set.mem_Icc,Set.mem_ofPred, and_assoc]

lemma large_sq (p : 0 ≤ U) (t0 : 0 ≤ t) (h : t ≤ large U u t) :
    (large U u t)^2 = U-u*t^2 := by
  apply Real.sq_sqrt
  by_contra! e
  have z : large U u t=0 := Real.sqrt_eq_zero_of_nonpos e.le
  have q : t=0 := le_antisymm (h.trans z.le) t0
  rw [q] at e
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at e
  exact e.not_ge p

lemma open_mid (u0 : 0 < u) (k0 : 0 ≤ k) (v0 : 0 < last U u k t)
    (vl : last U u k t < t) (ha : t < large U u t) :
    interval U u k ∈ 𝓝 t := by
  have p := v0.trans vl
  have one : t<1 := by
    unfold last at v0
    nlinarith only [v0,ha,mul_nonneg (add_nonneg u0.le k0) p.le]
  have lt1 : ∀ᶠ z in 𝓝 t, z < large U u z :=
    continuousAt_id.eventually_lt (large_cont U u).continuousAt ha
  have lt2 : ∀ᶠ z in 𝓝 t, 0 < last U u k z :=
    continuousAt_const.eventually_lt (last_cont U u k).continuousAt v0
  have lt3 : ∀ᶠ z in 𝓝 t, last U u k z < z :=
    (last_cont U u k).continuousAt.eventually_lt continuousAt_id vl
  show ∀ᶠ z in 𝓝 t, z ∈ interval U u k
  filter_upwards [Icc_mem_nhds p one, lt1, lt2, lt3] with z h1 h2 h3 h4
  exact mem_interval.mpr ⟨h1,h2.le,h3.le,h4.le⟩

lemma strict_mid (p : 0 ≤ U) (u0 : 0 < u) (k0 : 0 ≤ k) (pos : 0<h)
    (a : t-h ∈ interval U u k) (b : t+h ∈ interval U u k) (c : t ∈ interval U u k) :
    2*extra U u k t < extra U u k (t-h) + extra U u k (t+h) := by
  obtain ⟨⟨ta,_⟩,at1,_,_⟩ := mem_interval.mp a
  obtain ⟨⟨tb,_⟩,bt1,_,_⟩ := mem_interval.mp b
  obtain ⟨⟨tc,_⟩,ct1,v0,_⟩ := mem_interval.mp c
  have left := large_sq p ta at1
  have right := large_sq p tb bt1
  have ctr := large_sq p tc ct1
  have cap : large U u (t-h) + large U u (t+h) < 2*large U u t := by
    have e : (large U u (t-h) + large U u (t+h))^2 < (2*large U u t)^2 := by
      nlinarith only [sq_nonneg (large U u (t-h) - large U u (t+h)),left,right,ctr,
        mul_pos u0 (pow_pos pos 2)]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [tc.trans ct1]) e
  have resid : 2*last U u k t < last U u k (t-h)+last U u k (t+h) := by
    unfold last
    nlinarith only [cap]
  have q := pow_lt_pow_left₀ resid (by linarith only [v0]) (by decide : 2≠0)
  unfold extra
  nlinarith only [q, sq_nonneg (last U u k (t-h)-last U u k (t+h)),
    mul_nonneg k0 (sq_nonneg h)]

/-- Keeping the top square sum U fixed, vary the smallest top entry until
all top entries coincide or the final tail entry is zero or full. -/
theorem endpoint (p : 0≤U) (u0 : 0<u) (k0 : 0≤k) (feasible : t ∈ interval U u k) :
    ∃ z ∈ interval U u k, extra U u k t ≤ extra U u k z ∧
      (large U u z=z ∨ last U u k z=0 ∨ last U u k z=z) := by
  obtain ⟨z,hz,best⟩ := (interval_compact U u k).exists_isMaxOn ⟨_,feasible⟩
    (extra_cont U u k).continuousOn
  refine ⟨z,hz,best feasible,?_⟩
  by_contra! h
  obtain ⟨_,a,b,c⟩ := mem_interval.mp hz
  have openSet := open_mid u0 k0 (lt_of_le_of_ne b (Ne.symm h.2.1))
    (lt_of_le_of_ne c h.2.2) (lt_of_le_of_ne a (Ne.symm h.1))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp openSet
  have hp : 0<r/2 := by positivity
  have l : z-r/2 ∈ interval U u k := sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have r' : z+r/2 ∈ interval U u k := sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have e := strict_mid p u0 k0 hp l r' hz
  have w := add_le_add (show extra U u k (z-r/2) ≤ _ from best l)
    (show extra U u k (z+r/2) ≤ _ from best r')
  rw [←two_mul] at w
  exact e.not_ge w

end GreenProfile
end

/- ## The finite candidate list for the triple fraction -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

/-- s small equal entries adjacent to one larger entry. -/
def little (s : ℕ) (δ : ℝ) :=
  (1-Real.sqrt ((((s:ℝ)+1)*δ-1)/s))/(s+1:ℝ)

def big (s : ℕ) (δ : ℝ) := 1-s*little s δ

def second (r s : ℕ) (δ : ℝ) := (big s δ)^2+((r:ℝ)-1)*(little s δ)^2

def options (r : ℕ) (δ : ℝ) :=
  insert δ (insert ((r:ℝ)*(fraction δ)^2)
    (((range (2*r)).filter (fun s => r ≤ s ∧ s ≤ 2*(r-1) ∧ 1 ≤ ((s:ℝ)+1)*δ)).image
      (fun s => second r s δ)))

def beta (r : ℕ) (δ : ℝ) := (options r δ).min' ⟨δ,mem_insert_self ..⟩

variable {r j s : ℕ} {a b t δ : ℝ}

lemma beta_le (r : ℕ) (δ : ℝ) : beta r δ ≤ δ := min'_le _ _ (mem_insert_self ..)

lemma beta_eq_block (r : ℕ) (δ : ℝ) :
    beta r δ ≤ (r:ℝ)*(fraction δ)^2 :=
  min'_le _ _ (mem_insert_of_mem (mem_insert_self ..))

lemma beta_second (rp : 1 ≤ r) (s0 : r ≤ s) (s1 : s ≤ 2*(r-1))
    (ok : 1 ≤ ((s:ℝ)+1)*δ) : beta r δ ≤ second r s δ :=
  min'_le _ _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega),s0,s1,ok⟩))))

structure Shape (s : ℝ) (a b : ℝ) : Prop where
  nb : 0 ≤ b
  ba : b ≤ a
  total : a+s*b=1

lemma little_data (sp : 0 < s) (up : δ ≤ 1) (ok : 1 ≤ ((s:ℝ)+1)*δ) :
    Shape s (big s δ) (little s δ) ∧ (big s δ)^2+s*(little s δ)^2=δ := by
  let z := Real.sqrt ((((s:ℝ)+1)*δ-1)/s)
  have p : (0:ℝ) < s := by exact_mod_cast sp
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have z1 : z ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one,(div_le_iff₀ p).mpr (by nlinarith)⟩
  have ze : z^2*s=((s:ℝ)+1)*δ-1 := by
    unfold z
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ok) p.le),div_mul_cancel₀ _ p.ne']
  have rel : ((s:ℝ)+1)*little s δ=1-z :=
    mul_div_cancel₀ _ (by positivity : (s:ℝ)+1 ≠ 0)
  have nb : 0 ≤ little s δ := div_nonneg (sub_nonneg.mpr z1) (by positivity)
  unfold big
  refine ⟨⟨nb,by nlinarith only [rel,z0],by ring⟩,?_⟩
  have zz : z = 1-((s:ℝ)+1)*little s δ := by linarith only [rel]
  rw [zz] at ze
  apply mul_left_cancel₀ (by positivity : (s:ℝ)+1 ≠ 0)
  nlinarith only [ze]

lemma fraction_range (p : 0 < δ) (u : δ ≤ 1) :
    (blocks δ:ℝ)*fraction δ ≤ 1 ∧ 1 ≤ ((blocks δ:ℝ)+1)*fraction δ := by
  let j := (blocks δ:ℝ)
  obtain ⟨pj,hi,_⟩ := blocks_bound p u
  have q : 0 < j := by unfold j; exact_mod_cast pj
  let z := Real.sqrt (j*((j+1)*δ-1))
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have z1 : z ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    change j*δ ≤ 1 at hi
    exact ⟨zero_le_one,by nlinarith only [mul_le_mul_of_nonneg_left hi q.le,hi]⟩
  have h : (j*(j+1))*fraction δ = j+z := mul_div_cancel₀ _ (by positivity : j*(j+1) ≠ 0)
  change j*fraction δ ≤ 1 ∧ 1 ≤ (j+1)*fraction δ
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < j+1)
    nlinarith only [h,z1]
  apply le_of_mul_le_mul_left _ q
  nlinarith only [h,z0]

lemma phi_best (j m : ℕ) (t0 : 0 ≤ t) (l : (j:ℝ)*t ≤ 1)
    (h : 1 ≤ ((j:ℝ)+1)*t) : phi j 1 t ≤ phi m 1 t := by
  unfold phi
  rcases lt_trichotomy j m with e|e|e
  · have g : (j:ℝ)+1 ≤ m := by exact_mod_cast (show j+1 ≤ m from e)
    have z : 0 ≤ ((m:ℝ)+j+1)*t-2 := by
      nlinarith only [mul_le_mul_of_nonneg_right g t0,h]
    have w : 0 ≤ (m:ℝ)-j := by linarith
    nlinarith only [mul_nonneg (mul_nonneg w t0) z]
  · rw [e]
  have g : (m:ℝ)+1 ≤ j := by exact_mod_cast (show m+1 ≤ j from e)
  have z : 0 ≤ 2-((m:ℝ)+j+1)*t := by
    nlinarith only [mul_le_mul_of_nonneg_right g t0,l]
  have w : 0 ≤ (j:ℝ)-m := by linarith
  nlinarith only [mul_nonneg (mul_nonneg w t0) z]

lemma capped_lower (p : 0 < δ) (u : δ ≤ 1) (l : (j:ℝ)*t ≤ 1)
    (h : 1 ≤ ((j:ℝ)+1)*t) (g : δ ≤ phi j 1 t) : fraction δ ≤ t := by
  have tp : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
  by_contra! e
  obtain ⟨m,b⟩ := inverse_step (blocks_bound p u).1 (invert p u).le tp e
  exact b.not_ge (g.trans (phi_best j m tp.le l h))

lemma low_case (p : 0 < δ) (u : δ ≤ 1) (h : ((s:ℝ)+1)*δ ≤ 1) :
    ((s:ℝ)+1)*fraction δ ≤ 1 := by
  have b := (blocks_bound p u).2.2
  have g : (s:ℝ)+1 ≤ blocks δ := by
    have e : s <  blocks δ := by
      by_contra! q
      have j : (blocks δ:ℝ) ≤ s := by exact_mod_cast q
      nlinarith only [h,b,mul_le_mul_of_nonneg_right j p.le]
    exact_mod_cast (show s+1 ≤ blocks δ from e)
  exact (mul_le_mul_of_nonneg_right g (fraction_pos p u).le).trans (fraction_range p u).1

end GreenProfile
end

/- ## Monotonicity of one-large-group lists -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {s r z a b c d t δ : ℝ}

lemma Shape.min (h : Shape s a b) (p : 0 <  s) : 1 ≤ (s+1)*a := by
  nlinarith only [h.total, mul_le_mul_of_nonneg_left h.ba p.le]

lemma Shape.anti (h : Shape s a b) (g : Shape s c d) (p : 0 <  s)
    (w : a ≤ c) : d ≤ b := by
  apply le_of_mul_le_mul_left _ p
  linarith only [w,h.total,g.total]

lemma Shape.cost (h : Shape s a b) (g : Shape s c d) (p : 0 <  s)
    (w : a ≤ c) (u : z ≤ s) : a^2+z*b^2 ≤ c^2+z*d^2 := by
  have e := h.anti g p w
  have l : 0 ≤ a+c-(b+d) := by linarith only [h.ba,g.ba]
  have z0 := sq_le_sq₀ g.nb h.nb |>.mpr e
  have eq : c-a=s*(b-d) := by linarith only [h.total,g.total]
  nlinarith only [mul_nonneg (sub_nonneg.mpr w) l,
    congrArg (·*(b+d)) eq,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr z0)]

lemma Shape.compare (h : Shape s a b) (g : Shape t c d) (p : 0 < s)
    (le : s ≤ t) (e : a^2+s*b^2 ≤ c^2+t*d^2) : a ≤ c := by
  by_contra! w
  have db : d-b ≤ (a-c)/s := by
    apply (le_div_iff₀ p).mpr
    nlinarith only [h.total,g.total,mul_le_mul_of_nonneg_right le g.nb]
  have db' : s*(d-b) ≤ a-c := by rw [mul_comm];exact (le_div_iff₀ p).mp db
  have q : 0 <  a-b ∨ 0 <  c-d := by
    by_contra! same
    have x : a=b := le_antisymm (by linarith) h.ba
    have y : c=d := le_antisymm (by linarith) g.ba
    have e1 : a^2+s*b^2=a := by
      have m := congrArg (·*a) h.total
      rw [← x] at m ⊢
      nlinarith only [m]
    have e2 : c^2+t*d^2=c := by
      have m := congrArg (·*c) g.total
      rw [← y] at m ⊢
      nlinarith only [m]
    linarith only [e,e1,e2,w]
  have gap : 0 < a+c-(b+d) := by rcases q with u|u <;> linarith only [h.ba,g.ba,u]
  have u : c^2+t*d^2 = c^2+(1-c)*d := by nlinarith only [congrArg (·*d) g.total]
  have v : a^2+s*b^2 = a^2+(1-a)*b := by nlinarith only [congrArg (·*b) h.total]
  have aux : (1-a)*(d-b) ≤ (a-c)*b := by
    nlinarith only [mul_le_mul_of_nonneg_right db' h.nb,congrArg (·*(d-b)) h.total]
  nlinarith only [u,v,e,aux,mul_pos (sub_pos.mpr w) gap]

lemma Shape.far (h : Shape s a b) (g : Shape t c d) (p : 0 < s)
    (le : s ≤ t) (z0 : 0 ≤ z) (wide : 2*z ≤ s)
    (e : a^2+s*b^2 = c^2+t*d^2) :
    a^2+z*b^2 ≤ c^2+z*d^2 := by
  have ac := h.compare g p le e.le
  have bd : d ≤ b := by
    apply le_of_mul_le_mul_left _ p
    nlinarith only [h.total,g.total,ac,mul_le_mul_of_nonneg_right le g.nb]
  have zlim : z*(b+d) ≤ 1-a := by
    nlinarith only [mul_le_mul_of_nonneg_left bd z0,mul_le_mul_of_nonneg_right wide h.nb,h.total]
  have v : (1-a)*(b-d) ≤ c^2-a^2 := by
    nlinarith only [e,mul_le_mul_of_nonneg_right ac g.nb,congrArg (·*b) h.total,congrArg (·*d) g.total]
  nlinarith only [v,mul_le_mul_of_nonneg_right zlim (sub_nonneg.mpr bd)]

end GreenProfile
end

/- ## Reducing to a finite family of shapes -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {r j s : ℕ} {a b x δ : ℝ}

lemma at_block (p : 0 < δ) (u : δ ≤ 1) (rp : 1 ≤ r) (wide : 2*r ≤ blocks δ + 1)
    (shape : Shape (blocks δ) a b) (data : a^2+(blocks δ:ℝ)*b^2=δ) :
    (r:ℝ)*(fraction δ)^2 ≤ a^2+(r-1:ℝ)*b^2 := by
  let j := (blocks δ:ℝ)
  let x := fraction δ
  have jp : 0 < j := by unfold j;exact_mod_cast (blocks_bound p u).1
  have ww : 2*(r:ℝ) ≤ j+1 := by unfold j; exact_mod_cast wide
  have lo : (1:ℝ) ≤ r := by exact_mod_cast rp
  have eq : a+j*b=1 := shape.total
  have p1 : 1 ≤ (j+1)*x := (fraction_range p u).2
  have bx : b ≤ x := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 <  j+1)
    nlinarith only [p1,eq,shape.ba]
  have px : 0 ≤ x := (fraction_pos p u).le
  have val : j*x^2+(1-j*x)^2=δ := invert p u
  change a^2+j*b^2=δ at data
  have factor : j*(x-b)*((j+1)*(x+b)-2)=0 := by
    have e : a=1-j*b := by linarith
    rw [e] at data
    nlinarith only [data,val]
  have gap : ((r:ℝ)-1)*(x-b) ≤ a-x := by
    rcases (mul_eq_zero.mp factor) with f|f
    · have h := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left jp.ne')
      rw [h];simp [shape.ba]
    nlinarith only [mul_le_mul_of_nonneg_right ww (sub_nonneg.mpr bx),f,eq]
  have ax : x ≤ a := by
    have z := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr bx)
    linarith only [z,gap]
  change (r:ℝ)*x^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right gap (add_nonneg px shape.nb),
    mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr shape.ba)]

lemma truncate (p : 0 < δ) (up : δ ≤ 1) (rp : 2 ≤ r) (rs : r ≤ s)
    (ok : 1 < ((s:ℝ)+1)*δ) : beta r δ ≤ second r s δ := by
  by_cases small : s ≤ 2*(r-1)
  · exact beta_second (by omega) rs small ok.le
  obtain ⟨pj,lim,low⟩ := blocks_bound p up
  obtain ⟨shape,eq⟩ := little_data (by omega : 0 < s) up ok.le
  have z : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ r))
  have smallj : blocks δ ≤ s := by
    by_contra! h
    have j : (s:ℝ)+1 ≤ blocks δ := by exact_mod_cast (show s+1 ≤ blocks δ from h)
    exact ok.not_ge ((mul_le_mul_of_nonneg_right j p.le).trans lim)
  by_cases dom : blocks δ ≤ 2*(r-1)
  · let l := 2*(r-1)
    have h : 1 ≤ ((l:ℝ)+1)*δ := low.le.trans
      (mul_le_mul_of_nonneg_right (by gcongr) p.le)
    obtain ⟨e,g⟩ := little_data (by unfold l;omega : 0 < l) up h
    apply (beta_second (by omega : 1 ≤ r) (by unfold l;omega : r ≤ l) le_rfl h).trans
    apply e.far shape (by exact_mod_cast (by unfold l; omega : 0 < l))
      (by exact_mod_cast (by unfold l; omega : l ≤ s)) z _ (g.trans eq.symm)
    unfold l
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_ofNat]
  have bound : 2*(r:ℝ)-2 ≤ blocks δ := by
    have t : 2*(r:ℝ) ≤ (blocks δ:ℝ)+2 := by exact_mod_cast (by omega : 2*r ≤ blocks δ+2)
    linarith only [t]
  have j0 : 1 ≤ ((blocks δ:ℝ)+1)*δ := low.le
  obtain ⟨e,g⟩ := little_data pj up j0
  apply (beta_eq_block r δ).trans
  apply (at_block p up (by omega : 1 ≤ r) (by omega) e g).trans
  exact e.far shape (by exact_mod_cast pj) (by exact_mod_cast smallj) z
    (by linarith only [bound]) (g.trans eq.symm)

end GreenProfile
end

/- ## Extrema of the square-sum problem -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {r s : ℕ} {a b δ : ℝ}

lemma periphery (p : 0 < δ) (up : δ ≤ 1) (rp : 2 ≤ r) (rs : r ≤ s) (shape : Shape s a b)
    (bound : δ ≤ a^2+s*b^2) : beta r δ ≤ a^2+(r-1:ℝ)*b^2 := by
  have sp : 0 < s := by omega
  have p' : (0:ℝ) < s := by exact_mod_cast sp
  have one : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have size : (r:ℝ)-1 ≤ s := by
    have le : (r:ℝ) ≤ s := by exact_mod_cast rs
    linarith
  by_cases ok : 1 < ((s:ℝ)+1)*δ
  · obtain ⟨e,g⟩ := little_data sp up ok.le
    exact (truncate p up rp rs ok).trans (e.cost shape p' (e.compare shape p' le_rfl
      (g.le.trans bound)) size)
  let c := 1/((s:ℝ)+1)
  have z : ((s:ℝ)+1)*c=1 := mul_div_cancel₀ _ (by positivity)
  have small : fraction δ ≤ c := le_of_mul_le_mul_left
    ((low_case p up (le_of_not_gt ok)).trans z.ge) (by positivity)
  have m : Shape s c c := ⟨by unfold c;positivity,le_rfl,by nlinarith only [z]⟩
  have ac : c ≤ a := le_of_mul_le_mul_left (z.le.trans (shape.min p')) (by positivity)
  exact (beta_eq_block r δ).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (fraction_pos p up).le small 2) (Nat.cast_nonneg _)).trans
      ((le_of_eq (show (r:ℝ)*c^2 = c^2+(r-1:ℝ)*c^2 by ring)).trans (m.cost shape p' ac size)))

lemma uniform_tip (p : 0 < δ) (up : δ ≤ 1) (r s : ℕ) {z v : ℝ}
    (m : ((r:ℝ)+s)*z+v=1) (v0 : 0 ≤ v) (vz : v ≤ z)
    (d : δ ≤ ((r:ℝ)+s)*z^2+v^2) : beta r δ ≤ r*z^2 := by
  have l : ((↑(r+s)):ℝ)*z ≤ 1 := by push_cast;nlinarith only [m,v0]
  have h : 1 ≤ ((↑(r+s)):ℝ)*z+z := by push_cast;nlinarith only [m,vz]
  have g : δ ≤ phi (r+s) 1 z := by
    unfold phi
    rw [Nat.cast_add,show 1-((r:ℝ)+s)*z=v by linarith only [m]]
    exact d
  have sm := capped_lower p up l (by linarith only [h]) g
  exact (beta_eq_block ..).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (fraction_pos p up).le sm 2) (Nat.cast_nonneg _))

end GreenProfile
end

/- ## The boundary values suffice -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {r k : ℕ} {U t δ : ℝ}

lemma case_split (p : 0 < δ) (up : δ ≤ 1) (rp : 2 ≤ r) (pU : 0 ≤ U)
    (ok : t ∈ interval U (r-1:ℝ) k)
    (d : δ ≤ U+extra U (r-1:ℝ) k t) : beta r δ ≤ U := by
  have two : (2:ℝ) ≤ r := by exact_mod_cast rp
  have rr : 0 < (r:ℝ)-1 := by linarith
  obtain ⟨z,h,e,q⟩ := endpoint pU rr (Nat.cast_nonneg k) ok
  have hδ := d.trans (add_le_add_right e U)
  obtain ⟨⟨z0,_⟩,le,lo,hi⟩ := mem_interval.mp h
  have sq := large_sq pU z0 le
  let A := large U (r-1:ℝ) z
  let v := last U (r-1:ℝ) k z
  have eq : U = A^2+((r:ℝ)-1)*z^2 := by unfold A;rw [sq];ring
  have total : A+((r:ℝ)-1+k)*z+v=1 := by unfold v A last; ring
  change δ ≤ U+(k*z^2+v^2) at hδ
  rcases q with a|a|a
  · have az : A=z := a
    have mark : ((r:ℝ)+k)*z+v=1 := by nlinarith only [az,total]
    have big : δ ≤ ((r:ℝ)+k)*z^2+v^2 := by rw [az] at eq; nlinarith only [hδ,eq]
    apply (uniform_tip p up r k mark lo hi big).trans
    rw [eq,az]
    exact le_of_eq (by ring)
  · change v=0 at a
    by_cases qk : k=0
    · exact (beta_le ..).trans (by simpa [qk,a] using hδ)
    let s := r-1+k
    have cs : (s:ℝ)=(r:ℝ)-1+k := by
      unfold s
      rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
    rw [eq]
    apply periphery p up rp (by unfold s;omega : r ≤ s)
    · exact ⟨z0,le,by rw [cs];linarith only [a,total]⟩
    rw [cs]
    rw [a] at hδ
    nlinarith only [hδ,eq]
  change v=z at a
  rw [eq]
  apply periphery p up rp (by omega : r ≤ r+k)
  · exact ⟨z0,le,by push_cast; nlinarith only [a,total]⟩
  rw [a] at hδ
  push_cast
  nlinarith only [hδ,eq]

end GreenProfile
end

/- ## Saturating the tail while keeping the first square sum fixed -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {ι : Type} {s h : Finset ι} {f : ι → ℝ} {r : ℕ} {t U S δ : ℝ}

lemma fill (p : 0 < δ) (up : δ ≤ 1) (rp : 2 ≤ r)
    (nn : ∀ i ∈ s, 0 ≤ f i) (cap : ∀ i ∈ s, f i ≤ t)
    (t0 : 0 ≤ t) (low : (r:ℝ)*t ≤ S) (total : ∑ i ∈ s, f i ≤ 1-S)
    (room : (r:ℝ)*t^2 ≤ U) (cost : U ≤ top r S t)
    (high : δ ≤ U + ∑ i ∈ s, (f i)^2) : beta r δ ≤ U := by
  rcases t0.eq_or_lt with z|tp
  · have c := cap_linear nn cap
    rw [← z,zero_mul] at c
    exact (beta_le ..).trans (by linarith only [high,c])
  have pu : 0 ≤ U := le_trans (by positivity) room
  have two : (2:ℝ) ≤ r := by exact_mod_cast rp
  have s1 : S ≤ 1 := by linarith only [total,sum_nonneg nn]
  have t1 : t ≤ 1 := by nlinarith only [two,tp,s1,low,mul_le_mul_of_nonneg_right two tp.le]
  let u := (r:ℝ)-1
  let L := large U u t
  have lim : t ≤ L := by
    have e : t^2 ≤ U-u*t^2 := by unfold u; nlinarith only [room]
    exact (Real.le_sqrt t0 ((sq_nonneg _).trans e)).mpr e
  have enough : L ≤ S-u*t := by
    apply Real.sqrt_le_iff.mpr
    unfold top at cost
    unfold u
    constructor <;> nlinarith only [low,cost,t0]
  let M := 1-L-u*t
  have able : 1-S ≤ M := by unfold M;linarith only [enough]
  have m0 : 0 ≤ M := le_trans (sub_nonneg.mpr s1) able
  let k := ⌊M/t⌋₊
  have k1 : (k:ℝ)*t ≤ M := (le_div_iff₀ tp).mp (Nat.floor_le (by positivity))
  have k2 : M < ((k:ℝ)+1)*t := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one _)
  have last_eq : last U u k t = M-k*t := by unfold last M L;ring
  have ok : t ∈ interval U u k := mem_interval.mpr ⟨⟨t0,t1⟩,lim,by rw [last_eq];linarith,
    by rw [last_eq];nlinarith only [k2]⟩
  apply case_split p up rp pu ok
  apply high.trans
  apply add_le_add_right
  change _ ≤ extra U u k t
  simpa only [phi,extra,last_eq] using capped nn cap t0 (total.trans able) k

lemma head_beta (p : 0 < δ) (up : δ ≤ 1) (rp : 2 ≤ r)
    (nn : ∀ i ∈ s, 0 ≤ f i) (total : ∑ i ∈ s, f i ≤ 1)
    (high : δ ≤ ∑ i ∈ s, (f i)^2)
    (sub : h ⊆ s) (hr : h.card=r)
    (lo : ∀ i ∈ h, t ≤ f i) (hi : ∀ i ∈ s \ h, f i ≤ t) (t0 : 0 ≤ t) :
    beta r δ ≤ ∑ i ∈ h, (f i)^2 := by
  have low : (r:ℝ)*t ≤ ∑ i ∈ h, f i := by
    simpa only [sum_const,nsmul_eq_mul,hr] using sum_le_sum lo
  have room : (r:ℝ)*t^2 ≤ ∑ i ∈ h, (f i)^2 := by
    have q := sum_le_sum (s:=h) (f:=fun _ => t^2) (g:=fun i => (f i)^2)
      (fun i a => pow_le_pow_left₀ t0 (lo _ a) 2)
    simpa only [sum_const,nsmul_eq_mul,hr] using q
  have cost := head_square lo
  rw [hr] at cost
  apply fill p up rp (fun i a => nn _ (mem_sdiff.mp a).1) hi t0 low _ room cost
  · rw [add_comm,sum_sdiff sub]; exact high
  exact le_sub_iff_add_le.mpr ((sum_sdiff sub).le.trans total)

end GreenProfile
end

/- ## Attaining both sharp bounds in the same family -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {ι : Type} {s h w : Finset ι} {f : ι → ℝ} {r : ℕ} {t U δ : ℝ}

lemma dominates (sub : w ⊆ s) (sz : w.card ≤ h.card)
    (lo : ∀ i ∈ h, t ≤ f i) (hi : ∀ i ∈ s \ h, f i ≤ t) (t0 : 0 ≤ t) :
    ∑ i ∈ w, f i ≤ ∑ i ∈ h, f i := by
  have a : ∑ i ∈ w \ h, f i ≤ ((w \ h).card:ℝ)*t := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=w \ h) (g:=fun _ => t)
        (fun i a => hi i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩))
  have b : ((h \ w).card:ℝ)*t ≤ ∑ i ∈ h \ w, f i := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=h \ w) (f:=fun _ => t) (fun i a => lo i (mem_sdiff.mp a).1)
  have ss : (w \ h).card ≤ (h \ w).card := by
    rw [card_sdiff,card_sdiff,inter_comm]
    omega
  have mid := a.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ss) t0).trans b)
  have wl := sum_sdiff (f:=f) (s₁:=w ∩ h) (s₂:=w) inter_subset_left
  have hl := sum_sdiff (f:=f) (s₁:=w ∩ h) (s₂:=h) inter_subset_right
  have wa : w \ (w ∩ h)=w \ h := by ext i;simp
  have ha : h \ (w ∩ h)=h \ w := by ext i;simp
  rw [wa] at wl
  rw [ha] at hl
  linarith only [mid,wl,hl]

lemma top_alpha (p : 0 < δ) (up : δ ≤ 1) (rp : 0 < r)
    (nn : ∀ i ∈ s, 0 ≤ f i) (total : ∑ i ∈ s, f i ≤ 1)
    (high : δ ≤ ∑ i ∈ s, (f i)^2) (u0 : 0 ≤ U)
    (limit : ∀ w ⊆ s, w.card ≤ r → ∑ i ∈ w, f i ≤ U) :
    guarantee r δ ≤ U := by
  by_contra! h
  obtain ⟨c,u,v⟩ := exists_between h
  have cp := u0.trans_lt u
  have q : (0:ℝ)<r := by exact_mod_cast rp
  obtain ⟨sq,lt⟩ := lt_min_iff.mp v
  have e : c/r < fraction δ := (div_lt_iff₀ q).mpr (by rwa [mul_comm])
  obtain ⟨l,pl⟩ := inverse_step (blocks_bound p up).1 (invert p up).le (by positivity) e
  have z : ((r:ℝ)*(c/r))^2 < δ := by
    rw [mul_div_cancel₀ _ q.ne']
    exact (pow_lt_pow_left₀ sq cp.le (by decide : 2≠0)).trans_eq (Real.sq_sqrt p.le)
  obtain ⟨w,ws,sz,wc⟩ := find_head nn total rp l ((max_lt z pl).trans_le high)
  rw [mul_div_cancel₀ _ q.ne'] at wc
  exact (u.trans wc).not_ge (limit w ws sz)

theorem joint (p : 0 < δ) (up : δ ≤ 1) (rp : 0 < r)
    (nn : ∀ i ∈ s, 0 ≤ f i) (total : ∑ i ∈ s, f i ≤ 1)
    (high : δ ≤ ∑ i ∈ s, (f i)^2) :
    ∃ h ⊆ s, h.card ≤ r ∧ guarantee r δ ≤ ∑ i ∈ h, f i ∧
      beta r δ ≤ ∑ i ∈ h, (f i)^2 := by
  by_cases small : s.card ≤ r
  · exact ⟨s,Subset.rfl,small,top_alpha p up rp nn total high (sum_nonneg nn)
      (fun _ a _ => sum_le_sum_of_subset_of_nonneg a (fun i b _ => nn i b)),
      (beta_le ..).trans high⟩
  obtain ⟨h,hs,sz,x,hx,lo,hi⟩ := head_sep (le_of_not_ge small) rp f
  have t0 := nn x (hs hx)
  have pos := sum_nonneg (s:=h) (fun i a => nn _ (hs a))
  have l := top_alpha p up rp nn total high pos
    (fun w a b => dominates a (b.trans sz.ge) lo hi t0)
  refine ⟨h,hs,sz.le,l,?_⟩
  by_cases two : 2 ≤ r
  · exact head_beta p up two nn total high hs sz lo hi t0
  have q : r=1 := by omega
  obtain ⟨x,e⟩ := card_eq_one.mp (sz.trans q)
  subst h
  subst r
  have g : fraction δ ≤ Real.sqrt δ :=
    (Real.le_sqrt (fraction_pos p up).le p.le).mpr (fraction_sq p up)
  simp only [sum_singleton,guarantee,Nat.cast_one,one_mul,min_eq_right g] at l ⊢
  apply (beta_eq_block _ _).trans
  rw [Nat.cast_one,one_mul]
  exact pow_le_pow_left₀ (fraction_pos p up).le l 2

end GreenProfile
end

/- ## Stability under a small error in the square sum -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {ι : Type} {s h : Finset ι} {f : ι → ℝ} {r : ℕ} {u δ : ℝ} {j : ι}

def tilt (f : ι → ℝ) (j : ι) (u : ℝ) (i : ι) := (1-u)*f i + if i=j then u else 0

lemma tilt_sum (f : ι → ℝ) (u : ℝ) (j : ι) (s : Finset ι) :
    ∑ i ∈ s, tilt f j u i = (1-u)*(∑ i ∈ s, f i)+(if j ∈ s then u else 0) := by
  simp [tilt,sum_add_distrib,←mul_sum]

lemma tilt_square (f : ι → ℝ) (u : ℝ) (hj : j ∈ s) :
    ∑ i ∈ s, (tilt f j u i)^2 =
       (1-u)^2*(∑ i ∈ s, (f i)^2) + 2*u*(1-u)*f j+u^2 := by
  have e (i) : (tilt f j u i)^2 = (1-u)^2*(f i)^2 +
      if i=j then 2*u*(1-u)*f j+u^2 else 0 := by
    unfold tilt
    split
    · rename_i h;rw [h];ring
    ring
  simp only [e,sum_add_distrib,←mul_sum,sum_ite_eq',if_pos hj,add_assoc]

lemma tilt_gain (hj : j ∈ s) (p : 0 ≤ u) (b : u ≤ 1)
    (nn : ∀ i ∈ s, 0 ≤ f i) (top : ∀ i ∈ s, f i ≤ f j)
    (tot : ∑ i ∈ s, f i ≤ 1) (d : δ-u^2*(1-δ) ≤ ∑ i ∈ s,(f i)^2) :
    δ ≤ ∑ i ∈ s,(tilt f j u i)^2 := by
  have big := (cap_linear nn top).trans (mul_le_of_le_one_right (nn _ hj) tot)
  rw [tilt_square _ _ hj]
  rcases le_total δ (∑ i ∈ s,(f i)^2) with hi|hi
  · have one : ∑ i ∈ s,(f i)^2 ≤ 1 := big.trans ((single_le_sum nn hj).trans tot)
    nlinarith only [hi,mul_le_mul_of_nonneg_left big
      (show 0 ≤ 2*u*(1-u) from mul_nonneg (by positivity) (sub_nonneg.mpr b)),
      mul_le_mul_of_nonneg_left one (sq_nonneg u)]
  nlinarith only [d,mul_le_mul_of_nonneg_left big
    (show 0 ≤ 2*u*(1-u) from mul_nonneg (by positivity) (sub_nonneg.mpr b)),
    mul_le_mul_of_nonneg_left hi (sq_nonneg u)]

lemma tilt_cost (p : 0 ≤ u) (b : u ≤ 1)
    (nn : ∀ i ∈ s, 0 ≤ f i) (tn : ∀ i ∈ s, tilt f j u i ≤ 1) :
    ∑ i ∈ s, (tilt f j u i)^2 ≤ ∑ i ∈ s, (f i)^2 + 2*u := by
  have e (i) (hi : i ∈ s) : (tilt f j u i)^2 ≤ (f i)^2 + if i=j then 2*u else 0 := by
    have le : tilt f j u i ≤ f i + if i=j then u else 0 :=
      add_le_add_left (mul_le_of_le_one_left (nn _ hi) (by linarith)) _
    have h := tn _ hi
    have z : 0 ≤ tilt f j u i := add_nonneg
      (mul_nonneg (sub_nonneg.mpr b) (nn _ hi)) (by split <;> simp [p])
    split
    · rename_i a
      rw [if_pos a] at le
      rcases le_total (tilt f j u i) (f i) with small|large
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ z small 2) (by positivity)
      nlinarith only [le,h,large,mul_le_mul_of_nonneg_left
        (show tilt f j u i+f i ≤ 2 by linarith) (sub_nonneg.mpr large)]
    rename_i a
    rw [if_neg a,add_zero] at le
    rw [add_zero]
    exact pow_le_pow_left₀ z le _
  apply (sum_le_sum e).trans
  rw [sum_add_distrib,sum_ite_eq']
  split <;> linarith

lemma joint_stable (p : 0 < δ) (up : δ ≤ 1) (rp : 0 < r)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (ne : s.Nonempty)
    (nn : ∀ i ∈ s, 0 ≤ f i) (tot : ∑ i ∈ s, f i ≤ 1)
    (d : δ-u^2*(1-δ) ≤ ∑ i ∈ s,(f i)^2) :
    ∃ h ⊆ s, h.card ≤ r ∧ guarantee r δ-u ≤ ∑ i ∈ h, f i ∧
       beta r δ-2*u ≤ ∑ i ∈ h,(f i)^2 := by
  obtain ⟨j,hj,big⟩ := exists_max_image s f ne
  have pos (i) (a : i ∈ s) : 0 ≤ tilt f j u i := add_nonneg
    (mul_nonneg (sub_nonneg.mpr u1) (nn _ a)) (by split <;> simp [u0])
  have t : ∑ i ∈ s, tilt f j u i ≤ 1 := by
    rw [tilt_sum,if_pos hj]
    nlinarith only [mul_le_mul_of_nonneg_left tot (sub_nonneg.mpr u1)]
  obtain ⟨h,hs,sz,x,y⟩ := joint p up rp pos t (tilt_gain hj u0 u1 nn big tot d)
  have f0 := fun i a => nn i (hs a)
  refine ⟨h,hs,sz,?_,sub_le_iff_le_add.mpr (y.trans (tilt_cost u0 u1 f0
    (fun i a => (single_le_sum pos (hs a)).trans t)))⟩
  apply sub_le_iff_le_add.mpr
  rw [tilt_sum] at x
  apply x.trans
  exact add_le_add (mul_le_of_le_one_left (sum_nonneg f0) (by linarith)) (by split <;> simp [u0])

end GreenProfile
end

/- ## The simultaneous point and whole-triple guarantee -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {A : Finset Pt} {T : Finset Rec} {Q V : Traces} {k r : ℕ} {u δ : ℝ}

def Simultaneous (A : Finset Pt) (T : Finset Rec) (r : ℕ) (x y : ℝ) :=
  ∃ V : Traces, V.card ≤ r ∧ (∀ X ∈ V, Arc A X) ∧
    x ≤ ((V.biUnion id).card:ℝ) ∧ x ≤ ∑ X ∈ V, mass A T V X ∧
    y ≤ ↑(∑ X ∈ V, (inside A T V X).card)

lemma normalize (law : Law k) (p : 0 < δ) (up : δ ≤ 1) (rp : 0 < r)
    (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (arc : ∀ X ∈ Q, Arc A X) (v : Valid A T)
    (big : 0 < A.card)
    (enough : max (δ/2) (δ-u^2*(1-δ)) * (A.card:ℝ)^2 <
      ↑(∑ X ∈ Q, (inside A T Q X).card)) :
    Simultaneous A T r ((guarantee r δ-u)*A.card) ((beta r δ-2*u)*(A.card:ℝ)^2) := by
  let f (X : Finset Pt) := mass A T Q X / A.card
  have n : (0:ℝ) < A.card := by exact_mod_cast big
  have n2 := pow_pos n 2
  have a : ∀ X ∈ Q, 0 ≤ f X := fun _ _ => div_nonneg (Real.sqrt_nonneg _) n.le
  have b : ∑ X ∈ Q, f X ≤ 1 := by
    unfold f
    rw [← sum_div,div_le_iff₀ n,one_mul]
    exact mass_total law arc v
  have e : max (δ/2) (δ-u^2*(1-δ)) < ∑ X ∈ Q, (f X)^2 := by
    simp only [f,div_pow,←sum_div,mass_energy]
    exact (lt_div_iff₀ n2).mpr enough
  obtain ⟨m,h⟩ := max_lt_iff.mp e
  have ne : Q.Nonempty := by
    by_contra v
    rw [not_nonempty_iff_eq_empty.mp v,sum_empty] at m
    linarith
  obtain ⟨V,s,sz,good,hi⟩ := joint_stable p up rp u0 u1 ne a b h.le
  have sub : ∀ X ∈ V, Arc A X := fun X hx => arc X (s hx)
  have x : (guarantee r δ-u)*A.card ≤ ∑ X ∈ V, mass A T V X := by
    unfold f at good
    rw [← sum_div,le_div_iff₀ n] at good
    exact good.trans (sum_le_sum (fun X _ => mass_mono X s))
  refine ⟨V,sz,sub,x.trans (mass_union law sub v),x,?_⟩
  simp only [f,div_pow,←sum_div] at hi
  rw [←mass_energy]
  apply ((le_div_iff₀ n2).mp hi).trans
  exact sum_le_sum (fun X _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (mass_mono X s) 2)

theorem simultaneous (law : Law k) (p : 0 < δ) (up : δ < 1) (rp : 0 < r)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card →
      Simultaneous A T r ((guarantee r δ-ε)*A.card) ((beta r δ-ε)*(A.card:ℝ)^2) := by
  let u := min 1 (ε/2)
  have u0 : 0<u := by unfold u; positivity
  have u1 : u ≤ 1 := min_le_left ..
  have we : 2*u ≤ ε := by linarith only [show u ≤ ε/2 from min_le_right ..]
  have ok : max (δ/2) (δ-u^2*(1-δ)) < δ :=
    max_lt (by linarith) (sub_lt_self _ (mul_pos (pow_pos u0 2) (sub_pos.mpr up)))
  obtain ⟨C,c,h⟩ := tolerance _ _ ok
  obtain ⟨B,N,w⟩ := packed law C c
  refine ⟨N+1,?_⟩
  intro A T a cap v d
  obtain ⟨Q,_,arc,l⟩ := w (by omega) cap v
  obtain ⟨V,sz,sub,points,masses,trips⟩ := normalize law p up.le rp u0.le u1 arc v
    (by omega) (h _ _ _ l d)
  have e : (guarantee r δ-ε)*A.card ≤ (guarantee r δ-u)*A.card :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact ⟨V,sz,sub,e.trans points,e.trans masses,
    (mul_le_mul_of_nonneg_right (sub_le_sub_left we _) (sq_nonneg _)).trans trips⟩

end GreenProfile
end

/- ## Counting each chosen triple just once -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {A : Finset Pt} {T : Finset Rec} {Q V : Traces} {k r : ℕ} {u δ : ℝ}

def carried (A : Finset Pt) (T : Finset Rec) (Q : Traces) :=
  Q.biUnion (inside A T Q)

lemma one_credit (v : Valid A T) (Q : Traces) :
    (carried A T Q).card = ∑ X ∈ Q, (inside A T Q X).card := by
  apply card_biUnion
  intro X hx Y hy ne
  apply disjoint_left.mpr
  intro t a b
  obtain ⟨ta,ts⟩ := mem_filter.mp a
  have one := (v t ta).one
  exact disjoint_left.mp (own_disjoint Q hx hy ne) (ts one) ((mem_filter.mp b).2 one)

lemma carried_subset (A : Finset Pt) (T : Finset Rec) (V : Traces) : carried A T V ⊆ T :=
  biUnion_subset.mpr fun _ _ => filter_subset ..

lemma carried_full {t : Rec} (h : t ∈ carried A T V) :
    ∃ X ∈ V, ∀ z ∈ A, z ∈ line[ℝ,t.1,t.2.1] → z ∈ X ∧ ∀ Y ∈ V, z ∈ Y → Y=X := by
  obtain ⟨X,hx,a⟩ := mem_biUnion.mp h
  refine ⟨X,hx,?_⟩
  intro z az zl
  have e : z ∈ own V X := (mem_filter.mp a).2 (mem_filter.mpr ⟨az,zl⟩)
  obtain ⟨x,n⟩ := mem_sdiff.mp e
  refine ⟨x,?_⟩
  intro Y hy zy
  by_contra v
  exact n (mem_biUnion.mpr ⟨Y,mem_erase.mpr ⟨v,hy⟩,zy⟩)

theorem one_family (law : Law k) (p : 0 < δ) (up : δ < 1) (rp : 0 < r)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, ∀ {A T}, N ≤ A.card → Green69.AtMostOnLine k A → Valid A T →
      δ*(A.card:ℝ)^2 ≤ T.card →
      ∃ V : Traces, V.card ≤ r ∧ (∀ X ∈ V, Arc A X) ∧
        (guarantee r δ-ε)*A.card ≤ ((V.biUnion id).card:ℝ) ∧
        (guarantee r δ-ε)*A.card ≤ ∑ X ∈ V, mass A T V X ∧
        (beta r δ-ε)*(A.card:ℝ)^2 ≤ (carried A T V).card := by
  obtain ⟨N,h⟩ := simultaneous law p up rp ep
  refine ⟨N,?_⟩
  intro A T a cap v d
  obtain ⟨V,l,m,x,y,w⟩ := h a cap v d
  exact ⟨V,l,m,x,y,by rw [one_credit v];exact w⟩

end GreenProfile
end

/- ## The transition in the sharp point bound -/

noncomputable section
open Finset
open scoped Classical

namespace GreenProfile

variable {δ : ℝ} {r j : ℕ}

lemma le_fraction (p : 0 < δ) (u : δ ≤ 1) : δ ≤ fraction δ := by
  obtain ⟨l,h⟩ := fraction_range p u
  have e := invert p u
  unfold phi at e
  nlinarith only [e,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

lemma blocks_ge (p : 0 < δ) (u : δ ≤ 1) (h : j*δ ≤ 1) :
    j ≤ blocks δ := by
  by_contra! e
  have lt := (blocks_bound p u).2.2
  have g : (blocks δ:ℝ)+1 ≤ j := by exact_mod_cast (show blocks δ+1 ≤ j from e)
  exact lt.not_ge ((mul_le_mul_of_nonneg_right g p.le).trans h)

lemma low_square (p : 0 < δ) (u : δ ≤ 1) (h : j*δ ≤ 1) :
    j*(fraction δ)^2 ≤ δ := by
  have b : (j:ℝ) ≤ blocks δ := by exact_mod_cast blocks_ge p u h
  have e := invert p u
  unfold phi at e
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans e.le)

lemma points_sparse (p : 0 < δ) (u : δ ≤ 1) (light : (r:ℝ)^2*δ ≤ 1) :
    guarantee r δ = r*fraction δ := by
  have w := low_square (j:=r^2) p u (by push_cast; exact light)
  rw [guarantee,min_eq_right]
  apply (Real.le_sqrt (mul_nonneg (Nat.cast_nonneg _) (fraction_pos p u).le) p.le).mpr
  rw [mul_pow]
  simpa only [Nat.cast_pow] using w

lemma points_dense (p : 0 < δ) (u : δ ≤ 1) (dense : 1 ≤ (r:ℝ)^2*δ) :
    guarantee r δ = Real.sqrt δ := by
  rw [guarantee,min_eq_left]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_fraction p u) (Nat.cast_nonneg (α:=ℝ) r))
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow]
  exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right dense p.le]⟩

lemma all_small_beta (p : 0 < δ) (u : δ ≤ 1) (r0 : 1 ≤ r)
    (tiny : (2*(r:ℝ)-1)*δ ≤ 1) : beta r δ = r*(fraction δ)^2 := by
  have q : (1:ℝ) ≤ r := by exact_mod_cast r0
  have h : (r:ℝ)*δ ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right q p.le,tiny]
  apply le_antisymm (beta_eq_block ..)
  apply le_min'
  intro b mem
  rcases mem_insert.mp mem with e|m
  · rw [e];exact low_square p u h
  rcases mem_insert.mp m with e|m
  · rw [e]
  obtain ⟨s,hs,rfl⟩ := mem_image.mp m
  obtain ⟨_,rs,sz,ok⟩ := mem_filter.mp hs
  have a : s+1 ≤ 2*r-1 := by omega
  have b : (s:ℝ)+1 ≤ 2*r-1 := by
    have e : (s:ℝ)+1+1 ≤ 2*r := by exact_mod_cast (by omega : s+1+1 ≤ 2*r)
    linarith
  have light := (mul_le_mul_of_nonneg_right b p.le).trans tiny
  obtain ⟨shape,_⟩ := little_data (by omega : 0 < s) u ok
  let c := 1/((s:ℝ)+1)
  have st : 0 < s := by omega
  have sp : (0:ℝ) < s := by exact_mod_cast st
  have z : ((s:ℝ)+1)*c=1 := mul_div_cancel₀ _ (by positivity)
  have small : fraction δ ≤ c := le_of_mul_le_mul_left
    ((low_case p u light).trans z.ge) (by positivity)
  have m : Shape s c c := ⟨by unfold c;positivity,le_rfl,by nlinarith only [z]⟩
  have ac : c ≤ big s δ := le_of_mul_le_mul_left (z.le.trans (shape.min sp)) (by positivity)
  have v : (r:ℝ)-1 ≤ s := by
    have e : (r:ℝ) ≤ s := by exact_mod_cast rs
    linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fraction_pos p u).le small 2)
    (Nat.cast_nonneg _)).trans
    ((le_of_eq (show (r:ℝ)*c^2 = c^2+(r-1:ℝ)*c^2 by ring)).trans (m.cost shape sp ac v))

lemma two_compare (t : 1 ≤ 3*δ) (u : δ ≤ 1) :
    second 2 2 δ ≤ 2*(fraction δ)^2 := by
  have p : 0<δ := by linarith
  obtain ⟨shape,eq⟩ := little_data (s:=2) (by decide) u (by push_cast;linarith)
  let a := big 2 δ
  let b := little 2 δ
  let x := fraction δ
  have total : a + 2*b=1 := by simpa [a,b] using shape.total
  have b0 : 0 ≤ b := shape.nb
  have b1 : b≤a := shape.ba
  have sq : a^2+2*b^2=δ := by simpa [a,b] using eq
  have dx : δ≤x := le_fraction p u
  change _ ≤ 2*x^2
  rw [second]; norm_num
  change a^2+b^2 ≤ _
  rcases le_total (1:ℝ) (2*δ) with large|tiny
  · nlinarith only [sq,sq_nonneg b,mul_le_mul_of_nonneg_right large p.le,
      pow_le_pow_left₀ p.le dx 2]
  have low : 2 ≤ blocks δ := blocks_ge p u (by simpa using tiny)
  by_cases eq2 : blocks δ=2
  · have e := invert p u
    rw [eq2,phi,Nat.cast_ofNat] at e
    change 2*x^2+(1-2*x)^2=δ at e
    have r := (fraction_range p u).1
    rw [eq2,Nat.cast_ofNat] at r
    change 2*x≤1 at r
    have rel : (x-b)*(3*(x+b)-2)=0 := by
      have z : a=1-2*b := by linarith
      rw [z] at sq
      nlinarith only [sq,e]
    have s : 1-2*x ≤ b := by
      rcases mul_eq_zero.mp rel with v|v <;> linarith
    nlinarith only [sq,e,pow_le_pow_left₀ (by linarith : 0≤1-2*x) s 2]
  have high : (3:ℝ) ≤ blocks δ := by exact_mod_cast (by omega : 3≤blocks δ)
  have f : 3*δ ≤ 1 := (mul_le_mul_of_nonneg_right high p.le).trans (blocks_bound p u).2.1
  have same : a=b := by
    have z : (a-b)^2 ≤ 0 := by nlinarith only [sq,f,congrArg (fun z : ℝ => z^2) total]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))
  rw [same] at total ⊢
  nlinarith only [pow_le_pow_left₀ b0 (show b ≤ x by linarith) 2]

theorem two_dense (t : 1 ≤ 3*δ) (u : δ ≤ 1) :
    beta 2 δ = δ - ((1-Real.sqrt ((3*δ-1)/2))/3)^2 := by
  have ok : 1 ≤ ((2:ℕ)+1:ℝ)*δ := by norm_num;linarith
  obtain ⟨_,eq⟩ := little_data (s:=2) (by decide) u ok
  have w : second 2 2 δ=δ-(little 2 δ)^2 := by
    unfold second
    norm_num at eq ⊢
    linarith
  have e : little 2 δ=(1-Real.sqrt ((3*δ-1)/2))/3 := by unfold little;norm_num
  rw [←e,←w]
  apply le_antisymm (beta_second (by decide) le_rfl (by decide) ok)
  apply le_min'
  intro b mem
  rcases mem_insert.mp mem with z|m
  · rw [z,w];nlinarith
  rcases mem_insert.mp m with z|m
  · rw [z,Nat.cast_ofNat];exact two_compare t u
  obtain ⟨s,h,rfl⟩ := mem_image.mp m
  have g := (mem_filter.mp h).2
  rw [show s=2 by omega]

end GreenProfile
end
