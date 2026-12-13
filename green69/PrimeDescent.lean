import PrimeClasses

/-! # Counting pairs with a large divisor made from intermediate primes

For the quotient by d, a fixed divisor shared by a class of marks,
allow the next prime to be any prime in a specified interval, even
one already dividing d. Recursing on the classes for d times the
new prime keeps the natural exponent three halves of the class size.
The price for each interval is summable. Only subsets much larger
than the error for singular determinants require the sampling estimate.

See GreenContent.Space.medium and Space.middle_bound. The threshold
roof j is 2^(1024*j), with a saving of 2^j in the count. The abstract
Local hypothesis is a uniform version of the determinant estimate.
This part uses PrimeClasses.lean.
-/

/- # Partitioning primes into intervals -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}

/-- A budget of r steps covers factors of size up to this scale. -/
def roof (r : ℕ) := (2^r)^1024

def zone (L i : ℕ) := (range (roof (i+1))).filter fun p =>
  Nat.Prime p ∧ L ≤ 2^i ∧ roof i ≤ p

def middle (L j f : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ f →
  ∃ i ∈ range j, p ∈ zone L i

def cut (L : ℕ) := (2*L)^1024

lemma roof_pos (r : ℕ) : 0 < roof r := by unfold roof;positivity

lemma roof_strict {l : ℕ} (h : i < l) : roof i < roof l :=
  Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by decide) h) (by decide)

lemma roof_mono (h : i ≤ j) : roof i ≤ roof j :=
  Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h) _

lemma roof_add (i j : ℕ) : roof (i+j)=roof i*roof j := by
  rw [roof,roof,roof,pow_add,mul_pow]

lemma zone_size (low : 2^1024 ≤ L) (h : L ≤ 2^i) : (zone L i).card ≤ (2^i)^1025 := by
  apply (card_filter_le ..).trans
  rw [card_range,roof,pow_succ (2:ℕ) i,mul_pow,pow_succ (2^i) 1024]
  exact Nat.mul_le_mul_left _ (low.trans h)

lemma zone_info (h : p ∈ zone L i) :
    Nat.Prime p ∧ L ≤ 2^i ∧ roof i ≤ p ∧ p < roof (i+1) := by
  obtain ⟨q,a,b,c⟩ := mem_filter.mp h
  exact ⟨a,b,c,mem_range.mp q⟩

lemma zone_exists (hp : Nat.Prime p) (h : cut L < p) (q : p < roof j) :
    ∃ i ∈ range j, p ∈ zone L i := by
  let i := Nat.findGreatest (fun i => roof i ≤ p) j
  have z : roof 0 ≤ p := by simpa [roof] using (show 1 ≤ p from hp.pos)
  have b : roof i ≤ p := Nat.findGreatest_spec (P:=fun t => roof t ≤ p) (Nat.zero_le j) z
  have c : i < j := lt_of_not_ge (fun e => q.not_ge ((roof_mono e).trans b))
  have a : p < roof (i+1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P:=fun t => roof t ≤ p) (Nat.lt_succ_self i) c)
  have f : L ≤ 2^i := by
    by_contra! no
    apply h.not_ge
    apply a.le.trans
    unfold roof cut
    rw [pow_succ (2:ℕ) i,mul_comm (2^i)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ no.le) _
  exact ⟨i,mem_range.mpr c,mem_filter.mpr ⟨mem_range.mpr a,hp,f,b⟩⟩

lemma middle.of_dvd {f t : ℕ} (h : middle L j f) (dvd : t ∣ f) : middle L j t :=
  fun p hp u => h p hp (dvd_trans u dvd)

lemma middle.step {f : ℕ} (h : middle L j f) (pr : 0 < r) (big : roof r ≤ f) :
    ∃ i ∈ range j, ∃ p ∈ zone L i, ∃ t, f=p*t ∧ middle L j t ∧ roof (r-(i+1)) ≤ t := by
  have u : 1 < f := by
    have e := (roof_strict pr).trans_le big
    simpa [roof] using e
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (ne_of_gt u)
  obtain ⟨i,hi,z⟩ := h p hp dv
  obtain ⟨t,rfl⟩ := dv
  refine ⟨i,hi,p,z,t,rfl,h.of_dvd (dvd_mul_left ..),?_⟩
  rcases le_total (i+1) r with left|right
  · have c := (zone_info z).2.2.2.le
    have w : roof (i+1+(r-(i+1))) ≤ p*t := by rw [Nat.add_sub_of_le left];exact big
    rw [roof_add] at w
    exact Nat.le_of_mul_le_mul_left (w.trans (Nat.mul_le_mul_right _ c)) (roof_pos _)
  rw [Nat.sub_eq_zero_of_le right]
  have zt : 0 < t := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u)
  simpa [roof] using (show 1 ≤ t from zt)

end GreenContent
end

/- # Descend by one prime factor and sum over all of its classes -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}

/-- Distinct pairs for which the quotient of the content by d has
a divisor of size at least roof r supported on the selected primes. -/
def rich (S : Finset α) (g : α → α → ℕ) (L j d r : ℕ) :=
  S.offDiag.filter fun t => ∃ f, d*f ∣ g t.1 t.2 ∧ roof r ≤ f ∧ middle L j f

def children (S : Finset α) (g : α → α → ℕ) (L j d r i : ℕ) :=
  (cells S g d (zone L i)).biUnion fun a => rich a.2 g L j (d*a.1) (r-(i+1))

lemma Space.cover (s : Space S g L B) (d j : ℕ) (rp : 0 < r) :
    rich S g L j d r ⊆ (range j).biUnion (children S g L j d r) := by
  intro t ht
  obtain ⟨hq,f,dv,b,mi⟩ := mem_filter.mp ht
  obtain ⟨x,y,ne⟩ := mem_offDiag.mp hq
  obtain ⟨i,hi,p,hp,u,rfl,hm,hu⟩ := mi.step rp b
  rw [← mul_assoc] at dv
  obtain ⟨a,ha,pe,hxy⟩ := s.found hp x y ne (dvd_trans (dvd_mul_right ..) dv)
  rw [← pe] at dv
  exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
    ⟨a,ha,mem_filter.mpr ⟨hxy,u,dv,hu,hm⟩⟩⟩

lemma children_le (S : Finset α) (g : α → α → ℕ) (L j d r i : ℕ) :
    ((children S g L j d r i).card:ℝ) ≤
      ∑ a ∈ cells S g d (zone L i), ((rich a.2 g L j (d*a.1) (r-(i+1))).card:ℝ) := by
  exact_mod_cast (card_biUnion_le (s:=cells S g d (zone L i))
    (t:=fun a => rich a.2 g L j (d*a.1) (r-(i+1))))

lemma Space.descend (s : Space S g L B) (d j : ℕ) (rp : 0 < r) :
    ((rich S g L j d r).card:ℝ) ≤ ∑ i ∈ range j, ((children S g L j d r i).card:ℝ) := by
  exact_mod_cast ((card_le_card (s.cover d j rp)).trans card_biUnion_le)

lemma rich_le (S : Finset α) (g : α → α → ℕ) (L j d r : ℕ) :
    (rich S g L j d r).card ≤ S.card^2 := by
  apply (card_le_card (filter_subset ..)).trans
  rw [offDiag_card,sq]
  exact Nat.sub_le ..

def price (B n : ℕ) : ℝ := √(B:ℝ) * ((n:ℝ) * √(n:ℝ))

lemma price_nonneg (B n : ℕ) : 0 ≤ price B n := by unfold price;positivity

lemma easy_price (h : 2^(2*r)*d*n ≤ B) :
    2^r*√(d:ℝ)*(n:ℝ)^2 ≤ price B n := by
  have a : (2:ℝ)^(2*r)*d*n ≤ B := by exact_mod_cast h
  apply le_of_sq_le_sq _ (price_nonneg B n)
  unfold price
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [mul_comm 2 r,pow_mul] at a
  exact (le_of_eq (by ring :
    ((2:ℝ)^r)^2*(d:ℝ)*((n:ℝ)^2)^2 = (((2:ℝ)^r)^2*d*n)*(n:ℝ)^3)).trans
    ((mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (n:ℝ)^3)).trans (le_of_eq (by ring)))

lemma easy (S : Finset α) (g : α → α → ℕ) (L j : ℕ) (h : 2^(2*r)*d*S.card ≤ B) :
    2^r*√(d:ℝ)*(rich S g L j d r).card ≤ price B S.card := by
  have b : ((rich S g L j d r).card:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast rich_le S g L j d r
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (easy_price h)

lemma Space.zero (s : Space S g L B) (j : ℕ) (dp : 0 < d) (same : together g d S) :
    2^0*√(d:ℝ)*(rich S g L j d 0).card ≤ price B S.card := by
  by_cases q : 2 ≤ S.card
  · apply easy
    simpa using s.cap d dp S (Subset.rfl) q same
  have e : rich S g L j d 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨x,y,z⟩ := mem_offDiag.mp (mem_filter.mp ht).1
    exact q (one_lt_card.mpr ⟨_,x,_,y,z⟩)
  simpa [e] using price_nonneg B S.card

end GreenContent
end

/- # A summable bound for the cost of one prime interval -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}

lemma recover_scale (i r : ℕ) :
    (2:ℝ)^r ≤ (2*2^i)*(2:ℝ)^(r-(i+1)) := by
  rw [mul_comm 2,← pow_succ,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma raise_price {f n : ℕ}
    (h : 2^(r-(i+1))*√((d*p:ℕ):ℝ)*f ≤ price B n) (lp : roof i ≤ p) :
    ((2:ℝ)^i)^512*(2^r*√(d:ℝ)*f) ≤ (2*2^i)*price B n := by
  have b : ((2:ℝ)^i)^512 ≤ √(p:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast lp
  calc
    _ ≤ √(p:ℝ)*((2*2^i)*2^(r-(i+1))*√(d:ℝ)*f) := by
      have q := recover_scale i r
      gcongr
    _ = (2*2^i)*(2^(r-(i+1))*√((d*p:ℕ):ℝ)*f) := by
      rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

omit [DecidableEq α] in
lemma price_sum (B : ℕ) (F : Finset (ℕ × Finset α)) :
    ∑ a ∈ F, price B a.2.card = √(B:ℝ)*expense F := by
  simp only [expense,price,mul_sum]

lemma pay_bin {w x : ℝ} (vp : 2 ≤ w)
    (h : w^512*x ≤ 2*w*(√(B:ℝ)*(2*(w^506*n*√(n:ℝ))))) :
    x ≤ price B n/(2*w) := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < w^512 by positivity)
  have f : 8*w^508 ≤ w^512 := calc
    _ ≤ w^4*w^508 := mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (8:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) vp _)) (by positivity)
    _ = w^512 := by ring
  calc
    _ = (w^512*x)*(2*w) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*w)).trans
      ((le_of_eq (by unfold price;ring :
         2*w*(√(B:ℝ)*(2*(w^506*n*√(n:ℝ))))*(2*w) = 8*w^508*price B n)).trans
         (mul_le_mul_of_nonneg_right f (price_nonneg B n)))

lemma Space.one_bin (s : Space S g L B) (low : 2^1024 ≤ L)
    (sn : 0 < S.card) (di : L ≤ 2^i → Detect S g (2^i))
    (ih : ∀ a ∈ cells S g d (zone L i), 2^(r-(i+1))*√((d*a.1:ℕ):ℝ)*
      (rich a.2 g L j (d*a.1) (r-(i+1))).card ≤ price B a.2.card) :
    2^r*√(d:ℝ)*(children S g L j d r i).card ≤ price B S.card/(2:ℝ)^(i+1) := by
  let V := cells S g d (zone L i)
  by_cases lg : L ≤ 2^i
  · have vp : 2 ≤ 2^i := le_trans (Nat.le_self_pow (by decide : 1024 ≠ 0) 2) (low.trans lg)
    have cost := s.cost (fun _ q => (zone_info q).1) vp lg (zone_size low lg) (di lg) sn d
    rw [pow_succ,mul_comm _ (2:ℝ)]
    apply pay_bin (by exact_mod_cast vp)
    have l := children_le S g L j d r i
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left l (by positivity)) (by positivity))
    rw [mul_sum,mul_sum]
    have w := sum_le_sum (s:=V) (fun a ha =>
      raise_price (ih a ha) (zone_info (cells_mem ha).1).2.2.1)
    rw [← mul_sum _ _ (2*(2:ℝ)^i),price_sum] at w
    push_cast at cost
    exact w.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left cost (by positivity)) (by positivity))
  have no : zone L i = ∅ :=
    eq_empty_of_forall_notMem fun _ e => lg (zone_info e).2.1
  simpa [children,cells,no] using
    (div_nonneg (price_nonneg B S.card) (by positivity : 0 ≤ (2:ℝ)^(i+1)))

lemma dyadic_price {x : ℝ} (xp : 0 ≤ x) (j : ℕ) :
    ∑ i ∈ range j, x/(2:ℝ)^(i+1) ≤ x := by
  have e : ∑ i ∈ range j, x/(2:ℝ)^(i+1) = x-x/2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,ih,pow_succ]
      field_simp
      ring
  rw [e]
  exact sub_le_self _ (by positivity)

end GreenContent
end

/- # Induction for intermediate prime divisors -/

noncomputable section
open scoped Classical
open Finset

namespace GreenContent

open Real
variable {α : Type} [DecidableEq α] {S T C : Finset α} {x y z : α} {g : α → α → ℕ}
    {L B d p i r j v n U H M W : ℕ} {P : Finset ℕ}
    {F : Finset (ℕ × Finset α)} {a b : ℕ × Finset α}

/-- The sampling estimate is needed only on large subsets. -/
def Local (S : Finset α) (g : α → α → ℕ) (L B j : ℕ) :=
  ∀ T ⊆ S, B ≤ (2^j)^1026*T.card → ∀ v, L ≤ v → v ≤ 2^j → Detect T g v

lemma Space.medium (s : Space S g L B) (di : Local S g L B j) (low : 2^1024 ≤ L)
    (dp : 0 < d) (same : together g d S) (cond : d*roof r ≤ roof j) :
    2^r*√(d:ℝ)*(rich S g L j d r).card ≤ price B S.card := by
  induction r using Nat.strong_induction_on generalizing S d with
  | h r ih =>
    rcases Nat.eq_zero_or_pos r with e|rp
    · subst r
      exact s.zero j dp same
    by_cases small : 2^(2*r)*d*S.card ≤ B
    · exact easy S g L j small
    have sn : 0 < S.card := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (lt_of_not_ge small))
    have rj : r ≤ j := le_of_not_gt fun q =>
      (roof_strict q).not_ge ((Nat.le_mul_of_pos_left _ dp).trans cond)
    have dj : d ≤ roof j := (Nat.le_mul_of_pos_right _ (roof_pos _)).trans cond
    have scale : 2^(2*r)*d ≤ (2^j)^1026 := calc
      _ ≤ 2^(2*j)*roof j := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ rj)) dj
      _ = (2^j)^1026 := by rw [mul_comm 2 j,pow_mul,roof,← pow_add]
    have big := (lt_of_not_ge small).le.trans (Nat.mul_le_mul_right S.card scale)
    apply le_trans (mul_le_mul_of_nonneg_left (s.descend d j rp) (by positivity))
    rw [mul_sum]
    apply le_trans _ (dyadic_price (price_nonneg B S.card) j)
    apply sum_le_sum
    intro i hi
    have ij := (mem_range.mp hi).le
    apply s.one_bin low sn (fun q => di S Subset.rfl big _
      q (Nat.pow_le_pow_right (by decide) ij))
    intro a ha
    obtain ⟨hp,sub,_⟩ := cells_mem ha
    have ps := (zone_info hp).1.pos
    rcases le_total r (i+1) with right|left
    · rw [Nat.sub_eq_zero_of_le right]
      exact (s.mono sub).zero j (Nat.mul_pos dp ps) (s.cell ha)
    have next : (d*a.1)*roof (r-(i+1)) ≤ roof j := by
      rw [mul_assoc]
      apply le_trans _ cond
      apply Nat.mul_le_mul_left
      apply (Nat.mul_le_mul_right _ (zone_info hp).2.2.2.le).trans
      rw [← roof_add,Nat.add_sub_of_le left]
    exact ih _ (by omega : r-(i+1) < r) (s.mono sub)
      (fun V q => di V (q.trans sub)) (Nat.mul_pos dp ps) (s.cell ha) next

lemma price_le (h : n ≤ B) : price B n ≤ (B:ℝ)*n := by
  have b : √(n:ℝ) ≤ √(B:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h)
  calc
    _ ≤ √(B:ℝ)*((n:ℝ)*√(B:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)
    _ = √(B:ℝ)^2*n := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

theorem Space.middle_bound (s : Space S g L B) (di : Local S g L B j)
    (low : 2^1024 ≤ L) (n : S.card ≤ B) :
    2^j*(rich S g L j 1 j).card ≤ B*S.card := by
  have h := s.medium di low (by decide : 0<1) (fun _ _ _ _ => one_dvd _)
    (show 1*roof j ≤ roof j by rw [one_mul])
  simp only [Nat.cast_one,Real.sqrt_one,mul_one] at h
  exact_mod_cast h.trans (price_le n)

end GreenContent
end
