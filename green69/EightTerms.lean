import ThreeClasses

/-!
# An eight-term identity on the circle

The four reciprocal pairs have sum zero. The first marked
representative has nontrivial m-th power and the product has
trivial m-th power. If the first term cannot cancel across pairs,
the identity comes from a triangle or a regular pentagon.
-/

open scoped ComplexConjugate
noncomputable section
namespace GreenMixing.Cycles

variable {m : ℕ} {a b c d t : ℂ}

def Separate (a b : ℂ) := a+b≠0 ∧ a+b⁻¹≠0

structure Data (m : ℕ) (a b c d : ℂ) : Prop where
  pos : 0 < m
  ev : Even m
  ha : a^(3*m)=1
  hb : b^(3*m)=1
  hc : c^(3*m)=1
  hd : d^(3*m)=1
  nt : a^m ≠ 1
  prod : a^m*b^m*c^m*d^m=1
  sb : Separate a b
  sc : Separate a c
  sd : Separate a d
  zero : tr a+tr b+tr c+tr d=0

def Triangle (a b c d : ℂ) :=
  tr d=0 ∧ (a+b+c=0 ∨ a+b+c⁻¹=0 ∨ a+b⁻¹+c=0)

def Shape (m : ℕ) (a b c d : ℂ) :=
  Triangle a b c d ∨ (¬ 3 ∣ m) ∧ ∃ t : ℂ, Third t ∧ t^m=a^m ∧
    Five (a/t) (b/t) (c/t) (-d) (-d⁻¹)

def Shapes (m : ℕ) (a b c d : ℂ) :=
  Shape m a b c d ∨ Shape m a c d b ∨ Shape m a d b c

lemma rotate (h : Shapes m a c d b) : Shapes m a b c d := by
  unfold Shapes at *
  tauto

lemma two_units (hm : 0 < m)
    (ha : a^m=1) (hb : b^m=1) (hc : c^m=1) (hd : d^m=1)
    (e : a+b=tr c+tr d) (ne : a+b≠0) : b=a⁻¹ := by
  have E := congrArg (conj : ℂ → ℂ) e
  simp only [tr,map_add,map_inv₀,inv_inv,inv_conj hm ha,inv_conj hm hb,
    inv_conj hm hc,inv_conj hm hd] at E
  have f : a⁻¹+b⁻¹=a+b := by
    unfold tr at e
    linear_combination E - e
  have na := nz hm ha
  have nb := nz hm hb
  field_simp at f
  apply eq_inv_of_mul_eq_one_left
  apply mul_left_cancel₀ ne
  linear_combination -f

namespace Data
variable (h : Data m a b c d)
include h

lemma rot : Data m a c d b :=
  ⟨h.pos,h.ev,h.ha,h.hc,h.hd,h.hb,h.nt,by linear_combination h.prod,
    h.sc,h.sd,h.sb,by linear_combination h.zero⟩

lemma prim : Third (a^m) := ⟨by rw [← pow_mul,mul_comm,h.ha],h.nt⟩

lemma two (b1 : b^m=(a^m)⁻¹) (c1 : c^m=1) (d1 : d^m=1) :
    Shapes m a b c d := by
  have cls : Classes m (a^m) (a+b⁻¹) (a⁻¹+b) (tr c+tr d) := by
    have e := h.zero
    unfold tr at e
    refine ⟨by unfold tr; linear_combination e,fun s hs => ?_⟩
    have k := all_powers h.pos h.ha h.hb h.hc h.hd h.zero s hs
    simp only [tr,b1,c1,d1,inv_pow,one_pow,mul_one,mul_inv_rev,inv_inv] at k
    unfold tr
    linear_combination k
  obtain ⟨hk,t,ht,hp,he⟩ := (cls.conclusion h.prim).resolve_left h.sb.2
  have ha : (a/t)^m=1 := by rw [div_pow,hp,div_self h.prim.nonzero]
  have hb : (b⁻¹/t)^m=1 := by rw [div_pow,inv_pow,hp,b1,inv_inv,div_self h.prim.nonzero]
  have nt := ht.nonzero
  have eq : a/t+b⁻¹/t=tr c+tr d := by rw [← add_div,he,mul_div_cancel_left₀ _ nt]
  have ne : a/t+b⁻¹/t≠0 := by rw [← add_div]; exact div_ne_zero h.sb.2 nt
  have inv := two_units h.pos ha hb c1 d1 eq ne
  have u : a+b= -(a/t) := by
    have k := congrArg Inv.inv inv
    simp only [inv_div,div_inv_eq_mul] at k
    have et := ht.quad
    field_simp at k ⊢
    linear_combination -(1+t)*k + (b*t)*et
  rw [inv] at eq ne
  rcases three_traces h.pos hk h.ev ha c1 d1 eq ne with q|q
  · have g : tr (a/t)=tr d := by rw [q,zero_add] at eq; exact eq
    refine .inr (.inr (.inl ⟨q,?_⟩))
    rcases same_trace (nz h.pos ha) (nz h.pos d1) g with r|r
    · exact .inl (by linear_combination u-r)
    · exact .inr (.inr (by linear_combination u-r))
  · have g : tr (a/t)=tr c := by rw [q,add_zero] at eq; exact eq
    refine .inl (.inl ⟨q,?_⟩)
    rcases same_trace (nz h.pos ha) (nz h.pos c1) g with r|r
    · exact .inl (by linear_combination u-r)
    · exact .inr (.inl (by linear_combination u-r))

lemma three (b1 : b^m=a^m) (c1 : c^m=a^m) (d1 : d^m=1) :
    Shapes m a b c d := by
  have cls : Classes m (a^m) (a+b+c) (a⁻¹+b⁻¹+c⁻¹) (tr d) := by
    have e := h.zero
    unfold tr at e
    refine ⟨by unfold tr; linear_combination e,fun s hs => ?_⟩
    have k := all_powers h.pos h.ha h.hb h.hc h.hd h.zero s hs
    simp only [tr,b1,c1,d1,one_pow,mul_one,mul_inv_rev] at k
    unfold tr
    linear_combination k
  left
  rcases cls.conclusion h.prim with e|⟨hk,t,ht,hp,he⟩
  · have eq := congrArg (conj : ℂ → ℂ) e
    have p : 0 < 3*m := by have := h.pos; omega
    rw [map_add,map_add,inv_conj p h.ha,inv_conj p h.hb,inv_conj p h.hc,map_zero] at eq
    exact .inl ⟨by linear_combination cls.1 - e - eq,.inl e⟩
  · right
    refine ⟨hk,t,ht,hp,pentagon h.pos hk ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [div_pow,hp,div_self h.prim.nonzero]
    · rw [div_pow,hp,b1,div_self h.prim.nonzero]
    · rw [div_pow,hp,c1,div_self h.prim.nonzero]
    · rw [h.ev.neg_pow,d1]
    · rw [h.ev.neg_pow,inv_pow,d1,inv_one]
    rw [← add_div,← add_div,he,mul_div_cancel_left₀ _ ht.nonzero]
    unfold tr
    ring

lemma four_classes (b1 : b^m=a^m) (c1 : c^m=(a^m)⁻¹) (d1 : d^m=(a^m)⁻¹) :
    False := by
  have cls : Classes m (a^m) (a+b+c⁻¹+d⁻¹) (a⁻¹+b⁻¹+c+d) 0 := by
    have e := h.zero
    unfold tr at e
    refine ⟨by linear_combination e,fun s hs => ?_⟩
    have k := all_powers h.pos h.ha h.hb h.hc h.hd h.zero s hs
    simp only [tr,b1,c1,d1,inv_pow,mul_inv_rev,inv_inv] at k
    linear_combination k
  have e : a+b+c⁻¹+d⁻¹=0 := by
    rcases cls.conclusion h.prim with l|⟨_,_,_,_,l⟩ <;> simpa using l
  have p := h.pos
  rcases four (show 0 < 3*m by omega) h.ha h.hb
      (by rw [inv_pow,h.hc,inv_one]) (by rw [inv_pow,h.hd,inv_one]) e with g|g|g
  · exact h.sb.1 g
  · exact h.sc.2 g
  · exact h.sd.2 g

/-- Classification up to cyclic permutation of the last three
representatives. The class of a is distinguished. -/
theorem classify : Shapes m a b c d := by
  have hb : (b^m)^3=1 := by rw [← pow_mul,mul_comm,h.hb]
  have hc : (c^m)^3=1 := by rw [← pow_mul,mul_comm,h.hc]
  have z := h.prim
  have fix {r : ℂ} (e : a^m*b^m*c^m*r=1) : d^m=r := by
    have nd : a^m*b^m*c^m≠0 := left_ne_zero_of_mul_eq_one h.prod
    exact mul_left_cancel₀ nd (h.prod.trans e.symm)
  rcases z.classes hb with u|u|u <;> rcases z.classes hc with v|v|v
  · apply rotate
    apply rotate
    exact h.rot.rot.two (fix (by rw [u,v,z.inv]; linear_combination z.cube)) u v
  · apply rotate
    exact h.rot.three v (fix (by rw [u,v]; linear_combination z.cube)) u
  · apply rotate
    exact h.rot.two v (fix (by rw [u,v,z.inv]; linear_combination z.cube)) u
  · apply rotate
    apply rotate
    exact h.rot.rot.three (fix (by rw [u,v]; linear_combination z.cube)) u v
  · exact h.three u v (fix (by rw [u,v]; linear_combination z.cube))
  · exact (h.four_classes u v (fix (by
      rw [u,v,z.inv]; linear_combination ((a^m)^3+1)*z.cube))).elim
  · exact h.two u v (fix (by rw [u,v,z.inv]; linear_combination z.cube))
  · exact (h.rot.four_classes v (fix (by
      rw [u,v,z.inv]; linear_combination ((a^m)^3+1)*z.cube)) u).elim
  · exact (h.rot.rot.four_classes (fix (by
      rw [u,v,z.inv]; linear_combination ((a^m)^3+1)*z.cube)) u v).elim

end Data
end GreenMixing.Cycles
end
