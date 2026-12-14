import NineMatches
import PairGain

/-!
# An unconditional two-mark saving at four fifths

For the precise rich-pair problem of Green 69, and at most four
points per line, the proposed rounded baseline exceeds the largest
cubic size of these examples by exactly two marks. This gives
infinitely many such configurations and a 197-point instance.
-/

noncomputable section
open Finset Complex OrchardSix
open scoped Classical ComplexConjugate

namespace OrchardFour

open Extension

namespace Picture
variable {D : Scale} (C : Picture D) {x y z u v t w c b : ℂ} {p q r : Pt}

lemma vertical (hy : y ∈ D.source) : Vertical C.K (C.red y) (C.blue y) := by
  have g := (mem_sdiff.mp hy).1
  have h := D.gh g
  have e : (C.red y).1=(C.blue y).1 := rfl
  refine ⟨C.a_sub (C.red_mem h),C.b_sub (C.blue_mem g),
    fun eq => C.blue_off g (D.free_label hy) (eq ▸ C.red_mem h),e,?_⟩
  intro r hr eq
  rcases mem_union.mp hr with hu|hw
  · rcases mem_union.mp hu with ha|hb
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact .inl (congrArg C.red ((C.red_show hx).first (C.red_show h) eq))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact .inr (congrArg C.blue ((C.blue_show hx).first (C.red_show h) eq))
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
  exact (D.y_axis g hc ((C.white_show hc).first (C.red_show h) eq).symm).elim

lemma fresh_off (hp : Clean C.K p) (hy : y ∈ D.H) (eq : p.1=(C.red y).1) :
    ¬ OnGraph (C.chart.a^2) p := by
  intro he
  have h := C.on_A (C.red_mem hy)
  unfold OnGraph at he h
  rw [eq] at he
  have pos := den_pos (sq_pos_of_ne_zero C.chart.ne) (C.red y).1
  have same : p.2=(C.red y).2 := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination h-he
  exact hp.fresh ((Prod.ext eq same).symm ▸ C.a_sub (C.red_mem hy))

include C in
theorem improve (hg : 5 ≤ D.g) :
    ∃ L : Finset Pt, L.card=5*D.g+2 ∧ Green69.AtMostOnLine 4 L ∧
      17*D.g^2+15*D.g ≤ Green69.numPairsWithThird L + 48 ∧
      (∃ A ⊆ L, A.card=4*D.g ∧ Green69.OnCubic A) ∧
      ∀ A ⊆ L, Green69.OnCubic A → A.card ≤ 4*D.g := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp
    (show 1 < D.source.card by rw [D.source_card]; omega)
  have xh := D.gh (mem_sdiff.mp hx).1
  have yh := D.gh (mem_sdiff.mp hy).1
  have one : (1:ℂ) ∈ D.H := D.mh.mpr (one_pow _)
  have hr := C.a_sub (C.red_mem one)
  have ar (z : ℂ) (hz : z ∈ D.source) : (C.red z).1≠(C.red 1).1 := by
    intro e
    have t := (C.red_show (D.gh (mem_sdiff.mp hz).1)).first (C.red_show one) e
    exact D.free_label hz (by rw [t,one_pow])
  have apart : (C.red x).1 ≠ (C.red y).1 :=
    fun e => ne ((C.red_show xh).first (C.red_show yh) e)
  obtain ⟨p,q,hp,hq,px,qy,col⟩ := choose_pair C.K (ar x hx) (ar y hy)
  have pq : p≠q := fun e => apart (px.symm.trans ((congrArg Prod.fst e).trans qy))
  let L := extend C.K p q
  have len : L.card=5*D.g+2 := (size hp hq pq).trans (by rw [C.size_K])
  have v := C.vertical hx
  have w := C.vertical hy
  have cap := keep_cap C.cap hp hq (by rw [px]; exact v.room) (by rw [qy]; exact w.room)
  have sl := sub C.K p q
  refine ⟨L,len,cap,?_,⟨C.A,C.a_sub.trans sl,C.size_A,C.cubic_A⟩,?_⟩
  · have gain := upgrade v w hp hq apart px qy hr (ar x hx) (ar y hy) col
    have e : Green69.numPairsWithThird L = (edges L L L).card := by
      unfold Green69.numPairsWithThird edges
      congr 1
      ext
      rw [mem_filter,mem_filter]
      rfl
    rw [e]
    have base := C.lower
    change (edges C.K C.K C.K).card+18 ≤ (edges L L L).card at gain
    omega
  have extra (t) (ht : t ∈ L) (e : OnGraph (C.chart.a^2) t) : t ∈ C.K := by
    rcases mem_insert.mp ht with rfl|u
    · exact (C.fresh_off hp xh px e).elim
    rcases mem_insert.mp u with rfl|u
    · exact (C.fresh_off hq yh qy e).elim
    exact u
  exact fun _ a b => C.largest (by omega) sl len extra a b

end Picture

/-- The order g can have any prime factors greater than three. -/
theorem four_fifths (g : ℕ) (hg : 39 ≤ g) (ho : Odd g) (ht : 3 ∣ g) (hn : ¬ 9 ∣ g) :
    ∃ L : Finset (ℝ × ℝ), L.card=5*g+2 ∧ Green69.AtMostOnLine 4 L ∧
      17*g^2+15*g ≤ Green69.numPairsWithThird L + 48 ∧
      (17/25:ℝ)*(L.card:ℝ)^2 < Green69.numPairsWithThird L ∧
      (∃ A ⊆ L, A.card=4*g ∧ Green69.OnCubic A) ∧
      ∀ A ⊆ L, Green69.OnCubic A → A.card ≤ 4*g := by
  obtain ⟨n,rfl⟩ := ht
  have odd : Odd n := (Nat.odd_mul.mp ho).2
  let D : Scale := ⟨n,odd,by omega⟩
  have big : 39 ≤ D.g := hg
  obtain ⟨R⟩ := has_chart D.carrier
  obtain ⟨L,h,c,u,t⟩ := (Picture.mk R : Picture D).improve (by omega)
  refine ⟨L,h,c,u,?_,t⟩
  have high : 17*(D.g:ℝ)^2+15*D.g ≤ Green69.numPairsWithThird L + (48:ℝ) :=
    by exact_mod_cast u
  have real : (39:ℝ) ≤ D.g := by exact_mod_cast big
  rw [h]
  push_cast
  linarith

theorem example_197 :
    ∃ L : Finset (ℝ × ℝ), L.card=197 ∧ Green69.AtMostOnLine 4 L ∧
      26394 ≤ Green69.numPairsWithThird L ∧
      (∃ A ⊆ L, A.card=156 ∧ Green69.OnCubic A) ∧
      ∀ A ⊆ L, Green69.OnCubic A → A.card ≤ 156 := by
  obtain ⟨L,h,c,u,_,t⟩ := four_fifths 39 le_rfl (by decide) (by decide) (by decide)
  exact ⟨L,h,c,by omega,t⟩

theorem infinite_saving (N : ℕ) :
    ∃ L : Finset (ℝ × ℝ), N < L.card ∧ Green69.AtMostOnLine 4 L ∧
      (17/25:ℝ)*(L.card:ℝ)^2 < Green69.numPairsWithThird L ∧
      ∃ m : ℕ, (∃ A ⊆ L, A.card=m ∧ Green69.OnCubic A) ∧
        (∀ A ⊆ L, Green69.OnCubic A → A.card ≤ m) ∧
        (m:ℤ)+2=⌈(4/5:ℝ)*L.card-1/2⌉ := by
  let g := 18*N+39
  have odd : Odd g := ⟨9*N+19,by unfold g; omega⟩
  obtain ⟨L,h,c,_,r,e,f⟩ := four_fifths g (by unfold g; omega) odd
    (by unfold g; omega) (by unfold g; omega)
  refine ⟨L,by unfold g at h; omega,c,r,4*g,e,f,?_⟩
  rw [eq_comm,Int.ceil_eq_iff,h]
  push_cast
  constructor <;> linarith

end OrchardFour
end
