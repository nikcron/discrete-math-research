import SixLines

/-!
# Four checks on sparse evaluation vectors

Vanishing of the first four linear combinations of the values
excludes support of size at most four, provided every four columns
of the matrix of those combinations are independent.
-/

namespace SmallOrchard
open Finset
variable {n : ℕ}

def bracket (a b : Fin 4 → ℤ) (i j : Fin 4) := a i*b j-a j*b i

def four (a b c d : Fin 4 → ℤ) :=
  bracket a b 0 1 * bracket c d 2 3 - bracket a b 0 2 * bracket c d 1 3 +
  bracket a b 0 3 * bracket c d 1 2 + bracket a b 1 2 * bracket c d 0 3 -
  bracket a b 1 3 * bracket c d 0 2 + bracket a b 2 3 * bracket c d 0 1

def checks (H : Fin n → Fin 4 → ℤ) :=
  ∀ i j k l, i<j → j<k → k<l → four (H i) (H j) (H k) (H l) ≠ 0

set_option maxHeartbeats 600000 in
lemma det_four (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.det = four (M 0) (M 1) (M 2) (M 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [Fin.succAbove,Fin.succ_mk,Fin.val_succ,Fin.castSucc_mk]
  unfold four bracket
  ring!

theorem miss_five {H : Fin n → Fin 4 → ℤ} (hc : checks H) (hn : 4 ≤ n)
    (w : Fin n → ℝ) (hw : ∃ i, w i ≠ 0)
    (h : ∀ j, ∑ i, (H i j:ℝ) * w i=0) :
    5 ≤ (univ.filter fun i => w i ≠ 0).card := by
  let T := univ.filter fun i => w i ≠ 0
  by_contra! hsmall
  obtain ⟨S,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ T)
    (show T.card ≤ 4 from Nat.le_of_lt_succ hsmall) (by simpa using hn)
  let e := S.orderEmbOfFin size
  have he : univ.image e = S := image_orderEmbOfFin_univ S size
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i => H (e i)
  have bd : B.det ≠ 0 := by
    rw [det_four]
    exact hc (e 0) (e 1) (e 2) (e 3)
      (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))
  let M := ((Int.castRingHom ℝ).mapMatrix B).transpose
  have nd : M.det ≠ 0 := by
    unfold M
    rw [Matrix.det_transpose,←RingHom.map_det]
    change (B.det:ℝ) ≠ 0
    exact_mod_cast bd
  have zero : M.mulVec (w ∘ e)=0 := by
    ext j
    change ∑ i, (H (e i) j:ℝ) * w (e i) = 0
    rw [←sum_image (f := fun i => (H i j:ℝ)*w i) e.injective.injOn,he,←h j]
    refine sum_subset (subset_univ _) ?_
    intro i hi hx
    have wn : w i = 0 := by_contra fun neq => hx (sub (mem_filter.mpr ⟨hi,neq⟩))
    rw [wn,mul_zero]
  obtain ⟨i,hi⟩ := hw
  have mem : i ∈ S := sub (mem_filter.mpr ⟨mem_univ _,hi⟩)
  rw [←he] at mem
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  exact hi (congrFun (Matrix.eq_zero_of_mulVec_eq_zero nd zero) j)

end SmallOrchard
