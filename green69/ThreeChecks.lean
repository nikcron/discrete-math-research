import SixLines

/-!
# An integer evaluation matrix insensitive to deleting a triple

An integral left inverse modulo 41 and three check rows supply
a sufficient condition. We first append three indicator columns
and then transfer the determinant back to the real numbers.
-/
noncomputable section
namespace SmallOrchard
open Matrix
open scoped Classical
abbrev F := ZMod 41
local instance prime41 : Fact (Nat.Prime 41) := ⟨by decide⟩
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [Fintype n] [DecidableEq n] in
theorem transfer (A : Matrix n m ℤ) (e : m ≃ n)
    (inj : Function.Injective (A.map (Int.castRingHom F)).mulVec) :
    Function.Injective (A.map (Int.castRingHom ℝ)).mulVec := by
  let T := A.submatrix e id
  have good : Function.Injective ((Int.castRingHom F).mapMatrix T).mulVec := by
    intro x y he
    apply inj
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun he i
  have nz : ((Int.castRingHom F).mapMatrix T).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp good)).ne_zero
  have nzi : T.det ≠ 0 := by
    intro h
    rw [← RingHom.map_det,h,map_zero] at nz
    exact nz rfl
  have nzr : ((Int.castRingHom ℝ).mapMatrix T).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr nzi
  intro x y he
  apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nzr))
  exact funext fun i => congrFun he (e i)

def spikes (R : Type) [CommRing R] (s : Fin 3 → n) : Matrix n (Fin 3) R :=
  Matrix.of fun i j => if s j = i then 1 else 0

theorem appended (V : Matrix n m F) (s : Fin 3 → n)
    (B : Matrix m n F) (H : Matrix (Fin 3) n F)
    (inv : B * V = 1) (check : H * V = 0)
    (regular : (H.submatrix id s).det ≠ 0) :
    Function.Injective (Matrix.fromCols V (spikes F s)).mulVec := by
  have proj : H * spikes F s = H.submatrix id s := by
    ext i j
    simp [spikes,mul_apply, mul_ite]
  intro x y h
  rw [fromCols_mulVec,fromCols_mulVec] at h
  have t := congrArg H.mulVec h
  simp only [mulVec_add,mulVec_mulVec,check,proj,zero_mulVec,zero_add] at t
  have second : x ∘ Sum.inr = y ∘ Sum.inr :=
    mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr regular)) t
  rw [second] at h
  have u := congrArg B.mulVec (add_right_cancel h)
  simp only [mulVec_mulVec,inv,one_mulVec] at u
  funext k
  cases k with
  | inl i => exact congrFun u i
  | inr j => exact congrFun second j

theorem detect (V : Matrix n m ℤ) (s : Fin 3 → n) (e : (m ⊕ Fin 3) ≃ n)
    (B : Matrix m n F) (H : Matrix (Fin 3) n F)
    (inv : B * V.map (Int.castRingHom F) = 1)
    (check : H * V.map (Int.castRingHom F) = 0)
    (regular : (H.submatrix id s).det ≠ 0) (inj : Function.Injective s)
    (w : m → ℝ)
    (hw : ∀ i, i ∉ Set.range s → ((V.map (Int.castRingHom ℝ)) *ᵥ w) i = 0) :
    w = 0 := by
  have form (R : Type) [CommRing R] :
      (Matrix.fromCols V (spikes ℤ s)).map (Int.castRingHom R) =
      Matrix.fromCols (V.map (Int.castRingHom R)) (spikes R s) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j => by_cases hs : s j = i <;> simp [spikes,hs]
  have h := transfer (Matrix.fromCols V (spikes ℤ s)) e
    (by rw [form]; exact appended _ _ B H inv check regular)
  rw [form] at h
  let u := (V.map (Int.castRingHom ℝ)) *ᵥ w
  have cancel : spikes ℝ s *ᵥ (fun j => u (s j)) = u := by
    funext i
    by_cases hi : i ∈ Set.range s
    · obtain ⟨k,rfl⟩ := hi
      simp [spikes,mulVec,dotProduct,ite_mul,inj.eq_iff]
    · have hne (j) : s j ≠ i := fun e => hi ⟨j,e⟩
      simp [spikes,mulVec,dotProduct,hne,show u i = 0 from hw i hi]
  have eq : Sum.elim w 0 = Sum.elim (0 : m → ℝ) (fun j => u (s j)) := by
    apply h
    rw [fromCols_mulVec_sumElim,fromCols_mulVec_sumElim,mulVec_zero,mulVec_zero,
      add_zero,zero_add,cancel]
  exact funext fun i => congrFun eq (.inl i)

end SmallOrchard
end
