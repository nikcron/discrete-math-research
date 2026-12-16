import SixLines

/-!
# An auxiliary polynomial of degree seven

The dimension calculation for bivariate polynomials (through the
lemma `dim`) is adapted from OrchardRoots.Cross by @CongressionalInsights,
https://github.com/lefttosolve2/open-math-agents/pull/286368,
commit e99138c368bd7b6702ca6484add575ac438770d2. See AUTHORS.md.
-/

noncomputable section
namespace SmallOrchard
open OrchardSix Finset MvPolynomial
open scoped Classical

abbrev space (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d
private lemma pair_sum (a : Fin 2 →₀ ℕ) :
    (a.sum fun _ e => e) = a 0 + a 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
private def triangle (d : ℕ) :
    {a : Fin 2 →₀ ℕ // (a.sum fun _ e => e) ≤ d} ≃ (Σ i : Fin (d+1), Fin (i+1)) where
  toFun a := by
    have h := a.2
    rw [pair_sum] at h
    exact ⟨⟨a.1 0 + a.1 1,by omega⟩,⟨a.1 0,by dsimp; omega⟩⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val - p.2.val],by
    rw [pair_sum]
    simp
    omega⟩
  left_inv a := by
    ext i
    fin_cases i <;> simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    dsimp at hj
    have heq_fin : ∀ {a b : ℕ} (x : Fin a) (y : Fin b), a = b → x.val = y.val → HEq x y := by
      rintro _ _ x y rfl h
      exact heq_of_eq (Fin.ext h)
    have e : j + (i-j) = i := by omega
    apply Sigma.ext
    · exact Fin.ext e
    · exact heq_fin _ _ (congrArg Nat.succ e) rfl
lemma dim (d : ℕ) : 2 * Module.finrank ℝ (space d) = (d+1)*(d+2) := by
  unfold space restrictTotalDegree
  erw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _),
    Nat.card_congr (triangle d),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

theorem through35 {α : Type} (S : Finset α) (h : S.card ≤ 35) (p : α → Pt) :
    ∃ q : PlanePoly, q ≠ 0 ∧ q.totalDegree ≤ 7 ∧ ∀ i ∈ S, evP q (p i).1 (p i).2 = 0 := by
  let L : space 7 →ₗ[ℝ] (↥S → ℝ) :=
    LinearMap.pi fun i => (aeval ![(p i.val).1,(p i.val).2] : PlanePoly →ₐ[ℝ] ℝ).toLinearMap.comp
      (space 7).subtype
  have eq (q : space 7) (i : ↥S) : L q i = evP q.val (p i.val).1 (p i.val).2 := by
    simp only [L,LinearMap.pi_apply,LinearMap.comp_apply,Submodule.subtype_apply,
      AlgHom.toLinearMap_apply,aeval_eq_eval,evP]
  have no : ¬Function.Injective L := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Fintype.card_coe] at le
    have d := dim 7
    omega
  by_contra! n
  apply no
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro f hf
  have z : L f = 0 := hf
  change f = 0
  apply Subtype.ext
  change f.val = 0
  by_contra ne
  obtain ⟨i,hi,nonzero⟩ := n f.val ne ((mem_restrictTotalDegree ..).mp f.2)
  exact nonzero ((eq f ⟨i,hi⟩).symm.trans (congrFun z _))
end SmallOrchard
end
