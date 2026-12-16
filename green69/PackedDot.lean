import SixLines

/-!
# An exact dot product by Kronecker substitution

For the order-69 calculation. The entries are first reduced to their
least nonnegative residues modulo 41. The base is greater than 69²·40²,
so that even the sum of all the lower terms cannot carry into slot 68.
-/

namespace SmallOrchard.Pack
open Finset
abbrev Slot := Fin 69
abbrev base : ℕ := 8388608

def left (v : Slot → ℕ) := ∑ i, v i * base^i.val
def right (w : Slot → ℕ) := ∑ j, w j * base^(68-j.val)
def middle (a b : ℕ) := a*b / base^68 % base

theorem extract (v w : Slot → ℕ) (hv : ∀ i, v i ≤ 40) (hw : ∀ j, w j ≤ 40) :
    middle (left v) (right w) = ∑ i, v i * w i := by
  let lo (i j : Slot) := if i < j then v i * w j * base^(i.val+(68-j.val)) else 0
  let hi (i j : Slot) := if j < i then v i * w j * base^(i.val-j.val-1) else 0
  have one (i j : Slot) :
      v i * base^i.val * (w j * base^(68-j.val)) =
        lo i j + base^68 * ((if i=j then v i * w j else 0) + base * hi i j) := by
    rw [mul_mul_mul_comm,← pow_add]
    rcases lt_trichotomy i j with h|rfl|h
    · simp [lo,hi,h,h.ne,not_lt.mpr h.le]
    · rw [show i.val + (68-i.val) = 68 by omega]
      simp [lo,hi,mul_comm]
    · have h' : j.val < i.val := h
      rw [show i.val+(68-j.val) = 68+(1+(i.val-j.val-1)) by omega,
        pow_add,pow_add,pow_one]
      simp only [lo,hi,h,not_lt.mpr h.le,h.ne',if_false,if_true,zero_add]
      ac_rfl
  have all : left v * right w = (∑ i, ∑ j, lo i j) +
      base^68 * ((∑ i, v i * w i) + base * ∑ i, ∑ j, hi i j) := by
    unfold left right
    rw [sum_mul]
    simp_rw [mul_sum,one]
    simp [sum_add_distrib,← mul_sum]
  have low : (∑ i, ∑ j, lo i j) < base^68 := by
    have le (i j : Slot) : lo i j ≤ 40*40*base^67 := by
      unfold lo
      split
      · rename_i h
        have h' : i.val < j.val := h
        exact Nat.mul_le_mul (Nat.mul_le_mul (hv i) (hw j))
          (Nat.pow_le_pow_right (by decide : 0 < base) (by omega))
      exact Nat.zero_le _
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => sum_le_sum (fun j _ => le i j))) ?_
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    decide
  have bound : (∑ i, v i * w i) < base := by
    refine lt_of_le_of_lt (sum_le_sum fun i _ => Nat.mul_le_mul (hv i) (hw i)) ?_
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    decide
  rw [middle,all,Nat.add_mul_div_left _ _ (by decide : 0 < base^68),
    Nat.div_eq_of_lt low, zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

def residue (x : ℤ) := (x % 41).toNat
lemma range_residue (x : ℤ) : residue x ≤ 40 := by unfold residue; omega
lemma cast_residue (x : ℤ) : (residue x : ZMod 41) = x := by
  rw [residue,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  exact ZMod.intCast_mod x 41

theorem read (u v : Slot → ℤ) :
    (residue (middle (left (residue ∘ u)) (right (residue ∘ v))) : ZMod 41) =
      ∑ i, (u i : ZMod 41) * (v i : ZMod 41) := by
  rw [cast_residue,extract (residue ∘ u) (residue ∘ v) (fun i => range_residue _) (fun i => range_residue _)]
  rw [Int.cast_natCast,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]
  exact congrArg₂ (· * ·) (cast_residue _) (cast_residue _)
end SmallOrchard.Pack
