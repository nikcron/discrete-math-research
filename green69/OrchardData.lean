import SixLines

/-!
# A second arrangement of sixty-nine points

The projective chart is (720720 X, 720720 Z)/(Y-3 Z).
All the resulting affine coordinates are integers.
-/

namespace SmallOrchard.Sixty
open Finset
abbrev Id := Fin 69

def pts : Id → ℤ × ℤ := ![
  (514800,-308880),(-411840,-102960),(400400,-160160),(-2162160,-720720),(-540540,-180180),
  (480480,0),(720720,-540540),(90090,-360360),(0,-262080),(480480,-240240),
  (1441440,-480480),(720720,-240240),(-65520,-262080),(-450450,-180180),(540540,-90090),
  (51480,-205920),(0,-205920),(-576576,-288288),(-120120,0),(205920,-308880),
  (55440,-166320),(166320,-166320),(-1081080,-720720),(1201200,-480480),(360360,-240240),
  (600600,-240240),(110880,-166320),(-308880,-102960),(144144,-216216),(-720720,-288288),
  (2522520,-360360),(-720720,-720720),(-480480,0),(864864,-144144),(315315,-225225),
  (1153152,-144144),(216216,-216216),(0,360360),(411840,-308880),(960960,-480480),
  (1681680,-480480),(300300,-120120),(-102960,-102960),(308880,-308880),(0,-720720),
  (360360,-540540),(1009008,-144144),(320320,-160160),(360360,360360),(240240,0),
  (-205920,-102960),(131040,-262080),(288288,-216216),(1081080,360360),(-432432,-288288),
  (221760,-166320),(-720720,-180180),(720720,360360),(65520,-262080),(180180,-120120),
  (540540,-540540),(2162160,-360360),(-180180,-180180),(72072,-216216),(480480,-160160),
  (180180,-360360),(240240,-120120),(240240,-160160),(2882880,1441440)]

def zero (i j k : Id) : Prop :=
  let p := pts i
  let q := pts j
  let r := pts k
  (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2) = 0

instance (i j k : Id) : Decidable (zero i j k) := by unfold zero; infer_instance

def line (i j : Id) := univ.filter (zero i j)
def richRow (i : Id) := univ.filter fun j => i ≠ j ∧ 3 ≤ (line i j).card
def richIx := (univ : Finset (Id × Id)).filter fun e => e.2 ∈ richRow e.1

def degrees : Id → ℕ :=
  ![38,43,56,65,60,37,44,45,51,57,47,55,39,35,42,47,45,49,55,55,43,46,41,51,45,64,53,54,61,42,45,62,51,46,44,45,59,45,54,42,36,40,43,56,56,37,49,52,56,55,53,41,51,48,43,37,42,56,54,35,43,42,58,47,42,40,44,48,32]

set_option maxHeartbeats 3200000 in
theorem distinct : ∀ i j, pts i = pts j → i=j := by decide +kernel

def rowOK (i : Id) : Prop :=
  (∀ j, i ≠ j → (line i j).card ≤ 4) ∧ (richRow i).card = degrees i

set_option maxHeartbeats 5000000

private theorem row_0 : rowOK 0 := by unfold rowOK; decide +kernel
private theorem row_1 : rowOK 1 := by unfold rowOK; decide +kernel
private theorem row_2 : rowOK 2 := by unfold rowOK; decide +kernel
private theorem row_3 : rowOK 3 := by unfold rowOK; decide +kernel
private theorem row_4 : rowOK 4 := by unfold rowOK; decide +kernel
private theorem row_5 : rowOK 5 := by unfold rowOK; decide +kernel
private theorem row_6 : rowOK 6 := by unfold rowOK; decide +kernel
private theorem row_7 : rowOK 7 := by unfold rowOK; decide +kernel
private theorem row_8 : rowOK 8 := by unfold rowOK; decide +kernel
private theorem row_9 : rowOK 9 := by unfold rowOK; decide +kernel
private theorem row_10 : rowOK 10 := by unfold rowOK; decide +kernel
private theorem row_11 : rowOK 11 := by unfold rowOK; decide +kernel
private theorem row_12 : rowOK 12 := by unfold rowOK; decide +kernel
private theorem row_13 : rowOK 13 := by unfold rowOK; decide +kernel
private theorem row_14 : rowOK 14 := by unfold rowOK; decide +kernel
private theorem row_15 : rowOK 15 := by unfold rowOK; decide +kernel
private theorem row_16 : rowOK 16 := by unfold rowOK; decide +kernel
private theorem row_17 : rowOK 17 := by unfold rowOK; decide +kernel
private theorem row_18 : rowOK 18 := by unfold rowOK; decide +kernel
private theorem row_19 : rowOK 19 := by unfold rowOK; decide +kernel
private theorem row_20 : rowOK 20 := by unfold rowOK; decide +kernel
private theorem row_21 : rowOK 21 := by unfold rowOK; decide +kernel
private theorem row_22 : rowOK 22 := by unfold rowOK; decide +kernel
private theorem row_23 : rowOK 23 := by unfold rowOK; decide +kernel
private theorem row_24 : rowOK 24 := by unfold rowOK; decide +kernel
private theorem row_25 : rowOK 25 := by unfold rowOK; decide +kernel
private theorem row_26 : rowOK 26 := by unfold rowOK; decide +kernel
private theorem row_27 : rowOK 27 := by unfold rowOK; decide +kernel
private theorem row_28 : rowOK 28 := by unfold rowOK; decide +kernel
private theorem row_29 : rowOK 29 := by unfold rowOK; decide +kernel
private theorem row_30 : rowOK 30 := by unfold rowOK; decide +kernel
private theorem row_31 : rowOK 31 := by unfold rowOK; decide +kernel
private theorem row_32 : rowOK 32 := by unfold rowOK; decide +kernel
private theorem row_33 : rowOK 33 := by unfold rowOK; decide +kernel
private theorem row_34 : rowOK 34 := by unfold rowOK; decide +kernel
private theorem row_35 : rowOK 35 := by unfold rowOK; decide +kernel
private theorem row_36 : rowOK 36 := by unfold rowOK; decide +kernel
private theorem row_37 : rowOK 37 := by unfold rowOK; decide +kernel
private theorem row_38 : rowOK 38 := by unfold rowOK; decide +kernel
private theorem row_39 : rowOK 39 := by unfold rowOK; decide +kernel
private theorem row_40 : rowOK 40 := by unfold rowOK; decide +kernel
private theorem row_41 : rowOK 41 := by unfold rowOK; decide +kernel
private theorem row_42 : rowOK 42 := by unfold rowOK; decide +kernel
private theorem row_43 : rowOK 43 := by unfold rowOK; decide +kernel
private theorem row_44 : rowOK 44 := by unfold rowOK; decide +kernel
private theorem row_45 : rowOK 45 := by unfold rowOK; decide +kernel
private theorem row_46 : rowOK 46 := by unfold rowOK; decide +kernel
private theorem row_47 : rowOK 47 := by unfold rowOK; decide +kernel
private theorem row_48 : rowOK 48 := by unfold rowOK; decide +kernel
private theorem row_49 : rowOK 49 := by unfold rowOK; decide +kernel
private theorem row_50 : rowOK 50 := by unfold rowOK; decide +kernel
private theorem row_51 : rowOK 51 := by unfold rowOK; decide +kernel
private theorem row_52 : rowOK 52 := by unfold rowOK; decide +kernel
private theorem row_53 : rowOK 53 := by unfold rowOK; decide +kernel
private theorem row_54 : rowOK 54 := by unfold rowOK; decide +kernel
private theorem row_55 : rowOK 55 := by unfold rowOK; decide +kernel
private theorem row_56 : rowOK 56 := by unfold rowOK; decide +kernel
private theorem row_57 : rowOK 57 := by unfold rowOK; decide +kernel
private theorem row_58 : rowOK 58 := by unfold rowOK; decide +kernel
private theorem row_59 : rowOK 59 := by unfold rowOK; decide +kernel
private theorem row_60 : rowOK 60 := by unfold rowOK; decide +kernel
private theorem row_61 : rowOK 61 := by unfold rowOK; decide +kernel
private theorem row_62 : rowOK 62 := by unfold rowOK; decide +kernel
private theorem row_63 : rowOK 63 := by unfold rowOK; decide +kernel
private theorem row_64 : rowOK 64 := by unfold rowOK; decide +kernel
private theorem row_65 : rowOK 65 := by unfold rowOK; decide +kernel
private theorem row_66 : rowOK 66 := by unfold rowOK; decide +kernel
private theorem row_67 : rowOK 67 := by unfold rowOK; decide +kernel
private theorem row_68 : rowOK 68 := by unfold rowOK; decide +kernel

theorem rows (i : Id) : rowOK i := by
  fin_cases i
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50
  · exact row_51
  · exact row_52
  · exact row_53
  · exact row_54
  · exact row_55
  · exact row_56
  · exact row_57
  · exact row_58
  · exact row_59
  · exact row_60
  · exact row_61
  · exact row_62
  · exact row_63
  · exact row_64
  · exact row_65
  · exact row_66
  · exact row_67
  · exact row_68

end SmallOrchard.Sixty
