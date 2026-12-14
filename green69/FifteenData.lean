import GaleFour

/-!
# Fifteen integer points and a certificate for every real cubic

The four rows of the parity check matrix annihilate the ten
monomials. Each four-column minor is nonzero. An integer left
inverse up to row scales verifies full column rank.
-/

namespace SmallOrchard.Fifteen
open Finset
abbrev Id := Fin 15

def pts : Id → ℤ × ℤ :=
  ![(3,-12),(-9,-24),(3,12),(1,6),(11,16),(21,-24),(9,-6),(9,24),(-1,4),(0,0),(6,6),(9,9),(3,18),(-15,0),(-21,24)]

def H : Id → Fin 4 → ℤ := ![
  ![60,45,45,15],
  ![-65,15,55,-145],
  ![2250,-625,-2375,5125],
  ![-5184,972,4212,-9720],
  ![54,-81,-108,351],
  ![15,-11,-19,29],
  ![-256,84,188,-392],
  ![-279,99,267,-723],
  ![1242,324,-216,864],
  ![1680,-880,-2160,4560],
  ![480,0,0,0],
  ![0,64,0,0],
  ![0,0,120,0],
  ![0,0,0,30],
  ![3,-6,-9,6]]

def B : Fin 10 → Fin 10 → ℤ := ![
  ![0,0,0,0,0,0,0,0,0,1],
  ![30,-10,0,648,0,-3,40,-15,-810,120],
  ![-165,55,-3125,7776,-135,-1,80,345,-270,-4560],
  ![-75,95,-3125,5832,-189,-13,280,435,-540,-2700],
  ![-675,205,-3125,7128,-81,23,-280,465,-4860,1200],
  ![225,-60,3125,-6156,162,4,-140,-380,1620,1600],
  ![0,-20,750,-1512,54,3,-40,-105,270,600],
  ![75,-25,575,-1296,81,-5,-32,-99,486,240],
  ![75,140,-6625,13284,-378,4,100,900,-2700,-4800],
  ![-75,-35,1375,-2916,27,-1,20,-135,540,1200]]
def D : Fin 10 → ℤ := ![1,1800,14400,13500,108000,72000,27000,129600,648000,648000]

def mon (p : ℤ × ℤ) : Fin 10 → ℤ :=
  ![1,p.1,p.2,p.1^2,p.1*p.2,p.2^2,p.1^3,p.1^2*p.2,p.1*p.2^2,p.2^3]

def row (j : Fin 10) : Id := j.castLE (by decide)

set_option maxHeartbeats 3200000 in
theorem annihilate : ∀ i j, ∑ k, H k i * mon (pts k) j = 0 := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem unisolvent :
    (∀ i, D i ≠ 0) ∧ ∀ i j, ∑ k, B i k * mon (pts (row k)) j =
      if i=j then D i else 0 := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem all_checks : checks H := by unfold checks; decide +kernel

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
theorem line_count : ∀ i j : Id, i ≠ j → (line i j).card ≤ 3 := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem pair_count : richIx.card = 162 := by decide +kernel

end SmallOrchard.Fifteen
