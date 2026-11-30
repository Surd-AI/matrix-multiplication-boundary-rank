import SplitSquareData

/-! Exact targets and linear conditions for the seven-plane quotient.
Surd AI. GPT-6.2 Astra derived the certificate and generated these coordinates. -/

namespace Rank22.SplitSquareNoRayData

def target : Fin 6 → Fin 24 → ℚ := ![![-1,-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,-1,0,0,0,0,0,0,0],
  ![0,0,0,0,0,2,4,0,0,0,0,0,0,0,-2,0,-2,0,0,0,2,0,0,0],
  ![0,0,0,0,0,0,0,-2,-2,0,0,0,0,0,0,0,-2,-2,0,0,0,-2,0,0],
  ![0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,-2,0,0,4,0,0,0,0,0,-2,0,0,0,0,0,4,4],
  ![0,0,0,0,0,0,0,0,1,0,0,-1,0,0,0,0,0,0,0,-1,0,0,0,0]]

def constraint (j : Fin 12) (v : Fin 18 → ℚ) : ℚ := (![v 1 + 2 * v 4 - v 5,
  -v 1 + 2 * v 2 + v 3 - 2 * v 6 - 2 * v 9 - 2 * v 12 - 2 * v 14 + 2 * v 16,
  v 6 + v 7,
  v 1 - 2 * v 2 - v 3,
  2 * v 0 - 2 * v 2 - 2 * v 4 + 2 * v 6 + 2 * v 7 + 2 * v 8 + v 11 + 2 * v 14 - v 15,
  v 11 - 2 * v 12 - v 13,
  -2 * v 0 - v 1 + 2 * v 2 - v 3,
  2 * v 6 - 2 * v 7 + 2 * v 8 + 2 * v 9 - 2 * v 10,
  2 * v 8 - 2 * v 9 - 2 * v 10 - v 11 - 2 * v 12 + v 13,
  -8 * v 0 + 4 * v 1 + 8 * v 4 + 4 * v 5,
  -8 * v 0 + 8 * v 1 - 8 * v 3 - 8 * v 6 - 8 * v 7 + 16 * v 16 - 8 * v 17,
  -4 * v 0 + 4 * v 1 + 8 * v 4 - 4 * v 6 - 4 * v 7 - 4 * v 8 - 4 * v 9 - 4 * v 10 - 4 * v 11 - 8 * v 12 - 8 * v 14 + 4 * v 17] : Fin 12 → ℚ) j

@[simp] theorem targetCoord_0_0 : target 0 0 = -1 := rfl
@[simp] theorem targetCoord_0_1 : target 0 1 = -1 := rfl
@[simp] theorem targetCoord_0_2 : target 0 2 = 0 := rfl
@[simp] theorem targetCoord_0_3 : target 0 3 = 0 := rfl
@[simp] theorem targetCoord_0_4 : target 0 4 = 0 := rfl
@[simp] theorem targetCoord_0_5 : target 0 5 = 0 := rfl
@[simp] theorem targetCoord_0_6 : target 0 6 = 0 := rfl
@[simp] theorem targetCoord_0_7 : target 0 7 = 0 := rfl
@[simp] theorem targetCoord_0_8 : target 0 8 = 0 := rfl
@[simp] theorem targetCoord_0_9 : target 0 9 = 0 := rfl
@[simp] theorem targetCoord_0_10 : target 0 10 = 0 := rfl
@[simp] theorem targetCoord_0_11 : target 0 11 = 0 := rfl
@[simp] theorem targetCoord_0_12 : target 0 12 = 0 := rfl
@[simp] theorem targetCoord_0_13 : target 0 13 = -1 := rfl
@[simp] theorem targetCoord_0_14 : target 0 14 = -1 := rfl
@[simp] theorem targetCoord_0_15 : target 0 15 = 0 := rfl
@[simp] theorem targetCoord_0_16 : target 0 16 = -1 := rfl
@[simp] theorem targetCoord_0_17 : target 0 17 = 0 := rfl
@[simp] theorem targetCoord_0_18 : target 0 18 = 0 := rfl
@[simp] theorem targetCoord_0_19 : target 0 19 = 0 := rfl
@[simp] theorem targetCoord_0_20 : target 0 20 = 0 := rfl
@[simp] theorem targetCoord_0_21 : target 0 21 = 0 := rfl
@[simp] theorem targetCoord_0_22 : target 0 22 = 0 := rfl
@[simp] theorem targetCoord_0_23 : target 0 23 = 0 := rfl
@[simp] theorem targetCoord_1_0 : target 1 0 = 0 := rfl
@[simp] theorem targetCoord_1_1 : target 1 1 = 0 := rfl
@[simp] theorem targetCoord_1_2 : target 1 2 = 0 := rfl
@[simp] theorem targetCoord_1_3 : target 1 3 = 0 := rfl
@[simp] theorem targetCoord_1_4 : target 1 4 = 0 := rfl
@[simp] theorem targetCoord_1_5 : target 1 5 = 2 := rfl
@[simp] theorem targetCoord_1_6 : target 1 6 = 4 := rfl
@[simp] theorem targetCoord_1_7 : target 1 7 = 0 := rfl
@[simp] theorem targetCoord_1_8 : target 1 8 = 0 := rfl
@[simp] theorem targetCoord_1_9 : target 1 9 = 0 := rfl
@[simp] theorem targetCoord_1_10 : target 1 10 = 0 := rfl
@[simp] theorem targetCoord_1_11 : target 1 11 = 0 := rfl
@[simp] theorem targetCoord_1_12 : target 1 12 = 0 := rfl
@[simp] theorem targetCoord_1_13 : target 1 13 = 0 := rfl
@[simp] theorem targetCoord_1_14 : target 1 14 = -2 := rfl
@[simp] theorem targetCoord_1_15 : target 1 15 = 0 := rfl
@[simp] theorem targetCoord_1_16 : target 1 16 = -2 := rfl
@[simp] theorem targetCoord_1_17 : target 1 17 = 0 := rfl
@[simp] theorem targetCoord_1_18 : target 1 18 = 0 := rfl
@[simp] theorem targetCoord_1_19 : target 1 19 = 0 := rfl
@[simp] theorem targetCoord_1_20 : target 1 20 = 2 := rfl
@[simp] theorem targetCoord_1_21 : target 1 21 = 0 := rfl
@[simp] theorem targetCoord_1_22 : target 1 22 = 0 := rfl
@[simp] theorem targetCoord_1_23 : target 1 23 = 0 := rfl
@[simp] theorem targetCoord_2_0 : target 2 0 = 0 := rfl
@[simp] theorem targetCoord_2_1 : target 2 1 = 0 := rfl
@[simp] theorem targetCoord_2_2 : target 2 2 = 0 := rfl
@[simp] theorem targetCoord_2_3 : target 2 3 = 0 := rfl
@[simp] theorem targetCoord_2_4 : target 2 4 = 0 := rfl
@[simp] theorem targetCoord_2_5 : target 2 5 = 0 := rfl
@[simp] theorem targetCoord_2_6 : target 2 6 = 0 := rfl
@[simp] theorem targetCoord_2_7 : target 2 7 = -2 := rfl
@[simp] theorem targetCoord_2_8 : target 2 8 = -2 := rfl
@[simp] theorem targetCoord_2_9 : target 2 9 = 0 := rfl
@[simp] theorem targetCoord_2_10 : target 2 10 = 0 := rfl
@[simp] theorem targetCoord_2_11 : target 2 11 = 0 := rfl
@[simp] theorem targetCoord_2_12 : target 2 12 = 0 := rfl
@[simp] theorem targetCoord_2_13 : target 2 13 = 0 := rfl
@[simp] theorem targetCoord_2_14 : target 2 14 = 0 := rfl
@[simp] theorem targetCoord_2_15 : target 2 15 = 0 := rfl
@[simp] theorem targetCoord_2_16 : target 2 16 = -2 := rfl
@[simp] theorem targetCoord_2_17 : target 2 17 = -2 := rfl
@[simp] theorem targetCoord_2_18 : target 2 18 = 0 := rfl
@[simp] theorem targetCoord_2_19 : target 2 19 = 0 := rfl
@[simp] theorem targetCoord_2_20 : target 2 20 = 0 := rfl
@[simp] theorem targetCoord_2_21 : target 2 21 = -2 := rfl
@[simp] theorem targetCoord_2_22 : target 2 22 = 0 := rfl
@[simp] theorem targetCoord_2_23 : target 2 23 = 0 := rfl
@[simp] theorem targetCoord_3_0 : target 3 0 = 0 := rfl
@[simp] theorem targetCoord_3_1 : target 3 1 = 0 := rfl
@[simp] theorem targetCoord_3_2 : target 3 2 = 0 := rfl
@[simp] theorem targetCoord_3_3 : target 3 3 = -1 := rfl
@[simp] theorem targetCoord_3_4 : target 3 4 = 0 := rfl
@[simp] theorem targetCoord_3_5 : target 3 5 = 1 := rfl
@[simp] theorem targetCoord_3_6 : target 3 6 = 0 := rfl
@[simp] theorem targetCoord_3_7 : target 3 7 = 0 := rfl
@[simp] theorem targetCoord_3_8 : target 3 8 = 0 := rfl
@[simp] theorem targetCoord_3_9 : target 3 9 = 0 := rfl
@[simp] theorem targetCoord_3_10 : target 3 10 = 0 := rfl
@[simp] theorem targetCoord_3_11 : target 3 11 = 0 := rfl
@[simp] theorem targetCoord_3_12 : target 3 12 = 0 := rfl
@[simp] theorem targetCoord_3_13 : target 3 13 = 0 := rfl
@[simp] theorem targetCoord_3_14 : target 3 14 = 0 := rfl
@[simp] theorem targetCoord_3_15 : target 3 15 = -1 := rfl
@[simp] theorem targetCoord_3_16 : target 3 16 = 0 := rfl
@[simp] theorem targetCoord_3_17 : target 3 17 = 0 := rfl
@[simp] theorem targetCoord_3_18 : target 3 18 = 0 := rfl
@[simp] theorem targetCoord_3_19 : target 3 19 = 0 := rfl
@[simp] theorem targetCoord_3_20 : target 3 20 = 0 := rfl
@[simp] theorem targetCoord_3_21 : target 3 21 = 0 := rfl
@[simp] theorem targetCoord_3_22 : target 3 22 = 0 := rfl
@[simp] theorem targetCoord_3_23 : target 3 23 = 0 := rfl
@[simp] theorem targetCoord_4_0 : target 4 0 = 0 := rfl
@[simp] theorem targetCoord_4_1 : target 4 1 = 0 := rfl
@[simp] theorem targetCoord_4_2 : target 4 2 = 0 := rfl
@[simp] theorem targetCoord_4_3 : target 4 3 = 0 := rfl
@[simp] theorem targetCoord_4_4 : target 4 4 = 0 := rfl
@[simp] theorem targetCoord_4_5 : target 4 5 = 0 := rfl
@[simp] theorem targetCoord_4_6 : target 4 6 = 0 := rfl
@[simp] theorem targetCoord_4_7 : target 4 7 = -2 := rfl
@[simp] theorem targetCoord_4_8 : target 4 8 = 0 := rfl
@[simp] theorem targetCoord_4_9 : target 4 9 = 0 := rfl
@[simp] theorem targetCoord_4_10 : target 4 10 = 4 := rfl
@[simp] theorem targetCoord_4_11 : target 4 11 = 0 := rfl
@[simp] theorem targetCoord_4_12 : target 4 12 = 0 := rfl
@[simp] theorem targetCoord_4_13 : target 4 13 = 0 := rfl
@[simp] theorem targetCoord_4_14 : target 4 14 = 0 := rfl
@[simp] theorem targetCoord_4_15 : target 4 15 = 0 := rfl
@[simp] theorem targetCoord_4_16 : target 4 16 = -2 := rfl
@[simp] theorem targetCoord_4_17 : target 4 17 = 0 := rfl
@[simp] theorem targetCoord_4_18 : target 4 18 = 0 := rfl
@[simp] theorem targetCoord_4_19 : target 4 19 = 0 := rfl
@[simp] theorem targetCoord_4_20 : target 4 20 = 0 := rfl
@[simp] theorem targetCoord_4_21 : target 4 21 = 0 := rfl
@[simp] theorem targetCoord_4_22 : target 4 22 = 4 := rfl
@[simp] theorem targetCoord_4_23 : target 4 23 = 4 := rfl
@[simp] theorem targetCoord_5_0 : target 5 0 = 0 := rfl
@[simp] theorem targetCoord_5_1 : target 5 1 = 0 := rfl
@[simp] theorem targetCoord_5_2 : target 5 2 = 0 := rfl
@[simp] theorem targetCoord_5_3 : target 5 3 = 0 := rfl
@[simp] theorem targetCoord_5_4 : target 5 4 = 0 := rfl
@[simp] theorem targetCoord_5_5 : target 5 5 = 0 := rfl
@[simp] theorem targetCoord_5_6 : target 5 6 = 0 := rfl
@[simp] theorem targetCoord_5_7 : target 5 7 = 0 := rfl
@[simp] theorem targetCoord_5_8 : target 5 8 = 1 := rfl
@[simp] theorem targetCoord_5_9 : target 5 9 = 0 := rfl
@[simp] theorem targetCoord_5_10 : target 5 10 = 0 := rfl
@[simp] theorem targetCoord_5_11 : target 5 11 = -1 := rfl
@[simp] theorem targetCoord_5_12 : target 5 12 = 0 := rfl
@[simp] theorem targetCoord_5_13 : target 5 13 = 0 := rfl
@[simp] theorem targetCoord_5_14 : target 5 14 = 0 := rfl
@[simp] theorem targetCoord_5_15 : target 5 15 = 0 := rfl
@[simp] theorem targetCoord_5_16 : target 5 16 = 0 := rfl
@[simp] theorem targetCoord_5_17 : target 5 17 = 0 := rfl
@[simp] theorem targetCoord_5_18 : target 5 18 = 0 := rfl
@[simp] theorem targetCoord_5_19 : target 5 19 = -1 := rfl
@[simp] theorem targetCoord_5_20 : target 5 20 = 0 := rfl
@[simp] theorem targetCoord_5_21 : target 5 21 = 0 := rfl
@[simp] theorem targetCoord_5_22 : target 5 22 = 0 := rfl
@[simp] theorem targetCoord_5_23 : target 5 23 = 0 := rfl
@[simp] theorem constraintAt_0 (v : Fin 18 → ℚ) : constraint 0 v = v 1 + 2 * v 4 - v 5 := rfl
@[simp] theorem constraintAt_1 (v : Fin 18 → ℚ) : constraint 1 v = -v 1 + 2 * v 2 + v 3 - 2 * v 6 - 2 * v 9 - 2 * v 12 - 2 * v 14 + 2 * v 16 := rfl
@[simp] theorem constraintAt_2 (v : Fin 18 → ℚ) : constraint 2 v = v 6 + v 7 := rfl
@[simp] theorem constraintAt_3 (v : Fin 18 → ℚ) : constraint 3 v = v 1 - 2 * v 2 - v 3 := rfl
@[simp] theorem constraintAt_4 (v : Fin 18 → ℚ) : constraint 4 v = 2 * v 0 - 2 * v 2 - 2 * v 4 + 2 * v 6 + 2 * v 7 + 2 * v 8 + v 11 + 2 * v 14 - v 15 := rfl
@[simp] theorem constraintAt_5 (v : Fin 18 → ℚ) : constraint 5 v = v 11 - 2 * v 12 - v 13 := rfl
@[simp] theorem constraintAt_6 (v : Fin 18 → ℚ) : constraint 6 v = -2 * v 0 - v 1 + 2 * v 2 - v 3 := rfl
@[simp] theorem constraintAt_7 (v : Fin 18 → ℚ) : constraint 7 v = 2 * v 6 - 2 * v 7 + 2 * v 8 + 2 * v 9 - 2 * v 10 := rfl
@[simp] theorem constraintAt_8 (v : Fin 18 → ℚ) : constraint 8 v = 2 * v 8 - 2 * v 9 - 2 * v 10 - v 11 - 2 * v 12 + v 13 := rfl
@[simp] theorem constraintAt_9 (v : Fin 18 → ℚ) : constraint 9 v = -8 * v 0 + 4 * v 1 + 8 * v 4 + 4 * v 5 := rfl
@[simp] theorem constraintAt_10 (v : Fin 18 → ℚ) : constraint 10 v = -8 * v 0 + 8 * v 1 - 8 * v 3 - 8 * v 6 - 8 * v 7 + 16 * v 16 - 8 * v 17 := rfl
@[simp] theorem constraintAt_11 (v : Fin 18 → ℚ) : constraint 11 v = -4 * v 0 + 4 * v 1 + 8 * v 4 - 4 * v 6 - 4 * v 7 - 4 * v 8 - 4 * v 9 - 4 * v 10 - 4 * v 11 - 8 * v 12 - 8 * v 14 + 4 * v 17 := rfl

end Rank22.SplitSquareNoRayData
