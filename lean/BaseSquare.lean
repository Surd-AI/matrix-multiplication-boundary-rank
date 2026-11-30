import SplitSquareData
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Polynomial identities for the zero set of the projected square map.
The six quartic identities imply the assertion for every coordinate of z.
Surd AI. GPT-6.2 Astra generated and checked the algebraic certificates.
-/

namespace Rank22.BaseSquare

open Rank22.SplitSquareData

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem quartic_0 (x : Fin 9 → ℚ) :
    (z x 0) ^ 2 =
    ((x 1 * x 3) - (x 3 * x 3) - (x 3 * x 4) - (x 3 * x 7)) * q x 0 +
    ((x 0 * x 3)) * q x 2 +
    (-((x 0 * x 3))) * q x 6 +
    (-((x 0 * x 3))) * q x 8 +
    (-((x 0 * x 3))) * q x 14 := by
  simp only [z_eval_0, q_eval_0, q_eval_2, q_eval_6, q_eval_8, q_eval_14]
  ring

private theorem quartic_3 (x : Fin 9 → ℚ) :
    (z x 3) ^ 2 =
    ((x 4 * x 7)) * q x 2 +
    (-((x 1 * x 4))) * q x 6 +
    (-((x 1 * x 4))) * q x 14 := by
  simp only [z_eval_3, q_eval_2, q_eval_6, q_eval_14]
  ring

private theorem quartic_11 (x : Fin 9 → ℚ) :
    (z x 11) ^ 2 =
    (-((x 0 * x 2)) - (x 1 * x 2) + (x 2 * x 2) + (x 2 * x 4) + (x 2 * x 5) - (x 2 * x 7) - (x 2 * x 8)) * q x 0 +
    (-((1 / 4) * (x 0 * x 0)) - (1 / 4) * (x 0 * x 1) - (1 / 4) * (x 0 * x 2) + (1 / 4) * (x 0 * x 4) - (1 / 4) * (x 0 * x 5) - (1 / 4) * (x 0 * x 7) - (1 / 4) * (x 0 * x 8) - (1 / 2) * (x 1 * x 2) + (1 / 2) * (x 2 * x 3) - (1 / 2) * (x 2 * x 4) - (1 / 2) * (x 2 * x 6) + (1 / 2) * (x 2 * x 7) + (1 / 2) * (x 2 * x 8) - (1 / 2) * (x 3 * x 5) + (1 / 2) * (x 5 * x 6)) * q x 1 +
    (-((x 2 * x 2))) * q x 2 +
    ((1 / 2) * (x 2 * x 2)) * q x 3 +
    ((1 / 2) * (x 0 * x 0) + (1 / 2) * (x 0 * x 1) - (1 / 2) * (x 0 * x 2) - (1 / 2) * (x 0 * x 4) - (1 / 2) * (x 0 * x 5) + (1 / 2) * (x 0 * x 7) + (1 / 2) * (x 0 * x 8) - (x 1 * x 5) - (x 4 * x 5) - (x 5 * x 5) + (x 5 * x 7)) * q x 4 +
    (-((1 / 2) * (x 2 * x 4)) - (1 / 2) * (x 2 * x 5) + (1 / 2) * (x 2 * x 7) - (1 / 2) * (x 2 * x 8)) * q x 5 +
    ((1 / 4) * (x 0 * x 0) + (1 / 4) * (x 0 * x 1) - (1 / 4) * (x 0 * x 2) - (1 / 4) * (x 0 * x 4) - (1 / 4) * (x 0 * x 5) + (1 / 4) * (x 0 * x 7) + (1 / 4) * (x 0 * x 8) + (1 / 2) * (x 2 * x 4) + (1 / 2) * (x 2 * x 5) - (1 / 2) * (x 2 * x 7)) * q x 11 := by
  simp only [z_eval_11, q_eval_0, q_eval_1, q_eval_2, q_eval_3, q_eval_4, q_eval_5, q_eval_11]
  ring

private theorem quartic_8 (x : Fin 9 → ℚ) :
    (z x 8) ^ 2 =
    ((1 / 2) * (x 0 * x 2) - (1 / 2) * (x 0 * x 4) - (1 / 2) * (x 0 * x 7) - (x 1 * x 1) - (3 / 2) * (x 1 * x 2) + (3 / 2) * (x 1 * x 4) + (1 / 2) * (x 1 * x 7) - (1 / 2) * (x 2 * x 2) - (1 / 2) * (x 2 * x 5) + (x 2 * x 7) + (1 / 2) * (x 2 * x 8) + (3 / 2) * (x 3 * x 3) + 2 * (x 3 * x 4) - (x 3 * x 5) - (x 3 * x 7) - (x 3 * x 8) - (3 / 2) * (x 4 * x 5) - (x 4 * x 7) - (1 / 2) * (x 4 * x 8) - 2 * (x 5 * x 5) + (1 / 2) * (x 5 * x 7) - (1 / 2) * (x 7 * x 7) - (1 / 2) * (x 7 * x 8)) * q x 0 +
    ((1 / 4) * (x 0 * x 0) - (1 / 4) * (x 0 * x 1) - (1 / 4) * (x 0 * x 2) + (1 / 2) * (x 0 * x 3) - (3 / 4) * (x 0 * x 4) - (3 / 4) * (x 0 * x 5) + (3 / 4) * (x 0 * x 7) + (1 / 4) * (x 0 * x 8) + (1 / 2) * (x 1 * x 2) - (1 / 4) * (x 1 * x 3) - (1 / 2) * (x 1 * x 4) - (x 2 * x 3) + (x 2 * x 4) - (1 / 2) * (x 2 * x 5) + (1 / 2) * (x 2 * x 6) - (x 2 * x 7) + (x 3 * x 3) + (1 / 2) * (x 3 * x 5) - (x 3 * x 6) + (x 3 * x 7) - (1 / 2) * (x 4 * x 4) - (1 / 2) * (x 4 * x 6) + (1 / 2) * (x 4 * x 7) - (1 / 2) * (x 5 * x 6) - (1 / 2) * (x 6 * x 7)) * q x 1 +
    (-((x 0 * x 1)) - (x 0 * x 2) - (x 0 * x 3) + (x 0 * x 4) + (x 0 * x 5) - (1 / 2) * (x 1 * x 3) + (x 2 * x 2) + 2 * (x 2 * x 3) + (x 2 * x 7) - (x 3 * x 3) - (x 3 * x 4) + (x 3 * x 5)) * q x 2 +
    ((1 / 4) * (x 1 * x 3)) * q x 3 +
    ((x 0 * x 1) + 4 * (x 1 * x 3) + (x 1 * x 4) + (x 1 * x 5) + 2 * (x 1 * x 7) + (x 2 * x 3) - 3 * (x 3 * x 3) - 4 * (x 3 * x 4) - 2 * (x 3 * x 7) - (x 4 * x 4) + (x 4 * x 5) - (x 4 * x 7) - (x 5 * x 5) - (x 5 * x 7) - (x 7 * x 7)) * q x 4 +
    (-((1 / 2) * (x 2 * x 3))) * q x 5 +
    (-((1 / 2) * (x 0 * x 0)) - (1 / 2) * (x 0 * x 1) - (3 / 2) * (x 0 * x 2) - (1 / 2) * (x 0 * x 3) - 2 * (x 0 * x 4) - (3 / 2) * (x 0 * x 5) + (1 / 2) * (x 0 * x 7) + (1 / 2) * (x 0 * x 8) - (1 / 2) * (x 1 * x 1) + 3 * (x 2 * x 2) - (x 2 * x 3) - (x 2 * x 7)) * q x 6 +
    (-((x 0 * x 0)) - (x 0 * x 1) + (x 0 * x 2) + (1 / 2) * (x 0 * x 3) + (1 / 2) * (x 0 * x 4) - (1 / 2) * (x 1 * x 1) - (x 2 * x 2)) * q x 7 +
    ((x 0 * x 1) + (3 / 2) * (x 0 * x 3) - (1 / 2) * (x 0 * x 4) - (x 0 * x 5) + (x 1 * x 3) - 3 * (x 2 * x 3) - (x 2 * x 4) - (x 2 * x 7)) * q x 8 +
    (-((1 / 2) * (x 0 * x 0)) - (1 / 2) * (x 0 * x 1) - (5 / 2) * (x 0 * x 2) - (1 / 2) * (x 0 * x 3) - (x 0 * x 4) - (1 / 2) * (x 0 * x 5) + (1 / 2) * (x 0 * x 7) + (1 / 2) * (x 0 * x 8) + 3 * (x 2 * x 2)) * q x 9 +
    ((1 / 2) * (x 0 * x 3) + (1 / 2) * (x 0 * x 4)) * q x 10 +
    (-((1 / 4) * (x 0 * x 0)) + (1 / 4) * (x 0 * x 1) + (1 / 4) * (x 0 * x 2) + (1 / 2) * (x 0 * x 3) + (3 / 4) * (x 0 * x 4) + (5 / 4) * (x 0 * x 5) - (3 / 4) * (x 0 * x 7) - (1 / 4) * (x 0 * x 8) + (1 / 2) * (x 1 * x 3) - (1 / 2) * (x 2 * x 4) + (1 / 2) * (x 2 * x 5) + (1 / 2) * (x 2 * x 7)) * q x 11 +
    (-((x 0 * x 0)) - 2 * (x 0 * x 2)) * q x 12 +
    ((x 0 * x 1) - (x 0 * x 4) - (x 0 * x 5) - (x 2 * x 3) - (x 2 * x 7)) * q x 14 := by
  simp only [z_eval_8, q_eval_0, q_eval_1, q_eval_2, q_eval_3, q_eval_4, q_eval_5, q_eval_6, q_eval_7, q_eval_8, q_eval_9, q_eval_10, q_eval_11, q_eval_12, q_eval_14]
  ring

private theorem quartic_7 (x : Fin 9 → ℚ) :
    (z x 7) ^ 2 =
    ((1 / 2) * (x 0 * x 2) - (x 0 * x 3) - (1 / 2) * (x 0 * x 4) - (1 / 2) * (x 0 * x 7) - (x 1 * x 1) - (3 / 2) * (x 1 * x 2) + (1 / 2) * (x 1 * x 3) + (1 / 2) * (x 1 * x 4) - (x 1 * x 5) + (1 / 2) * (x 1 * x 7) - (1 / 2) * (x 2 * x 2) + (1 / 2) * (x 2 * x 3) - (1 / 2) * (x 2 * x 5) + (x 2 * x 7) + (1 / 2) * (x 2 * x 8) + (x 3 * x 3) + (5 / 2) * (x 3 * x 4) - (1 / 2) * (x 3 * x 5) - (3 / 2) * (x 3 * x 7) - (3 / 2) * (x 3 * x 8) + (1 / 2) * (x 4 * x 4) - (3 / 2) * (x 4 * x 5) - (1 / 2) * (x 4 * x 8) - 2 * (x 5 * x 5) + (3 / 2) * (x 5 * x 7) - (1 / 2) * (x 7 * x 7) - (1 / 2) * (x 7 * x 8)) * q x 0 +
    ((1 / 4) * (x 0 * x 0) - (1 / 4) * (x 0 * x 1) - (1 / 4) * (x 0 * x 2) - (3 / 4) * (x 0 * x 4) - (3 / 4) * (x 0 * x 5) + (3 / 4) * (x 0 * x 7) + (1 / 4) * (x 0 * x 8) + (1 / 2) * (x 1 * x 2) - (1 / 2) * (x 1 * x 3) - (1 / 2) * (x 1 * x 4) - (1 / 2) * (x 1 * x 5) - (3 / 2) * (x 2 * x 3) + (1 / 2) * (x 2 * x 4) + (1 / 2) * (x 2 * x 6) - (x 2 * x 7) + (3 / 2) * (x 3 * x 3) + (1 / 2) * (x 3 * x 4) - (1 / 2) * (x 3 * x 5) - (3 / 2) * (x 3 * x 6) + (1 / 2) * (x 3 * x 7) - (x 4 * x 5) - (1 / 2) * (x 4 * x 6) - (1 / 2) * (x 5 * x 6) - (1 / 2) * (x 6 * x 7)) * q x 1 +
    (-((x 0 * x 1)) - (x 0 * x 2) - (x 1 * x 3) + (x 2 * x 2) + (x 2 * x 3) - (x 2 * x 5) + (x 2 * x 7) - (x 3 * x 3) - (x 3 * x 4) + 2 * (x 3 * x 5) + (x 3 * x 7) + (x 4 * x 5) + (x 5 * x 5) - (x 5 * x 7)) * q x 2 +
    ((1 / 2) * (x 1 * x 3)) * q x 3 +
    ((x 0 * x 1) + 4 * (x 1 * x 3) + (x 1 * x 4) + 2 * (x 1 * x 7) - 3 * (x 3 * x 3) - 4 * (x 3 * x 4) - 2 * (x 3 * x 7) - (x 4 * x 4) - (x 4 * x 7) - (x 7 * x 7)) * q x 4 +
    (-((1 / 2) * (x 0 * x 0)) - (x 0 * x 2) - (x 0 * x 5) - (x 1 * x 3) + (x 1 * x 5) + 2 * (x 2 * x 2) - (x 2 * x 3) + (x 2 * x 5) - (x 2 * x 7)) * q x 6 +
    (-((1 / 2) * (x 0 * x 0)) - (x 0 * x 1) + (x 0 * x 2) + (x 0 * x 5) - (x 1 * x 1)) * q x 7 +
    ((x 0 * x 1) + (x 0 * x 3) - (x 0 * x 5) + (x 1 * x 3) - 3 * (x 2 * x 3) - (x 2 * x 4) - (x 2 * x 7)) * q x 8 +
    (-(2 * (x 0 * x 2)) - (x 0 * x 5) + 2 * (x 2 * x 2)) * q x 9 +
    ((x 0 * x 5)) * q x 10 +
    (-((1 / 4) * (x 0 * x 0)) + (1 / 4) * (x 0 * x 1) + (1 / 4) * (x 0 * x 2) + (1 / 2) * (x 0 * x 3) + (3 / 4) * (x 0 * x 4) + (5 / 4) * (x 0 * x 5) - (3 / 4) * (x 0 * x 7) - (1 / 4) * (x 0 * x 8) + (x 1 * x 3) + (1 / 2) * (x 1 * x 4) + (1 / 2) * (x 1 * x 5) + (1 / 2) * (x 2 * x 7)) * q x 11 +
    (-((x 0 * x 0))) * q x 12 +
    ((x 0 * x 1) - (x 1 * x 3) + (x 1 * x 5) - (x 2 * x 3) + (x 2 * x 5) - (x 2 * x 7)) * q x 14 := by
  simp only [z_eval_7, q_eval_0, q_eval_1, q_eval_2, q_eval_3, q_eval_4, q_eval_6, q_eval_7, q_eval_8, q_eval_9, q_eval_10, q_eval_11, q_eval_12, q_eval_14]
  ring

private theorem quartic_5 (x : Fin 9 → ℚ) :
    (z x 5) ^ 2 =
    (2 * (x 1 * x 3) + 2 * (x 1 * x 4) - (x 3 * x 3) - 2 * (x 3 * x 4) - 2 * (x 3 * x 7) - (x 4 * x 4) - 2 * (x 4 * x 7)) * q x 0 +
    ((x 0 * x 3) + (x 0 * x 4) - (x 1 * x 3) - (x 1 * x 4) + (x 4 * x 7)) * q x 2 +
    ((x 0 * x 0) - (x 0 * x 3) - (x 0 * x 4) - (x 1 * x 1) + (x 1 * x 3)) * q x 6 +
    ((x 0 * x 1) - (x 0 * x 3) - (x 0 * x 4) - (x 0 * x 7) + (x 1 * x 1) - (x 1 * x 7)) * q x 8 +
    (-((x 0 * x 3)) - (x 0 * x 4) + (x 1 * x 3)) * q x 14 := by
  simp only [z_eval_5, q_eval_0, q_eval_2, q_eval_6, q_eval_8, q_eval_14]
  ring

private theorem linear_1 (x : Fin 9 → ℚ) :
    z x 1 = -(q x 0) + z x 0 := by
  simp only [z_eval_1, q_eval_0, z_eval_0]
  ring

private theorem linear_2 (x : Fin 9 → ℚ) :
    z x 2 = q x 1 := rfl

private theorem linear_4 (x : Fin 9 → ℚ) :
    z x 4 = q x 2 := rfl

private theorem linear_6 (x : Fin 9 → ℚ) :
    z x 6 = q x 3 + 2 * z x 3 + 2 * z x 5 := by
  simp only [z_eval_6, q_eval_3, z_eval_3, z_eval_5]
  ring

private theorem linear_9 (x : Fin 9 → ℚ) :
    z x 9 = q x 4 := rfl

private theorem linear_10 (x : Fin 9 → ℚ) :
    z x 10 = q x 5 + 2 * z x 11 + 2 * z x 8 - 2 * z x 7 := by
  simp only [z_eval_10, q_eval_5, z_eval_11, z_eval_8, z_eval_7]
  ring

private theorem linear_12 (x : Fin 9 → ℚ) :
    z x 12 = q x 6 := rfl

private theorem linear_13 (x : Fin 9 → ℚ) :
    z x 13 = -(q x 7) + z x 0 := by
  simp only [z_eval_13, q_eval_7, z_eval_0]
  ring

private theorem linear_14 (x : Fin 9 → ℚ) :
    z x 14 = q x 8 + z x 0 - z x 3 - z x 5 := by
  simp only [z_eval_14, q_eval_8, z_eval_0, z_eval_3, z_eval_5]
  ring

private theorem linear_15 (x : Fin 9 → ℚ) :
    z x 15 = -(q x 9) + z x 3 := by
  simp only [z_eval_15, q_eval_9, z_eval_3]
  ring

private theorem linear_16 (x : Fin 9 → ℚ) :
    z x 16 = q x 10 + z x 0 - z x 3 + z x 7 - z x 5 := by
  simp only [z_eval_16, q_eval_10, z_eval_0, z_eval_3, z_eval_7, z_eval_5]
  ring

private theorem linear_17 (x : Fin 9 → ℚ) :
    z x 17 = (1 / 2) * q x 5 - (1 / 2) * q x 11 + z x 11 + z x 8 := by
  simp only [z_eval_17, q_eval_5, q_eval_11, z_eval_11, z_eval_8]
  ring

private theorem linear_18 (x : Fin 9 → ℚ) :
    z x 18 = q x 12 := rfl

private theorem linear_19 (x : Fin 9 → ℚ) :
    z x 19 = (1 / 2) * q x 5 - (1 / 2) * q x 13 + z x 11 := by
  simp only [z_eval_19, q_eval_5, q_eval_13, z_eval_11]
  ring

private theorem linear_20 (x : Fin 9 → ℚ) :
    z x 20 = q x 14 + z x 3 + z x 5 := by
  simp only [z_eval_20, q_eval_14, z_eval_3, z_eval_5]
  ring

private theorem linear_21 (x : Fin 9 → ℚ) :
    z x 21 = (1 / 2) * q x 5 - (1 / 2) * q x 15 + z x 11 + z x 8 := by
  simp only [z_eval_21, q_eval_5, q_eval_15, z_eval_11, z_eval_8]
  ring

private theorem linear_22 (x : Fin 9 → ℚ) :
    z x 22 = q x 5 - 2 * q x 16 + 2 * z x 11 + 2 * z x 8 - 2 * z x 7 := by
  simp only [z_eval_22, q_eval_5, q_eval_16, z_eval_11, z_eval_8, z_eval_7]
  ring

private theorem linear_23 (x : Fin 9 → ℚ) :
    z x 23 = q x 5 - q x 17 + 2 * z x 11 + 2 * z x 8 - 2 * z x 7 := by
  simp only [z_eval_23, q_eval_5, q_eval_17, z_eval_11, z_eval_8, z_eval_7]
  ring

/-- Every rational zero of the eighteen quotient quadrics is a zero of all
twenty-four plane-quotient quadrics. -/
theorem vanishes (x : Fin 9 → ℚ) (hq : ∀ i, q x i = 0) : ∀ j, z x j = 0 := by
  have hz0 : z x 0 = 0 := sq_eq_zero_iff.mp (by
    simpa only [hq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using quartic_0 x)
  have hz3 : z x 3 = 0 := sq_eq_zero_iff.mp (by
    simpa only [hq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using quartic_3 x)
  have hz11 : z x 11 = 0 := sq_eq_zero_iff.mp (by
    simpa only [hq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using quartic_11 x)
  have hz8 : z x 8 = 0 := sq_eq_zero_iff.mp (by
    simpa only [hq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using quartic_8 x)
  have hz7 : z x 7 = 0 := sq_eq_zero_iff.mp (by
    simpa only [hq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using quartic_7 x)
  have hz5 : z x 5 = 0 := sq_eq_zero_iff.mp (by
    simpa only [hq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using quartic_5 x)
  intro j
  fin_cases j
  · exact hz0
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_1 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_2 x
  · exact hz3
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_4 x
  · exact hz5
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_6 x
  · exact hz7
  · exact hz8
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_9 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_10 x
  · exact hz11
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_12 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_13 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_14 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_15 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_16 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_17 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_18 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_19 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_20 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_21 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_22 x
  · simpa only [hq, hz0, hz3, hz11, hz8, hz7, hz5, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] using linear_23 x

/-- Function-valued form of the explicit base-locus implication. -/
theorem base_locus (x : Fin 9 → ℚ) (hq : q x = 0) : z x = 0 := by
  funext i
  exact vanishes x (fun j ↦ congrFun hq j) i

end Rank22.BaseSquare

#print axioms Rank22.BaseSquare.vanishes
#print axioms Rank22.BaseSquare.base_locus
