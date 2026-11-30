import SplitSquareNoRayData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A collinear projected image obeys twelve linear equations.
Surd AI. GPT-6.2 Astra extracted and formalized the identities. -/

namespace Rank22.SplitSquareQuartic
open SplitSquareData SplitSquareNoRayData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def tensorPair {a b : ℕ} (terms : List (Fin a × Fin b × ℤ))
    (v : Fin a → ℚ) (z : Fin b → ℚ) : ℚ :=
  (terms.map (fun (i,j,c) => (c : ℚ) * v i * z j)).sum

private theorem pair_smul {a b : ℕ} (ts : List (Fin a × Fin b × ℤ))
    (v : Fin a → ℚ) (w : Fin b → ℚ) (s : ℚ) :
    tensorPair ts (s • v) w = s * tensorPair ts v w := by
  induction ts with
  | nil => simp [tensorPair]
  | cons t ts ih =>
    rcases t with ⟨i,j,c⟩
    change c * (s * v i) * w j + tensorPair ts (s • v) w =
      s * (c * v i * w j + tensorPair ts v w)
    rw [ih]
    ring

private def pairMap {a b : ℕ} (ts : List (Fin a × Fin b × ℤ))
    (v : Fin a → ℚ) : (Fin b → ℚ) →ₗ[ℚ] ℚ where
  toFun w := tensorPair ts v w
  map_add' u w := by
    induction ts with
    | nil => simp [tensorPair]
    | cons t ts ih =>
      rcases t with ⟨i,j,c⟩
      change c * v i * (u j + w j) + tensorPair ts v (u+w) =
        (c * v i * u j + tensorPair ts v u) + (c * v i * w j + tensorPair ts v w)
      rw [ih]
      ring
  map_smul' s u := by
    induction ts with
    | nil => simp [tensorPair]
    | cons t ts ih =>
      rcases t with ⟨i,j,c⟩
      change c * v i * (s * u j) + tensorPair ts v (s • u) =
        s * (c * v i * u j + tensorPair ts v u)
      change tensorPair ts v (s • u) = s * tensorPair ts v u at ih
      rw [ih]
      ring


private def terms0 : List (Fin 18 × Fin 24 × ℤ) := [(1,8,1), (1,17,-1), (4,18,2), (4,19,-2), (5,8,-1), (5,17,1)]

private theorem quartic0 (x : Fin 9 → ℚ) : tensorPair terms0 (q x) (z x) = 0 := by
  simp only [tensorPair, terms0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_1, q_eval_4, q_eval_5, z_eval_8, z_eval_17, z_eval_18, z_eval_19]
  ring

private theorem value0 (v : Fin 18 → ℚ) :
    tensorPair terms0 v (target 5) = constraint 0 v := by
  simp only [tensorPair, terms0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_5_8, targetCoord_5_17, targetCoord_5_18, targetCoord_5_19, constraintAt_0]
  ring


private def terms1 : List (Fin 18 × Fin 24 × ℤ) := [(1,15,1), (2,15,-2), (3,15,-1), (6,3,2), (9,3,2), (12,3,2), (14,3,2), (16,3,-2)]

private theorem quartic1 (x : Fin 9 → ℚ) : tensorPair terms1 (q x) (z x) = 0 := by
  simp only [tensorPair, terms1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_1, q_eval_2, q_eval_3, q_eval_6, q_eval_9, q_eval_12, q_eval_14, q_eval_16, z_eval_3, z_eval_15]
  ring

private theorem value1 (v : Fin 18 → ℚ) :
    tensorPair terms1 v (target 3) = constraint 1 v := by
  simp only [tensorPair, terms1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_3_3, targetCoord_3_15, constraintAt_1]
  ring


private def terms2 : List (Fin 18 × Fin 24 × ℤ) := [(0,12,1), (2,0,1), (2,13,-1), (4,12,-1), (6,0,-1), (6,17,-1), (6,21,1), (7,14,-1), (7,20,-1)]

private theorem quartic2 (x : Fin 9 → ℚ) : tensorPair terms2 (q x) (z x) = 0 := by
  simp only [tensorPair, terms2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_0, q_eval_2, q_eval_4, q_eval_6, q_eval_7, z_eval_0, z_eval_12, z_eval_13, z_eval_14, z_eval_17, z_eval_20, z_eval_21]
  ring

private theorem value2 (v : Fin 18 → ℚ) :
    tensorPair terms2 v (target 0) = constraint 2 v := by
  simp only [tensorPair, terms2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_0_0, targetCoord_0_12, targetCoord_0_13, targetCoord_0_14, targetCoord_0_17, targetCoord_0_20, targetCoord_0_21, constraintAt_2]
  ring


private def terms3 : List (Fin 18 × Fin 24 × ℤ) := [(1,5,1), (1,12,-1), (1,20,-1), (2,10,1), (2,15,2), (2,18,-2), (2,22,-1), (3,5,-1), (3,12,1), (3,20,1)]

private theorem quartic3 (x : Fin 9 → ℚ) : tensorPair terms3 (q x) (z x) = 0 := by
  simp only [tensorPair, terms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_1, q_eval_2, q_eval_3, z_eval_5, z_eval_10, z_eval_12, z_eval_15, z_eval_18, z_eval_20, z_eval_22]
  ring

private theorem value3 (v : Fin 18 → ℚ) :
    tensorPair terms3 v (target 3) = constraint 3 v := by
  simp only [tensorPair, terms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_3_5, targetCoord_3_10, targetCoord_3_12, targetCoord_3_15, targetCoord_3_18, targetCoord_3_20, targetCoord_3_22, constraintAt_3]
  ring


private def terms4 : List (Fin 18 × Fin 24 × ℤ) := [(0,12,2), (0,13,-2), (2,0,2), (4,0,2), (6,0,-2), (7,0,-2), (8,0,-2), (11,0,-1), (14,0,-2), (15,0,1)]

private theorem quartic4 (x : Fin 9 → ℚ) : tensorPair terms4 (q x) (z x) = 0 := by
  simp only [tensorPair, terms4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_0, q_eval_2, q_eval_4, q_eval_6, q_eval_7, q_eval_8, q_eval_11, q_eval_14, q_eval_15, z_eval_0, z_eval_12, z_eval_13]
  ring

private theorem value4 (v : Fin 18 → ℚ) :
    tensorPair terms4 v (target 0) = constraint 4 v := by
  simp only [tensorPair, terms4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_0_0, targetCoord_0_12, targetCoord_0_13, constraintAt_4]
  ring


private def terms5 : List (Fin 18 × Fin 24 × ℤ) := [(1,8,1), (1,17,-1), (1,19,1), (4,18,2), (5,18,-1), (11,19,-1), (12,7,2), (12,8,-2), (12,10,1), (13,8,-1), (13,17,1)]

private theorem quartic5 (x : Fin 9 → ℚ) : tensorPair terms5 (q x) (z x) = 0 := by
  simp only [tensorPair, terms5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_1, q_eval_4, q_eval_5, q_eval_11, q_eval_12, q_eval_13, z_eval_7, z_eval_8, z_eval_10, z_eval_17, z_eval_18, z_eval_19]
  ring

private theorem value5 (v : Fin 18 → ℚ) :
    tensorPair terms5 v (target 5) = constraint 5 v := by
  simp only [tensorPair, terms5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_5_7, targetCoord_5_8, targetCoord_5_10, targetCoord_5_17, targetCoord_5_18, targetCoord_5_19, constraintAt_5]
  ring


private def terms6 : List (Fin 18 × Fin 24 × ℤ) := [(0,0,2), (0,7,-2), (0,12,-2), (0,13,-2), (0,15,2), (0,16,2), (1,3,1), (1,14,1), (2,0,-2), (2,7,2), (2,12,2), (2,13,2), (2,15,-2), (2,16,-2), (3,3,1), (3,14,1)]

private theorem quartic6 (x : Fin 9 → ℚ) : tensorPair terms6 (q x) (z x) = 0 := by
  simp only [tensorPair, terms6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_0, q_eval_1, q_eval_2, q_eval_3, z_eval_0, z_eval_3, z_eval_7, z_eval_12, z_eval_13, z_eval_14, z_eval_15, z_eval_16]
  ring

private theorem value6 (v : Fin 18 → ℚ) :
    tensorPair terms6 v (target 0) = constraint 6 v := by
  simp only [tensorPair, terms6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_0_0, targetCoord_0_3, targetCoord_0_7, targetCoord_0_12, targetCoord_0_13, targetCoord_0_14, targetCoord_0_15, targetCoord_0_16, constraintAt_6]
  ring


private def terms7 : List (Fin 18 × Fin 24 × ℤ) := [(0,18,2), (1,18,1), (2,18,-2), (3,18,1), (6,8,2), (6,17,-2), (7,8,-2), (7,17,2), (8,18,2), (8,19,-2), (9,8,2), (9,17,-2), (10,8,-2), (10,17,2), (11,7,-1), (12,7,2), (13,7,1)]

private theorem quartic7 (x : Fin 9 → ℚ) : tensorPair terms7 (q x) (z x) = 0 := by
  simp only [tensorPair, terms7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_0, q_eval_1, q_eval_2, q_eval_3, q_eval_6, q_eval_7, q_eval_8, q_eval_9, q_eval_10, q_eval_11, q_eval_12, q_eval_13, z_eval_7, z_eval_8, z_eval_17, z_eval_18, z_eval_19]
  ring

private theorem value7 (v : Fin 18 → ℚ) :
    tensorPair terms7 v (target 5) = constraint 7 v := by
  simp only [tensorPair, terms7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_5_7, targetCoord_5_8, targetCoord_5_17, targetCoord_5_18, targetCoord_5_19, constraintAt_7]
  ring


private def terms8 : List (Fin 18 × Fin 24 × ℤ) := [(3,0,1), (3,13,-1), (5,12,-1), (6,0,2), (6,13,-2), (6,14,-2), (6,16,2), (6,17,-2), (6,18,2), (6,20,2), (6,21,-2), (6,22,-1), (6,23,2), (7,13,2), (7,16,-2), (7,18,-2), (7,22,-1), (8,0,-2), (9,0,2), (10,0,2), (11,0,1), (12,0,2), (13,0,-1)]

private theorem quartic8 (x : Fin 9 → ℚ) : tensorPair terms8 (q x) (z x) = 0 := by
  simp only [tensorPair, terms8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_3, q_eval_5, q_eval_6, q_eval_7, q_eval_8, q_eval_9, q_eval_10, q_eval_11, q_eval_12, q_eval_13, z_eval_0, z_eval_12, z_eval_13, z_eval_14, z_eval_16, z_eval_17, z_eval_18, z_eval_20, z_eval_21, z_eval_22, z_eval_23]
  ring

private theorem value8 (v : Fin 18 → ℚ) :
    tensorPair terms8 v (target 0) = constraint 8 v := by
  simp only [tensorPair, terms8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_0_0, targetCoord_0_12, targetCoord_0_13, targetCoord_0_14, targetCoord_0_16, targetCoord_0_17, targetCoord_0_18, targetCoord_0_20, targetCoord_0_21, targetCoord_0_22, targetCoord_0_23, constraintAt_8]
  ring


private def terms9 : List (Fin 18 × Fin 24 × ℤ) := [(0,3,4), (0,6,-2), (0,15,-4), (0,18,4), (0,22,2), (1,0,-2), (1,2,1), (1,4,-2), (1,7,2), (1,11,-2), (1,12,2), (1,20,2), (2,0,4), (2,7,-4), (2,10,-2), (2,11,4), (3,0,2), (3,8,-2), (3,9,2), (4,5,4), (4,15,4), (4,18,-4), (4,22,-2), (5,10,-1), (5,12,2), (5,20,2)]

private theorem quartic9 (x : Fin 9 → ℚ) : tensorPair terms9 (q x) (z x) = 0 := by
  simp only [tensorPair, terms9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_0, q_eval_1, q_eval_2, q_eval_3, q_eval_4, q_eval_5, z_eval_0, z_eval_2, z_eval_3, z_eval_4, z_eval_5, z_eval_6, z_eval_7, z_eval_8, z_eval_9, z_eval_10, z_eval_11, z_eval_12, z_eval_15, z_eval_18, z_eval_20, z_eval_22]
  ring

private theorem value9 (v : Fin 18 → ℚ) :
    tensorPair terms9 v (target 1) = constraint 9 v := by
  simp only [tensorPair, terms9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_1_0, targetCoord_1_2, targetCoord_1_3, targetCoord_1_4, targetCoord_1_5, targetCoord_1_6, targetCoord_1_7, targetCoord_1_8, targetCoord_1_9, targetCoord_1_10, targetCoord_1_11, targetCoord_1_12, targetCoord_1_15, targetCoord_1_18, targetCoord_1_20, targetCoord_1_22, constraintAt_9]
  ring


private def terms10 : List (Fin 18 × Fin 24 × ℤ) := [(0,3,8), (0,4,4), (0,8,4), (0,19,4), (0,20,-4), (1,0,-4), (1,2,2), (1,4,-2), (1,5,4), (1,7,4), (1,8,-2), (1,9,2), (1,13,2), (1,17,4), (1,19,-2), (1,21,-4), (1,22,-2), (1,23,2), (2,0,-4), (2,3,-8), (2,4,-4), (2,5,-4), (2,6,4), (2,8,-8), (2,9,4), (2,10,2), (2,13,4), (2,14,8), (2,16,-8), (2,17,4), (2,19,-8), (2,20,-4), (2,21,8), (2,22,4), (2,23,-8), (3,3,2), (3,5,-2), (3,6,-1), (3,7,-2), (3,9,-4), (3,10,1), (3,11,-2), (3,12,2), (3,15,-2), (3,19,2), (3,21,4), (3,22,-1), (4,0,-4), (4,3,-8), (4,5,-4), (4,10,2), (4,18,-4), (4,20,4), (5,0,2), (5,12,4), (5,15,-2), (5,22,-1), (6,0,-4), (6,13,4), (6,14,4), (6,16,-4), (6,17,4), (6,18,-4), (6,20,-4), (6,21,4), (6,22,2), (6,23,-4), (7,0,4), (7,8,-4), (7,13,-4), (7,16,4), (7,18,4), (7,22,2), (8,8,4), (9,0,-4), (10,8,-4), (11,8,-2), (12,0,-4), (13,8,2), (14,0,4), (14,8,-4), (16,0,-4), (16,5,8), (16,8,4), (16,10,-4), (17,5,-4), (17,10,2)]

private theorem quartic10 (x : Fin 9 → ℚ) : tensorPair terms10 (q x) (z x) = 0 := by
  simp only [tensorPair, terms10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_0, q_eval_1, q_eval_2, q_eval_3, q_eval_4, q_eval_5, q_eval_6, q_eval_7, q_eval_8, q_eval_9, q_eval_10, q_eval_11, q_eval_12, q_eval_13, q_eval_14, q_eval_16, q_eval_17, z_eval_0, z_eval_2, z_eval_3, z_eval_4, z_eval_5, z_eval_6, z_eval_7, z_eval_8, z_eval_9, z_eval_10, z_eval_11, z_eval_12, z_eval_13, z_eval_14, z_eval_15, z_eval_16, z_eval_17, z_eval_18, z_eval_19, z_eval_20, z_eval_21, z_eval_22, z_eval_23]
  ring

private theorem value10 (v : Fin 18 → ℚ) :
    tensorPair terms10 v (target 1) = constraint 10 v := by
  simp only [tensorPair, terms10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_1_0, targetCoord_1_2, targetCoord_1_3, targetCoord_1_4, targetCoord_1_5, targetCoord_1_6, targetCoord_1_7, targetCoord_1_8, targetCoord_1_9, targetCoord_1_10, targetCoord_1_11, targetCoord_1_12, targetCoord_1_13, targetCoord_1_14, targetCoord_1_15, targetCoord_1_16, targetCoord_1_17, targetCoord_1_18, targetCoord_1_19, targetCoord_1_20, targetCoord_1_21, targetCoord_1_22, targetCoord_1_23, constraintAt_10]
  ring


private def terms11 : List (Fin 18 × Fin 24 × ℤ) := [(0,3,4), (0,5,-4), (0,8,4), (0,12,-4), (0,13,8), (0,14,-4), (0,15,-4), (0,17,-4), (0,19,8), (1,0,-4), (1,2,2), (1,3,-4), (1,4,-4), (1,5,2), (1,7,4), (1,8,-2), (1,9,2), (1,11,-2), (1,13,2), (1,14,-2), (1,15,2), (1,17,2), (1,20,2), (1,21,-2), (2,5,-4), (2,6,2), (2,7,-4), (2,8,-8), (2,9,4), (2,10,2), (2,12,4), (2,14,8), (2,15,-4), (2,16,-8), (2,17,8), (2,19,-8), (2,20,-8), (2,21,8), (2,22,4), (2,23,-8), (3,0,4), (3,3,-2), (3,6,-1), (3,8,-4), (3,9,-2), (3,12,-2), (3,13,-4), (3,15,2), (3,21,4), (4,0,-8), (4,3,-4), (4,5,4), (5,7,2), (5,10,-1), (6,0,8), (6,5,-4), (6,13,-4), (6,14,-4), (6,16,4), (6,17,-8), (6,18,4), (6,20,4), (6,22,-2), (6,23,4), (7,0,4), (7,5,4), (7,13,4), (7,16,-4), (7,17,4), (7,18,-4), (7,21,-4), (7,22,-2), (8,0,4), (8,3,4), (8,14,-4), (8,16,4), (8,17,-4), (8,18,4), (8,21,-4), (8,22,-2), (8,23,4), (9,0,4), (9,5,-4), (10,0,4), (10,3,-4), (10,17,4), (10,20,4), (10,21,-4), (11,0,4), (11,7,-2), (11,18,-2), (11,20,2), (11,22,-1), (12,0,8), (12,3,-4), (12,5,-4), (12,7,4), (12,10,2), (12,20,4), (12,21,-4), (14,0,8), (14,10,-2), (14,20,4), (14,21,-4), (14,22,-2), (14,23,4), (15,3,-2), (15,5,-2), (15,7,2), (15,22,1), (17,0,-4)]

private theorem quartic11 (x : Fin 9 → ℚ) : tensorPair terms11 (q x) (z x) = 0 := by
  simp only [tensorPair, terms11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q_eval_0, q_eval_1, q_eval_2, q_eval_3, q_eval_4, q_eval_5, q_eval_6, q_eval_7, q_eval_8, q_eval_9, q_eval_10, q_eval_11, q_eval_12, q_eval_14, q_eval_15, q_eval_17, z_eval_0, z_eval_2, z_eval_3, z_eval_4, z_eval_5, z_eval_6, z_eval_7, z_eval_8, z_eval_9, z_eval_10, z_eval_11, z_eval_12, z_eval_13, z_eval_14, z_eval_15, z_eval_16, z_eval_17, z_eval_18, z_eval_19, z_eval_20, z_eval_21, z_eval_22, z_eval_23]
  ring

private theorem value11 (v : Fin 18 → ℚ) :
    tensorPair terms11 v (target 0) = constraint 11 v := by
  simp only [tensorPair, terms11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    targetCoord_0_0, targetCoord_0_2, targetCoord_0_3, targetCoord_0_4, targetCoord_0_5, targetCoord_0_6, targetCoord_0_7, targetCoord_0_8, targetCoord_0_9, targetCoord_0_10, targetCoord_0_11, targetCoord_0_12, targetCoord_0_13, targetCoord_0_14, targetCoord_0_15, targetCoord_0_16, targetCoord_0_17, targetCoord_0_18, targetCoord_0_19, targetCoord_0_20, targetCoord_0_21, targetCoord_0_22, targetCoord_0_23, constraintAt_11]
  ring


private theorem zeroOnTarget (m : ℕ) (x : Fin m → Fin 9 → ℚ) (v : Fin 18 → ℚ)
    (hray : ∀ i, ∃ a : ℚ, q (x i) = a • v)
    (hspan : ∀ j, target j ∈ Submodule.span ℚ (Set.range fun i => z (x i)))
    (hbase : ∀ y, q y = 0 → z y = 0)
    (ts : List (Fin 18 × Fin 24 × ℤ)) (hid : ∀ y, tensorPair ts (q y) (z y) = 0)
    (j : Fin 6) : tensorPair ts v (target j) = 0 := by
  let L := pairMap ts v
  have hle : Submodule.span ℚ (Set.range fun i => z (x i)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨a,ha⟩ := hray i
    by_cases h : a = 0
    · subst a
      have hz := hbase (x i) (by simpa using ha)
      simp [hz]
    · change tensorPair ts v (z (x i)) = 0
      have e := hid (x i)
      rw [ha, pair_smul] at e
      exact (mul_eq_zero.mp e).resolve_left h
  exact hle (hspan j)

theorem rayConstraints (m : ℕ) (x : Fin m → Fin 9 → ℚ) (v : Fin 18 → ℚ)
    (hray : ∀ i, ∃ a : ℚ, q (x i) = a • v)
    (hspan : ∀ j, target j ∈ Submodule.span ℚ (Set.range fun i => z (x i)))
    (hbase : ∀ y, q y = 0 → z y = 0) : ∀ j, constraint j v = 0 := by
  intro j
  fin_cases j
  · exact (value0 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms0 quartic0 5)
  · exact (value1 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms1 quartic1 3)
  · exact (value2 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms2 quartic2 0)
  · exact (value3 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms3 quartic3 3)
  · exact (value4 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms4 quartic4 0)
  · exact (value5 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms5 quartic5 5)
  · exact (value6 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms6 quartic6 0)
  · exact (value7 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms7 quartic7 5)
  · exact (value8 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms8 quartic8 0)
  · exact (value9 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms9 quartic9 1)
  · exact (value10 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms10 quartic10 1)
  · exact (value11 v).symm.trans (zeroOnTarget m x v hray hspan hbase terms11 quartic11 0)

end Rank22.SplitSquareQuartic
