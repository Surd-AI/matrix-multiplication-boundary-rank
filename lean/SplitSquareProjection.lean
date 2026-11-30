import SplitSquareData
import SplitSquareNoRayData
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact projections for the seven fixed split planes

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.SplitSquareProjection

open Rank22.SplitSquareData

abbrev Input := Fin 9 → ℚ
abbrev Forms := Fin 45 → ℚ
abbrev PlaneQuot := Fin 24 → ℚ
abbrev TargetQuot := Fin 18 → ℚ

/-- The 18-coordinate projection factors through the plane-only projection. -/
def projectForm (w : PlaneQuot) : TargetQuot :=
  ![w 0 - w 1, w 2, w 4, -2 * w 3 - 2 * w 5 + w 6, w 9,
    2 * w 7 - 2 * w 8 + w 10 - 2 * w 11, w 12, w 0 - w 13,
    -w 0 + w 3 + w 5 + w 14, w 3 - w 15, -w 0 + w 3 + w 5 - w 7 + w 16,
    2 * w 7 + w 10 - 2 * w 17, w 18, 2 * w 7 - 2 * w 8 + w 10 - 2 * w 19,
    -w 3 - w 5 + w 20, 2 * w 7 + w 10 - 2 * w 21,
    (1 / 2) * w 10 - (1 / 2) * w 22, w 10 - w 23]

set_option maxHeartbeats 6000000 in
theorem projectForm_zForm (w : Forms) : projectForm (zForm w) = qForm w := by
  funext i
  fin_cases i <;> simp [projectForm, zForm, qForm] <;> ring

set_option maxHeartbeats 6000000 in
def project : PlaneQuot →ₗ[ℚ] TargetQuot where
  toFun := projectForm
  map_add' x y := by
    funext i
    fin_cases i <;> simp [projectForm] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [projectForm] <;> ring

set_option maxHeartbeats 8000000 in
def zLinear : Forms →ₗ[ℚ] PlaneQuot where
  toFun := zForm
  map_add' x y := by
    funext i
    fin_cases i <;> simp [zForm] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [zForm] <;> ring

theorem project_z (x : Input) : project (z x) = q x :=
  projectForm_zForm (squareCoords x)

/-- The six ordinary symmetric target slices, in upper-triangular order. -/
def targetRaw : Fin 6 → Forms :=
  ![![0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]]

def targetZ (j : Fin 6) : PlaneQuot := zForm (targetRaw j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem targetZ_eq_target (j : Fin 6) : targetZ j = Rank22.SplitSquareNoRayData.target j := by
  have checked : ∀ j : Fin 6, ∀ i : Fin 24,
      targetZ j i = Rank22.SplitSquareNoRayData.target j i := by decide +kernel
  exact funext (checked j)

def readTargetForm (w : PlaneQuot) : Fin 6 → ℚ :=
  ![-w 0, (1 / 2) * w 3 + (1 / 2) * w 5,
    -(1 / 2) * w 7 - (1 / 4) * w 10, -w 3, (1 / 4) * w 10,
    -w 7 + w 8 - (1 / 2) * w 10]

def readTarget : PlaneQuot →ₗ[ℚ] (Fin 6 → ℚ) where
  toFun := readTargetForm
  map_add' x y := by
    funext i
    fin_cases i <;> simp [readTargetForm] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [readTargetForm] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem readTarget_targetZ (i j : Fin 6) : readTarget (targetZ j) i = (if i = j then 1 else 0) := by
  rw [targetZ_eq_target]
  have checked : ∀ i j : Fin 6,
      readTargetForm (Rank22.SplitSquareNoRayData.target j) i = (if i = j then 1 else 0) := by
    decide +kernel
  exact checked i j

theorem targetZ_independent : LinearIndependent ℚ targetZ := by
  apply LinearIndependent.of_comp readTarget
  have h : (readTarget : PlaneQuot → (Fin 6 → ℚ)) ∘ targetZ = ⇑(Pi.basisFun ℚ (Fin 6)) := by
    funext j i
    rw [Function.comp_apply, readTarget_targetZ]
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [h]
  exact (Pi.basisFun ℚ (Fin 6)).linearIndependent

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem project_targetZ (j : Fin 6) : project (targetZ j) = 0 := by
  rw [targetZ_eq_target]
  have checked : ∀ j : Fin 6, ∀ i : Fin 18,
      projectForm (Rank22.SplitSquareNoRayData.target j) i = 0 := by decide +kernel
  exact funext (checked j)

def planeU : Fin 7 → Input :=
  ![![0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, -1, 1, 0, 0, 0],
    ![0, 0, 0, 1, -1, 0, 0, 0, 0], ![-1, 1, -1, 0, 0, 0, 0, 1, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 1, 0, 0, 0, 0]]

def planeV : Fin 7 → Input :=
  ![![0, -1, 0, 0, 0, 0, 1, -1, 1], ![0, 0, -1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 1], ![0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Three symmetric generators of each fixed wedge plane. -/
def planeForm (ik : Fin 7 × Fin 3) : Forms :=
  let u := planeU ik.1
  let v := planeV ik.1
  ![squareCoords u, squareCoords (u + v) - squareCoords u - squareCoords v,
    squareCoords v] ik.2

def planeSpan : Submodule ℚ Forms := Submodule.span ℚ (Set.range planeForm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem zForm_planeForm (ik : Fin 7 × Fin 3) : zForm (planeForm ik) = 0 := by
  have checked : ∀ i : Fin 7 × Fin 3, ∀ j : Fin 24, zForm (planeForm i) j = 0 := by
    decide +kernel
  exact funext (checked ik)

theorem planeSpan_le_zKernel : planeSpan ≤ LinearMap.ker zLinear := by
  rw [planeSpan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact zForm_planeForm i

/-- Quotienting the raw symmetric span hypothesis removes the fixed wedge planes. -/
theorem targetZ_mem_span {m : ℕ} (x : Fin m → Input) (j : Fin 6)
    (covers : targetRaw j ∈ planeSpan ⊔ Submodule.span ℚ (Set.range fun i ↦ squareCoords (x i))) :
    targetZ j ∈ Submodule.span ℚ (Set.range fun i ↦ z (x i)) := by
  rcases Submodule.mem_sup.mp covers with ⟨p, hp, t, ht, heq⟩
  have hz : zLinear p = 0 := planeSpan_le_zKernel hp
  have himage := Submodule.mem_map_of_mem (f := zLinear) ht
  rw [Submodule.map_span, ← Set.range_comp'] at himage
  have ht' : zLinear t ∈ Submodule.span ℚ (Set.range fun i ↦ z (x i)) := himage
  have hs : zLinear p + zLinear t = zLinear (targetRaw j) := by
    rw [← map_add, heq]
  rw [hz, zero_add] at hs
  change zLinear (targetRaw j) ∈ _
  rw [← hs]
  exact ht'

set_option maxRecDepth 8192 in
/-- At most seven squares covering the six independent targets can have only
collinear projected squares. If every projection is zero, any nonzero ray works. -/
theorem exists_ray_of_small_span {m : ℕ} (x : Fin m → Input) (small : m ≤ 7)
    (covers : ∀ j, targetZ j ∈ Submodule.span ℚ (Set.range fun i ↦ z (x i))) :
    ∃ v : TargetQuot, v ≠ 0 ∧ ∀ i, ∃ a : ℚ, q (x i) = a • v := by
  classical
  let W := Submodule.span ℚ (Set.range fun i ↦ z (x i))
  letI : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let F := project.comp W.subtype
  let t : Fin 6 → LinearMap.ker F := fun j ↦ ⟨⟨targetZ j, covers j⟩, project_targetZ j⟩
  have ht : LinearIndependent ℚ t := by
    apply LinearIndependent.of_comp (W.subtype.comp (LinearMap.ker F).subtype)
    exact targetZ_independent
  have hker : 6 ≤ Module.finrank ℚ (LinearMap.ker F) := by
    simpa only [Fintype.card_fin] using ht.fintype_card_le_finrank
  have hW : Module.finrank ℚ W ≤ m := by
    simpa only [W, Fintype.card_fin] using (finrank_range_le_card (R := ℚ) (fun i ↦ z (x i)))
  have hrank := F.finrank_range_add_finrank_ker
  letI : Module.Finite ℚ (LinearMap.range F) := Module.Finite.range F
  have hline : Module.finrank ℚ (LinearMap.range F) ≤ 1 := by omega
  obtain ⟨w, hw⟩ := (finrank_le_one_iff (K := ℚ) (V := LinearMap.range F)).mp hline
  have hmul (i : Fin m) : ∃ a : ℚ, a • (w : TargetQuot) = q (x i) := by
    have hi : z (x i) ∈ W := Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := hw ⟨F ⟨z (x i), hi⟩, ⟨⟨z (x i), hi⟩, rfl⟩⟩
    refine ⟨a, ?_⟩
    have ha' := congrArg (fun p : LinearMap.range F ↦ (p : TargetQuot)) ha
    change a • (w : TargetQuot) = project (z (x i)) at ha'
    rwa [project_z] at ha'
  by_cases hzero : (w : TargetQuot) = 0
  · let v : TargetQuot := fun _ ↦ 1
    have hv : v ≠ 0 := by
      intro h
      have ha : (1 : ℚ) = 0 := congrFun h 0
      exact one_ne_zero ha
    refine ⟨v, hv, fun i ↦ ⟨0, ?_⟩⟩
    obtain ⟨a, ha⟩ := hmul i
    simpa [hzero] using ha.symm
  · exact ⟨w, hzero, fun i ↦ by
      obtain ⟨a, ha⟩ := hmul i
      exact ⟨a, ha.symm⟩⟩

/-- The dimension argument can be replayed independently of the particular
polynomial certificate which excludes a projected ray. -/
theorem length_ge_eight_of_certificate {m : ℕ} (x : Fin m → Input)
    (covers : ∀ j, Rank22.SplitSquareNoRayData.target j ∈
      Submodule.span ℚ (Set.range fun i ↦ z (x i)))
    (certificate : ∀ v : TargetQuot, v ≠ 0 →
      (∀ i, ∃ a : ℚ, q (x i) = a • v) → False) : 8 ≤ m := by
  by_contra h
  have small : m ≤ 7 := by omega
  have coversZ (j : Fin 6) : targetZ j ∈ Submodule.span ℚ (Set.range fun i ↦ z (x i)) := by
    rw [targetZ_eq_target]
    exact covers j
  obtain ⟨v, hv, hray⟩ := exists_ray_of_small_span x small coversZ
  exact certificate v hv hray

end Rank22.SplitSquareProjection

#print axioms Rank22.SplitSquareProjection.projectForm_zForm
#print axioms Rank22.SplitSquareProjection.targetZ_eq_target
#print axioms Rank22.SplitSquareProjection.targetZ_independent
#print axioms Rank22.SplitSquareProjection.planeSpan_le_zKernel
#print axioms Rank22.SplitSquareProjection.targetZ_mem_span
#print axioms Rank22.SplitSquareProjection.exists_ray_of_small_span
#print axioms Rank22.SplitSquareProjection.length_ge_eight_of_certificate
