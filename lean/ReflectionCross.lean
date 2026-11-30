import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Coordinate identities used in the reflected-pair annihilator argument.
Surd AI. Lean formalization by GPT-6.2 Astra. -/

namespace Rank22.ReflectionCross

open Matrix

variable {R : Type*} [CommRing R]

/-- The standard cross product, with coordinates numbered from zero. -/
def cross (x y : Fin 3 → R) : Fin 3 → R :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The skew matrix representing the map `y ↦ x × y`. -/
def skew (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0]

theorem skew_injective : Function.Injective (skew (R := R)) := by
  intro x y h
  have h₀ := congrArg (fun A : Matrix (Fin 3) (Fin 3) R ↦ A 2 1) h
  have h₁ := congrArg (fun A : Matrix (Fin 3) (Fin 3) R ↦ A 0 2) h
  have h₂ := congrArg (fun A : Matrix (Fin 3) (Fin 3) R ↦ A 1 0) h
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The middle symmetric matrix acts on the cross product in this commutator. -/
theorem symmetric_middle (M : Matrix (Fin 3) (Fin 3) R)
    (hsym : ∀ i j, M i j = M j i) (x y : Fin 3 → R) :
    skew x * M * skew y - skew y * M * skew x = skew (M.mulVec (cross x y)) := by
  have h₁₀ : M 1 0 = M 0 1 := hsym 1 0
  have h₂₀ : M 2 0 = M 0 2 := hsym 2 0
  have h₂₁ : M 2 1 = M 1 2 := hsym 2 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      skew, cross] <;> simp [h₁₀, h₂₀, h₂₁] <;> ring

/-- The skew outer product of two vectors. -/
def wedge (x y : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j ↦ x i * y j - y i * x j

theorem complete_square {R : Type*} [Field R] (g s t : R) (hg : g ≠ 0)
    (u v a : Fin 3 → R) :
    g • wedge u v + s • wedge u a + t • wedge a v =
    g • wedge (fun i ↦ u i + (t / g) * a i) (fun i ↦ v i + (s / g) * a i) := by
  ext i j
  simp only [wedge, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

#print axioms skew_injective
#print axioms symmetric_middle
#print axioms complete_square

end Rank22.ReflectionCross
