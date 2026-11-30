import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-! Support of a minimal decomposition of an elementary matrix-multiplication slice. -/

open scoped BigOperators Matrix

namespace Rank22.SimpleSliceSupport

variable {F I J K S : Type*} [CommSemiring F]
variable [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The factors of the left matrix restricted to row `i₀`. -/
def centerLeft (a : S → I → J → F) (i₀ : I) : Matrix J S F :=
  Matrix.of fun j s ↦ a s i₀ j

/-- The factors of the right matrix restricted to column `k₀`. -/
def centerRight (b : S → J → K → F) (k₀ : K) : Matrix S J F :=
  Matrix.of fun s j ↦ b s j k₀

/-- Coordinate identity for the elementary output slice at `(i₀, k₀)`. -/
def IsElementarySlice (a : S → I → J → F) (b : S → J → K → F) (i₀ : I) (k₀ : K) : Prop :=
  ∀ i j j' k, (∑ s, a s i j * b s j' k) =
    if i = i₀ ∧ k = k₀ ∧ j = j' then 1 else 0

omit [Fintype J] in
theorem center_product {a : S → I → J → F} {b : S → J → K → F} {i₀ : I} {k₀ : K}
    (h : IsElementarySlice a b i₀ k₀) : centerLeft a i₀ * centerRight b k₀ = 1 := by
  ext j j'
  simpa [Matrix.mul_apply, Matrix.one_apply, centerLeft, centerRight] using h i₀ j j' k₀

/-- If the number of terms equals the inner dimension, the central matrices are mutual inverses. -/
theorem center_product_reverse [DecidableEq S] {a : S → I → J → F} {b : S → J → K → F}
    {i₀ : I} {k₀ : K} (hcard : Fintype.card J = Fintype.card S)
    (h : IsElementarySlice a b i₀ k₀) : centerRight b k₀ * centerLeft a i₀ = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq J S F hcard).mp (center_product h)

/-- Every left factor vanishes outside the chosen row and every right factor vanishes outside
the chosen column when the number of terms equals the inner dimension. -/
theorem support [DecidableEq S] {a : S → I → J → F} {b : S → J → K → F} {i₀ : I} {k₀ : K}
    (hcard : Fintype.card J = Fintype.card S) (h : IsElementarySlice a b i₀ k₀) :
    (∀ s i j, i ≠ i₀ → a s i j = 0) ∧ (∀ s j k, k ≠ k₀ → b s j k = 0) := by
  have hinv := center_product_reverse hcard h
  constructor
  · intro s i j hi
    let x : S → F := fun t ↦ a t i j
    have hx : x ᵥ* centerRight b k₀ = 0 := by
      funext u
      simpa [Matrix.vecMul, dotProduct, x, centerRight, hi] using h i j u k₀
    have hz : x = 0 := calc
      x = x ᵥ* (centerRight b k₀ * centerLeft a i₀) := by rw [hinv, Matrix.vecMul_one]
      _ = (x ᵥ* centerRight b k₀) ᵥ* centerLeft a i₀ := (Matrix.vecMul_vecMul ..).symm
      _ = 0 := by rw [hx, Matrix.zero_vecMul]
    exact congrFun hz s
  · intro s j k hk
    let y : S → F := fun t ↦ b t j k
    have hy : centerLeft a i₀ *ᵥ y = 0 := by
      funext u
      simpa [Matrix.mulVec, dotProduct, y, centerLeft, hk] using h i₀ u j k
    have hz : y = 0 := calc
      y = (centerRight b k₀ * centerLeft a i₀) *ᵥ y := by rw [hinv, Matrix.one_mulVec]
      _ = centerRight b k₀ *ᵥ (centerLeft a i₀ *ᵥ y) := (Matrix.mulVec_mulVec ..).symm
      _ = 0 := by rw [hy, Matrix.mulVec_zero]
    exact congrFun hz s

section Field

variable {E : Type*} [Field E]

/-- Over a field the inner dimension is a lower bound on the number of terms. -/
theorem card_le_of_slice {a : S → I → J → E} {b : S → J → K → E} {i₀ : I} {k₀ : K}
    (h : IsElementarySlice a b i₀ k₀) : Fintype.card J ≤ Fintype.card S := by
  classical
  have hinj : Function.Injective (centerRight b k₀).mulVecLin := by
    intro u v huv
    have h' := congrArg (fun x ↦ centerLeft a i₀ *ᵥ x) huv
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, center_product h] using h'
  have dim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_eq_card_basis (Pi.basisFun E J),
    Module.finrank_eq_card_basis (Pi.basisFun E S)] using dim

/-- Nonzero output weights can be absorbed without changing either factor's support. -/
theorem support_weighted [DecidableEq S] {a : S → I → J → E} {b : S → J → K → E}
    {i₀ : I} {k₀ : K} (w : S → E) (hw : ∀ s, w s ≠ 0)
    (hcard : Fintype.card J = Fintype.card S)
    (h : IsElementarySlice (fun s i j ↦ w s * a s i j) b i₀ k₀) :
    (∀ s i j, i ≠ i₀ → a s i j = 0) ∧ (∀ s j k, k ≠ k₀ → b s j k = 0) := by
  obtain ⟨left, right⟩ := support hcard h
  exact ⟨fun s i j hi ↦ (mul_eq_zero.mp (left s i j hi)).resolve_left (hw s), right⟩

end Field

#print axioms Rank22.SimpleSliceSupport.center_product_reverse
#print axioms Rank22.SimpleSliceSupport.support
#print axioms Rank22.SimpleSliceSupport.card_le_of_slice
#print axioms Rank22.SimpleSliceSupport.support_weighted

end Rank22.SimpleSliceSupport
