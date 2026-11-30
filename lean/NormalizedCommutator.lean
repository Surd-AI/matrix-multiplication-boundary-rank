import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel

/-!
# Rank bound for a compressed commutator

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.NormalizedCommutator

section Linear

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [Module.Finite K V] [Module.Finite K W]

private theorem finrank_range_sub_le (f g : W →ₗ[K] W) :
    Module.finrank K (LinearMap.range (f - g)) ≤
      Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) := by
  rw [sub_eq_add_neg]
  calc
    _ ≤ Module.finrank K (LinearMap.range f ⊔ LinearMap.range (-g) : Submodule K W) :=
      Submodule.finrank_mono (LinearMap.range_add_le f (-g))
    _ ≤ Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range (-g)) :=
      Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range f) (LinearMap.range (-g))
    _ = _ := congrArg (fun s : Submodule K W ↦
      Module.finrank K (LinearMap.range f) + Module.finrank K s) (LinearMap.range_neg g)

/-- Commuting endomorphisms on the larger space can fail to commute after
compression only through the complementary kernel of the split surjection. -/
theorem finrank_range_commutator_le (U : V →ₗ[K] W) (S : W →ₗ[K] V)
    (sectionEq : U.comp S = LinearMap.id) (D₁ D₂ : V →ₗ[K] V)
    (commute : D₁.comp D₂ = D₂.comp D₁) :
    Module.finrank K (LinearMap.range
      (((U.comp D₁).comp S).comp ((U.comp D₂).comp S) -
        ((U.comp D₂).comp S).comp ((U.comp D₁).comp S))) ≤
      2 * (Module.finrank K V - Module.finrank K W) := by
  let residual : V →ₗ[K] V := LinearMap.id - S.comp U
  have hsection (x : W) : U (S x) = x :=
    congrArg (fun f : W →ₗ[K] W ↦ f x) sectionEq
  have hsurj : Function.Surjective U := fun x ↦ ⟨S x, hsection x⟩
  have hdim := U.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  have hker : Module.finrank K (LinearMap.ker U) =
      Module.finrank K V - Module.finrank K W := by omega
  have hrange : LinearMap.range residual ≤ LinearMap.ker U := by
    rintro _ ⟨x, rfl⟩
    change U (x - S (U x)) = 0
    rw [map_sub, hsection, sub_self]
  have hrearrange : S.comp U = LinearMap.id - residual := by
    change S.comp U = LinearMap.id - (LinearMap.id - S.comp U)
    abel
  let throughKernel (D E : V →ₗ[K] V) := (U.comp D).comp (residual.comp (E.comp S))
  let uncompressed (D E : V →ₗ[K] V) := U.comp ((D.comp E).comp S)
  have hcompress (D E : V →ₗ[K] V) :
      ((U.comp D).comp S).comp ((U.comp E).comp S) =
        uncompressed D E - throughKernel D E := by
    calc
      _ = (U.comp D).comp ((S.comp U).comp (E.comp S)) := by
        simp only [LinearMap.comp_assoc]
      _ = _ := by
        rw [hrearrange, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub]
        simp only [uncompressed, throughKernel, LinearMap.comp_assoc]
  have hthrough (D E : V →ₗ[K] V) :
      Module.finrank K (LinearMap.range (throughKernel D E)) ≤
        Module.finrank K (LinearMap.ker U) := by
    have hinner := Submodule.finrank_mono
      ((LinearMap.range_comp_le_range (E.comp S) residual).trans hrange)
    change Module.finrank K
        (LinearMap.range ((U.comp D).comp (residual.comp (E.comp S)))) ≤ _
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans hinner
  have hsame : uncompressed D₁ D₂ = uncompressed D₂ D₁ := by
    change U.comp ((D₁.comp D₂).comp S) = U.comp ((D₂.comp D₁).comp S)
    rw [commute]
  rw [hcompress D₁ D₂, hcompress D₂ D₁, hsame,
    show (uncompressed D₂ D₁ - throughKernel D₁ D₂) -
        (uncompressed D₂ D₁ - throughKernel D₂ D₁) =
        throughKernel D₂ D₁ - throughKernel D₁ D₂ by abel]
  have hbound := (finrank_range_sub_le (throughKernel D₂ D₁) (throughKernel D₁ D₂)).trans
    (Nat.add_le_add (hthrough D₂ D₁) (hthrough D₁ D₂))
  rw [hker] at hbound
  omega

end Linear

section Matrices

variable {K : Type*} [Field K]

private theorem mulVecLin_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    (A - B).mulVecLin = A.mulVecLin - B.mulVecLin := by
  apply LinearMap.ext
  intro x
  exact Matrix.sub_mulVec A B x

/-- The matrix form of the bound, valid for any commuting pair of matrices of
size `q` and any split compression to size `n`. -/
theorem matrix_rank_commutator_le {n q : ℕ} (U : Matrix (Fin n) (Fin q) K)
    (V : Matrix (Fin q) (Fin n) K) (hUV : U * V = 1)
    (D₁ D₂ : Matrix (Fin q) (Fin q) K) (hD : D₁ * D₂ = D₂ * D₁) :
    ((U * D₁ * V) * (U * D₂ * V) -
      (U * D₂ * V) * (U * D₁ * V)).rank ≤ 2 * (q - n) := by
  have hsection : U.mulVecLin.comp V.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hUV, Matrix.mulVecLin_one]
  have hcomm : D₁.mulVecLin.comp D₂.mulVecLin = D₂.mulVecLin.comp D₁.mulVecLin := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hD]
  have hA (D : Matrix (Fin q) (Fin q) K) :
      (U * D * V).mulVecLin = (U.mulVecLin.comp D.mulVecLin).comp V.mulVecLin := by
    rw [Matrix.mulVecLin_mul (U * D) V, Matrix.mulVecLin_mul U D]
  rw [Matrix.rank, mulVecLin_sub,
    Matrix.mulVecLin_mul (U * D₁ * V) (U * D₂ * V),
    Matrix.mulVecLin_mul (U * D₂ * V) (U * D₁ * V), hA D₁, hA D₂]
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    finrank_range_commutator_le U.mulVecLin V.mulVecLin hsection D₁.mulVecLin D₂.mulVecLin hcomm

/-- In a normalized rank-one factorization the middle weights are diagonal,
so their commutativity is automatic over every field. -/
theorem matrix_rank_diagonal_commutator_le {n q : ℕ} (U : Matrix (Fin n) (Fin q) K)
    (V : Matrix (Fin q) (Fin n) K) (hUV : U * V = 1)
    (d₁ d₂ : Fin q → K) :
    ((U * Matrix.diagonal d₁ * V) * (U * Matrix.diagonal d₂ * V) -
      (U * Matrix.diagonal d₂ * V) * (U * Matrix.diagonal d₁ * V)).rank ≤ 2 * (q - n) := by
  apply matrix_rank_commutator_le U V hUV
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]

end Matrices

end Rank22.NormalizedCommutator

#print axioms Rank22.NormalizedCommutator.finrank_range_commutator_le
#print axioms Rank22.NormalizedCommutator.matrix_rank_commutator_le
#print axioms Rank22.NormalizedCommutator.matrix_rank_diagonal_commutator_le
