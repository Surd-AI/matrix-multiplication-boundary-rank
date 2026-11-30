import SplitSquareProjection
import SplitSquareNoRay

/-!
# Singleton-square lower bound for the fixed seven split planes

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.SplitSquareLength

open Rank22.SplitSquareData Rank22.SplitSquareProjection

/-- A cover in the 24-coordinate quotient requires at least eight squares. -/
theorem length_ge_eight_of_z_span {m : ℕ} (x : Fin m → Input)
    (covers : ∀ j, Rank22.SplitSquareNoRayData.target j ∈
      Submodule.span ℚ (Set.range fun i ↦ z (x i))) : 8 ≤ m := by
  apply length_ge_eight_of_certificate x covers
  intro v hv hray
  exact Rank22.SplitSquareNoRay.noRay m x v hv hray covers

/-- The unprojected symmetric target, with arbitrary contributions from the
seven fixed plane spans, requires at least eight singleton squares. -/
theorem length_ge_eight_of_plane_span {m : ℕ} (x : Fin m → Input)
    (covers : ∀ j, targetRaw j ∈ planeSpan ⊔
      Submodule.span ℚ (Set.range fun i ↦ squareCoords (x i))) : 8 ≤ m := by
  apply length_ge_eight_of_z_span x
  intro j
  rw [← targetZ_eq_target]
  exact targetZ_mem_span x j (covers j)

/-- In a seven-pair realization each reflected pair costs two products, so this
fixed-plane symmetric coverage condition forces at least 22 total products. -/
theorem seven_pair_length_ge_twenty_two {m : ℕ} (x : Fin m → Input)
    (covers : ∀ j, targetRaw j ∈ planeSpan ⊔
      Submodule.span ℚ (Set.range fun i ↦ squareCoords (x i))) : 22 ≤ 2 * 7 + m := by
  have := length_ge_eight_of_plane_span x covers
  omega

end Rank22.SplitSquareLength

#print axioms Rank22.SplitSquareLength.length_ge_eight_of_z_span
#print axioms Rank22.SplitSquareLength.length_ge_eight_of_plane_span
#print axioms Rank22.SplitSquareLength.seven_pair_length_ge_twenty_two
