import BaseSquare
import SplitSquareQuartic
import SplitSquareCubic

/-! Surd AI. GPT-6.2 Astra joined the exact base, quartic and cubic certificates. -/
namespace Rank22.SplitSquareNoRay
open SplitSquareData SplitSquareNoRayData

/-- No set of squares covering the six target classes has collinear images in
the quotient by the target and the symmetric squares of the seven planes. -/
theorem noRay (m : ℕ) (x : Fin m → Fin 9 → ℚ) (v : Fin 18 → ℚ) (hv : v ≠ 0)
    (hray : ∀ i, ∃ a : ℚ, q (x i) = a • v)
    (hspan : ∀ j, target j ∈ Submodule.span ℚ (Set.range fun i => z (x i))) : False := by
  have hbase : ∀ y, q y = 0 → z y = 0 := BaseSquare.base_locus
  exact SplitSquareCubic.noCommonRay m x v hv hray hspan hbase
    (SplitSquareQuartic.rayConstraints m x v hray hspan hbase)

end Rank22.SplitSquareNoRay

#print axioms Rank22.SplitSquareNoRay.noRay
